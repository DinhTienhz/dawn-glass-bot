"""Offline unit tests for DawnGlass Phase-1 Gold optimization bot."""
from __future__ import annotations

import asyncio
import datetime
import json
import os
import random
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from zoneinfo import ZoneInfo

# Self-contained offline test fixture: never read ~/.config/dawnglass or any real
# credentials from the machine running the tests.
_TEST_CONFIG_DIR = tempfile.mkdtemp(prefix="dawnglass-offline-tests-")
_TEST_ACCOUNT = Path(_TEST_CONFIG_DIR) / "account.json"
_TEST_ACCOUNT.write_text(json.dumps({
    "email": "test@example.com",
    "password": "offline-test-password",
    "registration_status": "wallet_registered",
    "turnstile_site_key": "0x0000",
    "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A",
}), encoding="utf-8")
os.chmod(_TEST_ACCOUNT, 0o600)
os.environ.setdefault("DAWNGLASS_CONFIG_DIR", _TEST_CONFIG_DIR)
os.environ.setdefault("DAWNGLASS_ACCOUNT_PATH", str(_TEST_ACCOUNT))
os.environ.setdefault("DAWNGLASS_SESSION_PATH", str(Path(_TEST_CONFIG_DIR) / "session.json"))
os.environ.setdefault("DAWNGLASS_WALLET_KEY_PATH", str(Path(_TEST_CONFIG_DIR) / "wallet.key"))

from bot.bot import DawnGlassBot
from bot import market as market_rules
from bot import crafting as craft_rules
from bot import alt_pipeline as alt_rules
from bot import dungeon as dungeon_rules
from bot.client import (
    ApiHttpError,
    BLOCKED_API_PREFIXES,
    DawnGlassClient,
    TurnstileRegistrationBlocker,
    load_credentials,
)
from bot.colyseus import (
    OP_ERROR,
    OP_JOIN_ROOM,
    OP_ROOM_DATA,
    WorldSnapshotState,
    ColyseusCommandError,
    decode_colyseus_frame,
    encode_room_data_frame,
    msgpack_decode,
    msgpack_encode,
)
from bot.config import BotConfig, CombatPolicy, EconomyPolicy, ScheduleConfig
from bot.humanize import HumanScheduler, ProcessLock
from bot.logger import EventLogger, StateStore
from bot.strategy import (
    ActionPlan,
    GameCatalog,
    bag_used_and_cap,
    StrategyEngine,
    battle_reachable_cells,
    compute_spell_damage,
    dismantle_dust_yield,
    energy_loss_on_defeat,
    has_line_of_sight,
    market_listing_fee,
)
from bot.wallet_auth import (
    EXPECTED_CHAIN_ID,
    SIWEValidationError,
    WalletSIWEAuthenticator,
    WalletTurnstileRegistrationBlocker,
    derive_address,
    load_session_token,
    save_session_token,
    sign_eip191_message,
    validate_dawnglass_siwe,
)
from bot.wallet_register_browser import (
    BRIDGE_BINDING_NAME,
    AsyncCDPSession,
    SIWEProviderBridge,
    WalletRegisterBrowserFlow,
    _cmdline_matches_bot_chrome,
    build_eip1193_provider_script,
    build_headed_chrome_cmd,
)


class TestGameCatalogAndStrategy(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def test_catalog_loaded_authoritative_counts(self) -> None:
        self.assertEqual(len(self.catalog.classes), 4)
        self.assertEqual(len(self.catalog.spells), 40)
        self.assertEqual(len(self.catalog.monsters), 33)
        self.assertEqual(len(self.catalog.quests), 96)
        self.assertEqual(len(self.catalog.maps), 92)
        self.assertEqual(self.catalog.fountain["mapId"], "LW-H0")

    def test_map_bfs_pathfinding(self) -> None:
        path = self.catalog.shortest_map_path("LW-H0", "MW-01")
        self.assertEqual(path, ["LW-H0", "MW-01"])
        deep_path = self.catalog.shortest_map_path("LW-H0", "AH-07")
        self.assertTrue(len(deep_path) >= 2)
        self.assertEqual(deep_path[0], "LW-H0")
        self.assertEqual(deep_path[-1], "AH-07")

    def test_hunting_spots_match_research_progression(self) -> None:
        p_early = self.engine.choose_hunting_spot(level=5, current_map="MW-01")
        self.assertEqual(p_early.recommended_element, "earth")
        self.assertIn(p_early.target_monster_id, ("glasswing", "glasswing_needle", "glasswing_nibbler"))
        self.assertGreater(p_early.expected_element_bonus_pct, 0)  # Exploits Earth weakness (-5% / -10%)

        p_mid = self.engine.choose_hunting_spot(level=15, current_map="AH-01")
        self.assertEqual(p_mid.recommended_element, "air")
        self.assertIn(p_mid.target_monster_id, ("sapcaller", "amber_spitter"))
        self.assertEqual(p_mid.expected_element_bonus_pct, 10)  # Air -10% weakness

        p_late = self.engine.choose_hunting_spot(level=26, current_map="PB-01")
        self.assertEqual(p_late.recommended_element, "earth")
        self.assertIn(p_late.target_monster_id, ("pale_witness", "memory_leech", "remnant_scribe"))
        self.assertEqual(p_late.expected_element_bonus_pct, 10)  # Earth -10% weakness

    def test_damage_formula_and_free_respec(self) -> None:
        # base 10, elem 50, power 0, res -10% -> raw=15, final=floor(15*1.1)=16
        dmg = compute_spell_damage(base_damage=10, element_stat=50, power_stat=0, target_resistance=-10)
        self.assertEqual(dmg, 16)
        # Moving Sight adds +10%
        dmg_ms = compute_spell_damage(
            base_damage=10, element_stat=50, power_stat=0, target_resistance=-10, moving_sight_bonus=True
        )
        self.assertGreaterEqual(dmg_ms, dmg)

        # Level 15 character still spec'd into earth should trigger free Air respec
        respec = self.engine.should_respec_attributes(15, {"earth": 60, "air": 0, "vitality": 15})
        self.assertIsNotNone(respec)
        assert respec is not None
        self.assertGreater(respec["air"], respec["earth"])
        self.assertEqual(sum(respec.values()), 75)

    def test_survival_zero_death_and_energy_rules(self) -> None:
        self.assertEqual(energy_loss_on_defeat(10), 50)
        self.assertEqual(energy_loss_on_defeat(11), 100)

        # Close to town + low HP -> free Fountain
        dec_fountain = self.engine.evaluate_survival(
            hp=60, max_hp=120, energy=800, level=5, current_map="MW-01", inventory_counts={"silverfin_chowder": 5}
        )
        self.assertEqual(dec_fountain.action, "heal_fountain")
        self.assertEqual(dec_fountain.target_map_id, "LW-H0")

        # Far from town + low HP + meal -> eat HP meal
        dec_meal = self.engine.evaluate_survival(
            hp=100, max_hp=200, energy=800, level=15, current_map="AH-07", inventory_counts={"glazed_ember_eel": 3}
        )
        self.assertEqual(dec_meal.action, "eat_hp_meal")
        self.assertEqual(dec_meal.item_id, "glazed_ember_eel")

        # Low Energy + no meal -> rest_energy (never risk energy wipe)
        dec_rest = self.engine.evaluate_survival(
            hp=200, max_hp=200, energy=90, level=15, current_map="AH-07", inventory_counts={}
        )
        self.assertEqual(dec_rest.action, "rest_energy")

        # Healthy -> fight
        dec_ok = self.engine.evaluate_survival(
            hp=195, max_hp=200, energy=900, level=15, current_map="AH-07", inventory_counts={}
        )
        self.assertEqual(dec_ok.action, "fight")

    def test_quest_priority_mosswake_first(self) -> None:
        q1 = self.engine.next_priority_quest(level=1, completed_quest_ids=set(), active_quest_ids=set())
        self.assertIsNotNone(q1)
        assert q1 is not None
        self.assertEqual(q1["id"], "first_steps")

        q2 = self.engine.next_priority_quest(level=2, completed_quest_ids={"first_steps"}, active_quest_ids=set())
        self.assertIsNotNone(q2)
        assert q2 is not None
        self.assertEqual(q2["id"], "lanterns_in_moss")

    def test_equipment_and_economy_anti_sink_rules(self) -> None:
        # Rare 2-slot item -> keep/sell on Market (never dismantle!)
        rare_2slot = {
            "id": "eq1", "rarity": "rare", "level": 12, "cardSlots": 2,
            "stats": {"fire": 3}, "rolls": [], "cards": [],
        }
        d1 = self.engine.evaluate_equipment(rare_2slot, primary_element="air", current_equipped_score=50.0)
        self.assertEqual(d1.action, "keep_sell_market")

        # Item with inserted Monster Card -> NEVER dismantle
        carded = {
            "id": "eq2", "rarity": "common", "level": 5, "cardSlots": 1,
            "stats": {"water": 1}, "cards": ["capstalker_card"],
        }
        d2 = self.engine.evaluate_equipment(carded, primary_element="earth", current_equipped_score=50.0)
        self.assertEqual(d2.action, "keep_reforge_candidate")

        # Junk common 0-slot -> dismantle to Memory Dust
        junk = {
            "id": "eq3", "rarity": "common", "level": 8, "cardSlots": 0,
            "stats": {"water": 2}, "rolls": [], "cards": [],
        }
        d3 = self.engine.evaluate_equipment(junk, primary_element="earth", current_equipped_score=50.0, current_dust=100)
        self.assertEqual(d3.action, "dismantle")
        self.assertEqual(d3.expected_dust, dismantle_dust_yield("common", 8))
        self.assertEqual(d3.expected_dust, 2)

        # Dust cap protection (999)
        d4 = self.engine.evaluate_equipment(junk, primary_element="earth", current_equipped_score=50.0, current_dust=998)
        self.assertEqual(d4.action, "hold_dust_cap")

        # Gold sink guards
        ok_gx, _ = self.engine.should_allow_gold_spend("gold_exchange", 100)
        self.assertFalse(ok_gx)
        ok_guild, _ = self.engine.should_allow_gold_spend("guild_create", 10000)
        self.assertFalse(ok_guild)
        ok_bank_high, _ = self.engine.should_allow_gold_spend("bank_expand", 1500, {"bank_full": True})
        self.assertFalse(ok_bank_high)
        ok_bank_t1, _ = self.engine.should_allow_gold_spend("bank_expand", 500, {"bank_full": True})
        self.assertTrue(ok_bank_t1)
        ok_fortune_2nd, _ = self.engine.should_allow_gold_spend("fortune_spin", 75, {"spins_today": 1})
        self.assertFalse(ok_fortune_2nd)

        # Market 1% fee & crafting arbitrage
        self.assertEqual(market_listing_fee(100), 1)
        self.assertEqual(market_listing_fee(101), 2)
        profitable, net, margin = self.engine.evaluate_craft_arbitrage(
            expected_sell_price=120, material_cost_gold=50, craft_fee_gold=25
        )
        self.assertTrue(profitable)
        self.assertEqual(net, 120 - (50 + 25 + 2))
        self.assertGreater(margin, 0.5)

    def test_combat_challenge_solver(self) -> None:
        # Measured Steps challenge caps walking to <=1 MP -> should NOT walk 2 cells for Moving Sight
        battle = {
            "phase": "ACTIVE",
            "challenge": {"id": "measured_steps"},
            "units": {
                "player": {
                    "id": "player", "team": "player", "alive": True, "ap": 6, "mp": 3,
                    "position": {"x": 5, "y": 5}, "walkedThisTurn": 0,
                    "spells": ["farstrider_fleet_arrow", "farstrider_briar_pin"],
                },
                "e1": {
                    "id": "e1", "team": "enemy", "alive": True, "hp": 50,
                    "position": {"x": 9, "y": 5}, "resistances": {"air": -10, "earth": 0},
                },
            },
        }
        cmd = self.engine.choose_battle_action(battle, primary_element="air", player_attrs={"air": 30})
        self.assertEqual(cmd["type"], "battle.cast")
        self.assertEqual(cmd["spellId"], "farstrider_fleet_arrow")

        # Distant Victory when adjacent (dist=1) -> step away before casting
        battle_adj = {
            "phase": "ACTIVE",
            "challenge": {"id": "distant_victory"},
            "units": {
                "player": {
                    "id": "player", "team": "player", "alive": True, "ap": 6, "mp": 3,
                    "position": {"x": 5, "y": 5}, "walkedThisTurn": 0,
                    "spells": ["farstrider_fleet_arrow"],
                },
                "e1": {
                    "id": "e1", "team": "enemy", "alive": True, "hp": 50,
                    "position": {"x": 6, "y": 5}, "resistances": {"air": 0},
                },
            },
        }
        cmd2 = self.engine.choose_battle_action(battle_adj, primary_element="air")
        self.assertEqual(cmd2["type"], "battle.move")
        self.assertLess(cmd2["destination"]["x"], 5)


class TestHumanSchedulerAndSecurity(unittest.TestCase):
    def test_active_hours_and_session_break_cycle(self) -> None:
        tz = ZoneInfo("Asia/Ho_Chi_Minh")
        with tempfile.TemporaryDirectory() as td:
            sched = HumanScheduler(
                ScheduleConfig(active_start_hour=8, active_end_hour=23, min_session_minutes=20, max_session_minutes=40),
                state_path=Path(td) / "sched.json",
                rng=random.Random(42),
            )
            # 03:00 VN -> outside active hours (NOT 24/7)
            night_ts = datetime.datetime(2026, 12, 28, 3, 0, tzinfo=tz).timestamp()
            ok_night, reason_night = sched.can_play(now_ts=night_ts)
            self.assertFalse(ok_night)
            self.assertIn("outside_active_hours", reason_night)

            # 14:00 VN -> starts active session
            day_ts = datetime.datetime(2026, 12, 28, 14, 0, tzinfo=tz).timestamp()
            ok_day, _ = sched.can_play(now_ts=day_ts)
            self.assertTrue(ok_day)
            dur = sched.state.session_target_duration_s
            self.assertTrue(20 * 60 <= dur <= 40 * 60)

            # After session expires -> enters randomized 5-15 min break
            after_ts = day_ts + dur + 1.0
            ok_after, reason_after = sched.can_play(now_ts=after_ts)
            self.assertFalse(ok_after)
            self.assertIn("break", reason_after)
            break_len = sched.state.break_until - after_ts
            self.assertTrue(5 * 60 <= break_len <= 15 * 60)

            # Action delays stay within configured bounds (with occasional micro-pause)
            samples = [sched.sample_action_delay() for _ in range(200)]
            self.assertGreaterEqual(min(samples), 0.4)
            self.assertLessEqual(max(samples), 9.0)
            self.assertGreater(len(set(samples)), 50)  # Non-mechanical variation

    def test_process_lock_prevents_duplicate_instances(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lp = Path(td) / "bot.lock"
            l1 = ProcessLock(lp)
            l2 = ProcessLock(lp)
            self.assertTrue(l1.acquire())
            self.assertFalse(l2.acquire())
            l1.release()
            self.assertTrue(l2.acquire())
            l2.release()

    def test_credentials_security_and_redaction_and_turnstile_blocker(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            sec = td_path / "creds.json"
            sec.write_text(json.dumps({
                "email": "test@example.com",
                "password": "SuperSecretPassword123!",
                "registration_status": "blocked_turnstile_pending_owner",
                "turnstile_site_key": "0x4AAA",
            }))
            os.chmod(sec, 0o644)
            with self.assertRaises(PermissionError):
                load_credentials(sec)

            os.chmod(sec, 0o600)
            creds = load_credentials(sec)
            self.assertEqual(creds.email, "test@example.com")

            cfg = BotConfig(secrets_path=sec, state_dir=td_path / "st", logs_dir=td_path / "lg")
            logger = EventLogger(td_path / "lg" / "events.jsonl")
            rec = logger.emit("auth_test", password=creds.password, accessToken="tok123", email=creds.email)
            self.assertEqual(rec["password"], "***REDACTED***")
            self.assertEqual(rec["accessToken"], "***REDACTED***")
            log_text = (td_path / "lg" / "events.jsonl").read_text()
            self.assertNotIn("SuperSecretPassword123!", log_text)
            self.assertNotIn("tok123", log_text)

            sched = HumanScheduler(cfg.schedule, state_path=td_path / "st" / "sched.json")
            client = DawnGlassClient(cfg, logger, sched)
            with self.assertRaises(TurnstileRegistrationBlocker):
                client.ensure_registered()

            # Phase-1 API path guard blocks Gold Exchange & registration
            for blocked in BLOCKED_API_PREFIXES:
                with self.assertRaises(PermissionError):
                    client._assert_path_allowed(blocked + "test")

            # StateStore persists cleanly
            st = StateStore(td_path / "st" / "state.json")
            st.update(last_level=4, password="never_save_this")
            saved = json.loads((td_path / "st" / "state.json").read_text())
            self.assertEqual(saved["last_level"], 4)
            self.assertEqual(saved["password"], "***REDACTED***")


class TestWalletSIWEAuth(unittest.TestCase):
    DUMMY_KEY = "0x" + "11" * 32
    DUMMY_ADDR = "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A"
    FIXED_NOW = datetime.datetime(2026, 12, 28, 10, 16, 0, tzinfo=datetime.timezone.utc)

    def _build_siwe(
        self,
        *,
        domain: str = "dawnglass.online",
        address: str = DUMMY_ADDR,
        statement: str = "Sign in to Dawnglass. No transaction or gas fees.",
        uri: str = "https://dawnglass.online",
        version: str = "1",
        chain_id: int = EXPECTED_CHAIN_ID,
        nonce: str = "b96cdb8fd99d11a8068bca4201cc939ee7e9678ed0a5ad40",
        issued_at: str = "2026-12-28T10:15:18.897Z",
        expiration: str = "2026-12-28T10:20:18.897Z",
    ) -> str:
        return (
            f"{domain} wants you to sign in with your Ethereum account:\n"
            f"{address}\n\n"
            f"{statement}\n\n"
            f"URI: {uri}\n"
            f"Version: {version}\n"
            f"Chain ID: {chain_id}\n"
            f"Nonce: {nonce}\n"
            f"Issued At: {issued_at}\n"
            f"Expiration Time: {expiration}"
        )

    def test_siwe_validator_accepts_canonical_dawnglass_message(self) -> None:
        msg = self._build_siwe()
        parsed = validate_dawnglass_siwe(
            msg,
            expected_address=self.DUMMY_ADDR,
            expected_nonce="b96cdb8fd99d11a8068bca4201cc939ee7e9678ed0a5ad40",
            now_utc=self.FIXED_NOW,
        )
        self.assertEqual(parsed.domain, "dawnglass.online")
        self.assertEqual(parsed.uri, "https://dawnglass.online")
        self.assertEqual(parsed.chain_id, 57073)

    def test_siwe_validator_rejects_bad_domain_uri_chain_statement_expiry(self) -> None:
        bad_cases = [
            ("wrong_domain", self._build_siwe(domain="evil-dawnglass.online")),
            ("wrong_uri", self._build_siwe(uri="https://evil.example")),
            ("wrong_chain", self._build_siwe(chain_id=1)),
            ("wrong_addr", self._build_siwe(address="0x000000000000000000000000000000000000dEaD")),
            ("forbidden_approve", self._build_siwe(statement="Approve token transfer on Dawnglass. No transaction or gas fees.")),
            ("unknown_statement", self._build_siwe(statement="Sign arbitrary payload.")),
            ("expired", self._build_siwe(expiration="2026-12-28T10:15:59.000Z")),
            ("nonce_mismatch", self._build_siwe(nonce="11112222333344445555666677778888")),
        ]
        for label, bad_msg in bad_cases:
            with self.subTest(case=label):
                with self.assertRaises(SIWEValidationError):
                    validate_dawnglass_siwe(
                        bad_msg,
                        expected_address=self.DUMMY_ADDR,
                        expected_nonce="b96cdb8fd99d11a8068bca4201cc939ee7e9678ed0a5ad40",
                        now_utc=self.FIXED_NOW,
                    )

    def test_signer_derivation_and_mock_wallet_auth_success_and_no_secret_leak(self) -> None:
        self.assertEqual(derive_address(self.DUMMY_KEY), self.DUMMY_ADDR)
        sig = sign_eip191_message(self.DUMMY_KEY, self._build_siwe())
        self.assertTrue(sig.startswith("0x") and len(sig) == 132)

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            key_path = td_path / "test.key"
            key_path.write_text(self.DUMMY_KEY + "\n", encoding="utf-8")
            os.chmod(key_path, 0o600)

            sec_path = td_path / "account.json"
            sec_path.write_text(json.dumps({
                "email": "backup@example.com",
                "password": "BackupPassword123!",
                "registration_status": "blocked_turnstile_pending_owner",
                "turnstile_site_key": "0x4AAA",
            }), encoding="utf-8")
            os.chmod(sec_path, 0o600)
            session_path = td_path / "session.json"

            nonce = "b96cdb8fd99d11a8068bca4201cc939ee7e9678ed0a5ad40"
            canonical = self._build_siwe(nonce=nonce)
            captured_verify: dict[str, str] = {}

            def mock_get(path: str, token: str | None) -> dict:
                if path == "/v1/auth/ink":
                    return {"chainId": 57073, "enabled": True, "projectId": ""}
                if path == "/v1/auth/methods":
                    assert token == "fake_jwt_access_token_xyz"
                    return {"username": None, "address": self.DUMMY_ADDR}
                raise AssertionError(f"Unexpected GET {path}")

            def mock_post(path: str, body: dict) -> dict:
                if path == "/v1/auth/challenges":
                    self.assertEqual(body["purpose"], "login")
                    self.assertEqual(body["chainId"], 57073)
                    return {"challengeId": nonce, "canonicalMessage": canonical}
                if path == "/v1/auth/verifications":
                    captured_verify.update(body)
                    return {"accessToken": "fake_jwt_access_token_xyz", "unlinked": False}
                raise AssertionError(f"Unexpected POST {path}")

            auth = WalletSIWEAuthenticator(
                key_path=key_path,
                expected_address=self.DUMMY_ADDR,
                http_post_fn=mock_post,
                http_get_fn=mock_get,
            )
            res = auth.authenticate(purpose="login", now_utc=self.FIXED_NOW)
            self.assertEqual(res.status, "authenticated")
            self.assertEqual(res.access_token, "fake_jwt_access_token_xyz")
            self.assertEqual(captured_verify["challengeId"], nonce)
            self.assertTrue(captured_verify["signature"].startswith("0x"))

            # Verify 0600 session persistence & redaction in logs
            save_session_token(session_path, res.access_token or "", res.wallet_address)
            self.assertEqual(os.stat(session_path).st_mode & 0o777, 0o600)
            loaded = load_session_token(session_path)
            self.assertIsNotNone(loaded)
            assert loaded is not None
            self.assertEqual(loaded["accessToken"], "fake_jwt_access_token_xyz")

            logger = EventLogger(td_path / "events.jsonl")
            logger.emit(
                "wallet_auth_audit",
                wallet_address=res.wallet_address,
                private_key=self.DUMMY_KEY,
                signature=captured_verify["signature"],
                accessToken="fake_jwt_access_token_xyz",
            )
            log_text = (td_path / "events.jsonl").read_text(encoding="utf-8")
            self.assertNotIn(self.DUMMY_KEY, log_text)
            self.assertNotIn(captured_verify["signature"], log_text)
            self.assertNotIn("fake_jwt_access_token_xyz", log_text)

    def test_client_wallet_unlinked_raises_turnstile_blocker_and_preserves_backup_creds(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            key_path = td_path / "test.key"
            key_path.write_text(self.DUMMY_KEY + "\n", encoding="utf-8")
            os.chmod(key_path, 0o600)

            sec_path = td_path / "account.json"
            sec_path.write_text(json.dumps({
                "email": "backup@example.com",
                "password": "BackupPassword123!",
                "registration_status": "blocked_turnstile_pending_owner",
                "turnstile_site_key": "0x4AAA",
            }), encoding="utf-8")
            os.chmod(sec_path, 0o600)

            cfg = BotConfig(
                secrets_path=sec_path,
                session_path=td_path / "session.json",
                wallet_key_path=key_path,
                expected_wallet_address=self.DUMMY_ADDR,
                auth_mode="wallet",
                state_dir=td_path / "st",
                logs_dir=td_path / "lg",
            )
            logger = EventLogger(cfg.logs_dir / "events.jsonl")
            sched = HumanScheduler(cfg.schedule, state_path=cfg.state_dir / "sched.json")
            client = DawnGlassClient(cfg, logger, sched)

            nonce = "b96cdb8fd99d11a8068bca4201cc939ee7e9678ed0a5ad40"
            canonical = self._build_siwe(
                nonce=nonce,
                issued_at=(datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(seconds=5)).isoformat().replace("+00:00", "Z"),
                expiration=(datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(minutes=5)).isoformat().replace("+00:00", "Z"),
            )
            client.wallet_auth = WalletSIWEAuthenticator(
                key_path=key_path,
                expected_address=self.DUMMY_ADDR,
                http_get_fn=lambda path, _tok: {"chainId": 57073, "enabled": True, "projectId": ""},
                http_post_fn=lambda path, _body: (
                    {"challengeId": nonce, "canonicalMessage": canonical}
                    if path == "/v1/auth/challenges"
                    else {"unlinked": True}
                ),
            )

            with self.assertRaises(WalletTurnstileRegistrationBlocker):
                client.login_with_wallet()

            updated = json.loads(sec_path.read_text(encoding="utf-8"))
            self.assertEqual(updated["email"], "backup@example.com")
            self.assertEqual(updated["password"], "BackupPassword123!")
            self.assertEqual(updated["wallet_address"], self.DUMMY_ADDR)
            self.assertEqual(updated["registration_status"], "wallet_unlinked_turnstile_required")
            self.assertEqual(os.stat(sec_path).st_mode & 0o777, 0o600)


class _MockCDPWebSocket:
    """Offline mock WebSocket for testing AsyncCDPSession + Runtime.bindingCalled + watcher polling."""

    def __init__(self) -> None:
        self.sent: list[dict] = []
        self.eval_expressions: list[str] = []
        self.inbox: asyncio.Queue[str] = asyncio.Queue()
        self.eval_responder = None

    async def send(self, data: str) -> None:
        msg = json.loads(data)
        self.sent.append(msg)
        mid = msg["id"]
        method = msg["method"]
        params = msg.get("params") or {}
        if method == "Runtime.evaluate":
            expr = params.get("expression", "")
            self.eval_expressions.append(expr)
            val = self.eval_responder(expr) if self.eval_responder else None
            await self.inbox.put(json.dumps({"id": mid, "result": {"result": {"value": val}}}))
        else:
            await self.inbox.put(json.dumps({"id": mid, "result": {}}))

    async def recv(self) -> str:
        return await self.inbox.get()


class TestWalletRegisterBrowserAndWatcher(unittest.TestCase):
    DUMMY_KEY = "0x" + "11" * 32
    DUMMY_ADDR = "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A"
    FIXED_NOW = datetime.datetime(2026, 12, 28, 10, 16, 0, tzinfo=datetime.timezone.utc)

    def _build_siwe(self, statement: str = "Create a Dawnglass account. No transaction or gas fees.") -> str:
        return (
            f"dawnglass.online wants you to sign in with your Ethereum account:\n"
            f"{self.DUMMY_ADDR}\n\n"
            f"{statement}\n\n"
            f"URI: https://dawnglass.online\n"
            f"Version: 1\n"
            f"Chain ID: 57073\n"
            f"Nonce: b96cdb8fd99d11a8068bca4201cc939ee7e9678ed0a5ad40\n"
            f"Issued At: 2026-12-28T10:15:18.897Z\n"
            f"Expiration Time: 2026-12-28T10:20:18.897Z"
        )

    def test_headed_chrome_cmd_and_isolation_guards(self) -> None:
        cfg = BotConfig()
        cmd = build_headed_chrome_cmd(cfg)
        self.assertIn("--ozone-platform=x11", cmd)
        self.assertIn("--remote-debugging-port=9225", cmd)
        self.assertIn("--disable-blink-features=AutomationControlled", cmd)
        self.assertIn("--password-store=basic", cmd)
        self.assertIn("--window-size=1280,900", cmd)
        self.assertFalse(any(arg.startswith("--headless") for arg in cmd))

        bad_port_cfg = BotConfig(cdp_port=9223)
        with self.assertRaises(ValueError):
            build_headed_chrome_cmd(bad_port_cfg)

        bad_prof_cfg = BotConfig(chrome_profile_dir=Path("/home/user/.hermes/x-browser/profile-20261212"))
        with self.assertRaises(ValueError):
            build_headed_chrome_cmd(bad_prof_cfg)

        prof = cfg.chrome_profile_dir
        self.assertTrue(_cmdline_matches_bot_chrome(
            f"/opt/google/chrome/chrome --remote-debugging-port=9225 --user-data-dir={prof} about:blank\x00".encode(),
            9225, prof,
        ))
        self.assertFalse(_cmdline_matches_bot_chrome(
            f"/opt/google/chrome/chrome --type=renderer --remote-debugging-port=9225 --user-data-dir={prof}\x00".encode(),
            9225, prof,
        ))
        self.assertFalse(_cmdline_matches_bot_chrome(
            b"/opt/google/chrome/chrome --remote-debugging-port=9223 --user-data-dir=/home/user/.hermes/x-browser/profile-20261212\x00",
            9225, prof,
        ))

    def test_siwe_provider_bridge_rpc_and_security(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            key_path = td_path / "wallet.key"
            key_path.write_text(self.DUMMY_KEY + "\n", encoding="utf-8")
            os.chmod(key_path, 0o600)
            logger = EventLogger(td_path / "events.jsonl")

            bridge = SIWEProviderBridge(
                key_path=key_path,
                expected_address=self.DUMMY_ADDR,
                logger=logger,
            )
            self.assertEqual(bridge.handle_rpc("eth_requestAccounts"), [self.DUMMY_ADDR])
            self.assertEqual(bridge.handle_rpc("eth_accounts"), [self.DUMMY_ADDR])
            self.assertEqual(bridge.handle_rpc("eth_chainId"), "0xdef1")
            self.assertEqual(bridge.handle_rpc("net_version"), "57073")
            self.assertIsNone(bridge.handle_rpc("wallet_switchEthereumChain", [{"chainId": "0xdef1"}]))

            with self.assertRaises(PermissionError):
                bridge.handle_rpc("wallet_switchEthereumChain", [{"chainId": "0x1"}])

            # Hex-encoded canonical register SIWE (exact live DawnGlass statement) -> accepted & signed
            reg_msg = self._build_siwe("Create a new Dawnglass account with this wallet. No transaction or gas fees.")
            reg_hex = "0x" + reg_msg.encode("utf-8").hex()
            sig = bridge.handle_rpc("personal_sign", [reg_hex, self.DUMMY_ADDR], now_utc=self.FIXED_NOW)
            self.assertTrue(isinstance(sig, str) and sig.startswith("0x") and len(sig) == 132)
            self.assertEqual(sig, sign_eip191_message(self.DUMMY_KEY, reg_msg))

            # eth_sign also enforces strict SIWE text validation
            sig2 = bridge.handle_rpc("eth_sign", [self.DUMMY_ADDR, reg_hex], now_utc=self.FIXED_NOW)
            self.assertEqual(sig2, sig)

            # Blind hash / evil tx / typed data strictly refused
            with self.assertRaises(ValueError):
                bridge.handle_rpc("eth_sign", [self.DUMMY_ADDR, "0x" + "ff" * 32], now_utc=self.FIXED_NOW)
            with self.assertRaises(PermissionError):
                bridge.handle_rpc("eth_sendTransaction", [{"to": "0x000000000000000000000000000000000000dEaD"}])
            with self.assertRaises(PermissionError):
                bridge.handle_rpc("eth_signTypedData_v4", [self.DUMMY_ADDR, "{}"])

            # Provider JS script contains EIP-6963 & bridge name, never private key
            js = build_eip1193_provider_script(self.DUMMY_ADDR, 57073)
            self.assertIn("eip6963:announceProvider", js)
            self.assertIn("0xdef1", js)
            self.assertIn(BRIDGE_BINDING_NAME, js)
            self.assertNotIn(self.DUMMY_KEY, js)

            # Log audit: no key or signature leaked
            log_text = (td_path / "events.jsonl").read_text(encoding="utf-8")
            self.assertNotIn(self.DUMMY_KEY, log_text)
            self.assertNotIn(sig, log_text)

    def test_async_cdp_binding_and_watcher_auto_click_and_persist(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            key_path = td_path / "wallet.key"
            key_path.write_text(self.DUMMY_KEY + "\n", encoding="utf-8")
            os.chmod(key_path, 0o600)

            sec_path = td_path / "account.json"
            sec_path.write_text(json.dumps({
                "email": "backup@example.com",
                "password": "BackupPassword123!",
                "registration_status": "wallet_unlinked_turnstile_required",
                "wallet_address": self.DUMMY_ADDR,
                "turnstile_site_key": "0x4AAAAAAHFP2uRd-BWsNqan",
            }), encoding="utf-8")
            os.chmod(sec_path, 0o600)

            cfg = BotConfig(
                secrets_path=sec_path,
                session_path=td_path / "session.json",
                wallet_key_path=key_path,
                expected_wallet_address=self.DUMMY_ADDR,
                state_dir=td_path / "state",
                logs_dir=td_path / "logs",
            )
            logger = EventLogger(cfg.logs_dir / "bot_events.jsonl")
            state = StateStore(cfg.state_dir / "bot_state.json")

            now_iso = (datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(seconds=5)).isoformat().replace("+00:00", "Z")
            exp_iso = (datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(minutes=5)).isoformat().replace("+00:00", "Z")
            live_siwe = (
                f"dawnglass.online wants you to sign in with your Ethereum account:\n"
                f"{self.DUMMY_ADDR}\n\n"
                f"Create a Dawnglass account. No transaction or gas fees.\n\n"
                f"URI: https://dawnglass.online\n"
                f"Version: 1\n"
                f"Chain ID: 57073\n"
                f"Nonce: abcdef1234567890abcdef1234567890\n"
                f"Issued At: {now_iso}\n"
                f"Expiration Time: {exp_iso}"
            )
            expected_sig = sign_eip191_message(self.DUMMY_KEY, live_siwe)

            fake_token = "eyJhbGciOiJIUzI1NiJ9.mock_registered_access_token.sig"
            verified_tokens: list[str] = []

            def mock_verify(tok: str) -> dict:
                verified_tokens.append(tok)
                return {"username": None, "address": self.DUMMY_ADDR}

            flow = WalletRegisterBrowserFlow(
                cfg,
                logger,
                state,
                verify_token_fn=mock_verify,
            )

            async def _scenario() -> dict:
                ws = _MockCDPWebSocket()
                stage = {"step": 0, "clicked_create": False}

                def responder(expr: str):
                    if "cf-turnstile-response" in expr:
                        if stage["step"] == 0:
                            return json.dumps({
                                "url": "https://dawnglass.online/",
                                "hasToken": False,
                                "hasChoices": True,
                                "heading": "Ink · New wallet",
                                "hasCreateBtn": True,
                                "hasHumanCheck": True,
                                "tsTokenReady": True,
                                "tsIframe": True,
                                "tsLoadError": False,
                                "statusText": "",
                                "alertText": "",
                            })
                        return json.dumps({
                            "url": "https://dawnglass.online/",
                            "hasToken": True,
                            "hasChoices": False,
                            "heading": "",
                            "hasCreateBtn": False,
                            "hasHumanCheck": False,
                            "tsTokenReady": False,
                            "tsIframe": False,
                            "tsLoadError": False,
                            "statusText": "",
                            "alertText": "",
                        })
                    if "clicked_create_new_account" in expr:
                        stage["clicked_create"] = True
                        return "clicked_create_new_account"
                    if "vestigia.accessToken" in expr:
                        return fake_token
                    return "ok"

                ws.eval_responder = responder
                cdp = AsyncCDPSession(ws, flow.bridge, logger)
                await cdp.start()
                try:
                    # 1. Simulate Runtime.bindingCalled from page personal_sign (SIWE #2)
                    binding_payload = json.dumps({
                        "id": 7,
                        "method": "personal_sign",
                        "params": ["0x" + live_siwe.encode("utf-8").hex(), self.DUMMY_ADDR],
                    })
                    await ws.inbox.put(json.dumps({
                        "method": "Runtime.bindingCalled",
                        "params": {"name": BRIDGE_BINDING_NAME, "payload": binding_payload},
                    }))
                    await asyncio.sleep(0.05)
                    resolve_exprs = [e for e in ws.eval_expressions if "__dgWalletResolve(7, true," in e]
                    self.assertEqual(len(resolve_exprs), 1)
                    self.assertIn(expected_sig, resolve_exprs[0])

                    # 2. Poll step 0: Turnstile token ready -> auto-clicks "Create new account"
                    done0, last_ts, clicks, last_alert = await flow._poll_step(
                        cdp, last_click_ts=0.0, auto_clicks=0, last_alert=""
                    )
                    self.assertIsNone(done0)
                    self.assertTrue(stage["clicked_create"])
                    self.assertEqual(clicks, 1)

                    # 3. Poll step 1: accessToken appears -> verified & persisted
                    stage["step"] = 1
                    done1, _, _, _ = await flow._poll_step(
                        cdp, last_click_ts=last_ts, auto_clicks=clicks, last_alert=last_alert
                    )
                    self.assertIsNotNone(done1)
                    assert done1 is not None
                    return done1
                finally:
                    await cdp.close()

            completed = asyncio.run(_scenario())
            self.assertEqual(completed["status"], "wallet_registered")
            self.assertEqual(verified_tokens, [fake_token])

            # Session file created with 0600 and expected format
            self.assertEqual(os.stat(cfg.session_path).st_mode & 0o777, 0o600)
            sess = load_session_token(cfg.session_path)
            self.assertIsNotNone(sess)
            assert sess is not None
            self.assertEqual(sess["accessToken"], fake_token)
            self.assertEqual(sess["wallet_address"], self.DUMMY_ADDR)

            # Account metadata updated while preserving backup email/password & 0600
            acc = json.loads(sec_path.read_text(encoding="utf-8"))
            self.assertEqual(acc["registration_status"], "wallet_registered")
            self.assertEqual(acc["wallet_address"], self.DUMMY_ADDR)
            self.assertEqual(acc["email"], "backup@example.com")
            self.assertEqual(acc["password"], "BackupPassword123!")
            self.assertEqual(os.stat(sec_path).st_mode & 0o777, 0o600)

            # Secret-leak audit on logs & status files
            log_text = (cfg.logs_dir / "bot_events.jsonl").read_text(encoding="utf-8")
            status_text = (cfg.state_dir / "wallet_register_status.json").read_text(encoding="utf-8")
            for secret in (self.DUMMY_KEY, expected_sig, fake_token):
                self.assertNotIn(secret, log_text)
                self.assertNotIn(secret, status_text)
            self.assertIn("wallet_register_completed", log_text)


class TestColyseusCodecAndPlayLoop(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def test_msgpack_and_colyseus_frame_roundtrip(self) -> None:
        sample = {
            "requestId": "req-1234",
            "command": {"type": "world.move", "destination": {"x": 7, "y": 0}},
            "neg": -42,
            "bigNeg": -5000,
            "bigInt": 70000,
            "flt": 3.5,
            "flags": [True, False, None],
            "longStr": "x" * 300,
            "bin": b"\x01\x02\xff",
        }
        raw = msgpack_encode(sample)
        decoded = msgpack_decode(raw)
        self.assertEqual(decoded, sample)

        frame = encode_room_data_frame("world.command", sample)
        op, mtype, payload = decode_colyseus_frame(frame)
        self.assertEqual(op, OP_ROOM_DATA)
        self.assertEqual(mtype, "world.command")
        self.assertEqual(payload, sample)

        # JOIN_ROOM decode
        reconn = b"tok123"
        ser = b"none"
        join_frame = bytes([OP_JOIN_ROOM, len(reconn)]) + reconn + bytes([len(ser)]) + ser
        op_j, r_j, s_j = decode_colyseus_frame(join_frame)
        self.assertEqual((op_j, r_j, s_j), (OP_JOIN_ROOM, "tok123", "none"))

        # ERROR decode
        err_frame = bytes([OP_ERROR]) + msgpack_encode(4002) + msgpack_encode("bad token")
        op_e, code_e, msg_e = decode_colyseus_frame(err_frame)
        self.assertEqual((op_e, code_e, msg_e), (OP_ERROR, 4002, "bad token"))

    def test_world_snapshot_state_full_and_patch(self) -> None:
        st = WorldSnapshotState()
        s1 = st.apply({
            "revision": 1,
            "snapshot": {
                "character": {
                    "id": "c1",
                    "currentMapId": "LW-H0",
                    "position": {"x": 8, "y": 17},
                    "movementRemainingMs": 450,
                    "tempField": "drop_me",
                },
                "openBattles": [],
                "adventureEntities": [{"id": "to-mw-01", "kind": "transition"}],
            },
        })
        self.assertEqual(s1["character"]["currentMapId"], "LW-H0")
        self.assertGreater(s1["character"]["movementReadyAt"], 0)

        s2 = st.apply({
            "baseRevision": 1,
            "revision": 2,
            "patch": {
                "characterId": "c1",
                "changes": {"currentMapId": "MW-01", "position": {"x": 7, "y": 23}, "movementRemainingMs": 0},
                "removed": ["tempField"],
            },
            "openBattles": [],
            "adventureEntities": [],
        })
        self.assertEqual(s2["character"]["currentMapId"], "MW-01")
        self.assertNotIn("tempField", s2["character"])
        self.assertEqual(s2["character"]["movementReadyAt"], 0)

        # Desync must raise RuntimeError
        with self.assertRaises(RuntimeError):
            st.apply({"baseRevision": 99, "revision": 100, "patch": {"characterId": "c1", "changes": {}, "removed": []}})

    def test_plan_next_action_quest_lifecycle_and_safe_encounters(self) -> None:
        base_char = {
            "id": "c1",
            "level": 1,
            "currentMapId": "LW-H0",
            "position": {"x": 8, "y": 17},
            "adventureQuest": {
                "encounterGroups": [
                    {
                        "id": "roaming-mossling-mw-01-1",
                        "mapId": "MW-01",
                        "encounterType": "mossling",
                        "enemyEncounterTypes": ["mossling"],
                        "position": {"x": 18, "y": 15},
                        "size": 1,
                        "respawnAt": 0,
                    },
                    {
                        "id": "roaming-mossling-mw-01-big",
                        "mapId": "MW-01",
                        "encounterType": "mossling",
                        "enemyEncounterTypes": ["mossling", "mossling", "dewcap"],
                        "position": {"x": 8, "y": 20},
                        "size": 3,
                        "respawnAt": 0,
                    },
                    {
                        "id": "roaming-dewcap-mw-01-respawn",
                        "mapId": "MW-01",
                        "encounterType": "dewcap",
                        "enemyEncounterTypes": ["dewcap"],
                        "position": {"x": 7, "y": 21},
                        "size": 1,
                        "respawnAt": 9999999999999,
                    },
                ]
            },
        }

        # Stage 1: first_steps available -> accept at LW-H0 patient_lantern
        c1 = {**base_char, "questProgress": [["first_steps", "available", [0, 0]]]}
        p1 = self.engine.plan_next_action(c1)
        self.assertEqual(p1.kind, "accept_quest")
        self.assertEqual(p1.quest_id, "first_steps")
        self.assertEqual(p1.target_map_id, "LW-H0")
        self.assertEqual(p1.entity_id, "patient_lantern")

        # Stage 2: active, visit 0/1 -> quest_visit MW-01
        c2 = {**base_char, "questProgress": [["first_steps", "active", [0, 0]]]}
        p2 = self.engine.plan_next_action(c2)
        self.assertEqual(p2.kind, "quest_visit")
        self.assertEqual(p2.target_map_id, "MW-01")

        # Stage 3: active on MW-01, visit 1/1, kill 0/2 -> quest_kill mossling on MW-01
        c3 = {**base_char, "currentMapId": "MW-01", "questProgress": [["first_steps", "active", [1, 0]]]}
        p3 = self.engine.plan_next_action(c3)
        self.assertEqual(p3.kind, "quest_kill")
        self.assertEqual(p3.monster_id, "mossling")
        self.assertEqual(p3.target_map_id, "MW-01")

        # Safe encounter selector must skip size=3 and respawning group, choosing solo mossling
        grp = self.engine.choose_safe_encounter_group(c3, target_monster_id="mossling", now_ms=1000)
        self.assertIsNotNone(grp)
        assert grp is not None
        self.assertEqual(grp["id"], "roaming-mossling-mw-01-1")

        # Stage 4: return -> claim_quest at LW-H0 patient_lantern
        c4 = {**base_char, "currentMapId": "MW-01", "questProgress": [["first_steps", "return", [1, 2]]]}
        p4 = self.engine.plan_next_action(c4)
        self.assertEqual(p4.kind, "claim_quest")
        self.assertEqual(p4.quest_id, "first_steps")
        self.assertEqual(p4.target_map_id, "LW-H0")
        self.assertEqual(p4.entity_id, "patient_lantern")

        # Stage 5: active main quest (lanterns_in_moss) beats distant available side quest (nell_bloom on MW-22)
        c4b = {
            **base_char,
            "level": 2,
            "currentMapId": "LW-H0",
            "questProgress": [
                ["first_steps", "complete", [1, 2]],
                ["lanterns_in_moss", "active", [0, 0, 0]],
                ["nell_bloom", "available", [0, 0]],
            ],
        }
        p4b = self.engine.plan_next_action(c4b)
        self.assertEqual(p4b.kind, "quest_lantern")
        self.assertEqual(p4b.quest_id, "lanterns_in_moss")
        self.assertEqual(p4b.entity_id, "moss_lantern_1")
        self.assertEqual(p4b.target_map_id, "MW-01")

        # Stage 6: complete -> fall back to optimal hunting plan
        c5 = {**base_char, "level": 5, "currentMapId": "MW-01", "questProgress": [["first_steps", "complete", [1, 2]]]}
        p5 = self.engine.plan_next_action(c5)
        self.assertEqual(p5.kind, "hunt")
        self.assertIn(p5.monster_id, ("glasswing", "glasswing_needle", "glasswing_nibbler"))

    def test_battle_los_barrier_avoidance_and_cast_limits(self) -> None:
        barriers = [{"x": 5, "y": 5}]
        self.assertFalse(has_line_of_sight({"x": 3, "y": 5}, {"x": 7, "y": 5}, barriers))
        self.assertTrue(has_line_of_sight({"x": 3, "y": 4}, {"x": 7, "y": 5}, barriers))

        # Blocked directly by barrier -> should move to a clear-LOS firing cell instead of casting into barrier
        battle = {
            "phase": "ACTIVE",
            "activeUnitId": "player",
            "barriers": [{"x": 5, "y": 5}],
            "units": {
                "player": {
                    "id": "player", "team": "player", "alive": True, "ap": 6, "mp": 3,
                    "position": {"x": 3, "y": 5}, "walkedThisTurn": 0,
                    "knownSpellIds": ["farstrider_fleet_arrow", "farstrider_briar_pin"],
                    "cooldowns": {}, "castsThisTurn": {}, "castsOnTarget": {},
                },
                "e1": {
                    "id": "e1", "team": "enemy", "alive": True, "hp": 44,
                    "position": {"x": 7, "y": 5}, "resistances": {"air": 0, "earth": 0},
                },
            },
        }
        cmd = self.engine.choose_battle_action(battle, primary_element="earth", player_attrs={"earth": 10})
        self.assertEqual(cmd["type"], "battle.move")
        self.assertNotEqual(cmd["destination"], {"x": 5, "y": 5})

        # Respects maxCastsPerTarget (briar_pin=1, fleet_arrow=2) -> ends turn once exhausted
        battle_capped = {
            "phase": "ACTIVE",
            "activeUnitId": "player",
            "barriers": [],
            "units": {
                "player": {
                    "id": "player", "team": "player", "alive": True, "ap": 6, "mp": 0,
                    "position": {"x": 3, "y": 5}, "walkedThisTurn": 3,
                    "knownSpellIds": ["farstrider_fleet_arrow", "farstrider_briar_pin"],
                    "cooldowns": {},
                    "castsThisTurn": {"farstrider_fleet_arrow": 2, "farstrider_briar_pin": 1},
                    "castsOnTarget": {"farstrider_fleet_arrow:e1": 2, "farstrider_briar_pin:e1": 1},
                },
                "e1": {
                    "id": "e1", "team": "enemy", "alive": True, "hp": 20,
                    "position": {"x": 7, "y": 5}, "resistances": {"air": 0, "earth": 0},
                },
            },
        }
        cmd_end = self.engine.choose_battle_action(battle_capped, primary_element="earth")
        self.assertEqual(cmd_end["type"], "battle.end_turn")

    def test_mocked_end_to_end_quest_play_loop(self) -> None:
        """Full mocked play loop: accept first_steps -> travel MW-01 -> win 2 battles -> return LW-H0 -> claim."""
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            sec = td_path / "account.json"
            sec.write_text(json.dumps({
                "email": "mock@example.com",
                "password": "MockPassword123!",
                "registration_status": "wallet_registered",
                "turnstile_site_key": "0x4AAA",
                "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A",
            }), encoding="utf-8")
            os.chmod(sec, 0o600)

            cfg = BotConfig(
                secrets_path=sec,
                session_path=td_path / "session.json",
                state_dir=td_path / "state",
                logs_dir=td_path / "logs",
                schedule=ScheduleConfig(
                    active_start_hour=0,
                    active_end_hour=24,
                    action_delay_min_s=0.0,
                    action_delay_max_s=0.0,
                    micro_pause_prob=0.0,
                    random_side_action_prob=0.0,
                    skip_tick_prob=0.0,
                ),
            )
            bot = DawnGlassBot(cfg)
            bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0  # Instant in offline test

            # Simulated server state
            server = {
                "char": {
                    "id": "char-1",
                    "name": "HeroMain",
                    "classId": "farstrider",
                    "level": 1,
                    "xp": 0,
                    "hp": 119,
                    "derivedStats": {"maxHp": 119},
                    "energy": 1000,
                    "gold": 0,
                    "currentMapId": "LW-H0",
                    "position": {"x": 8, "y": 17},
                    "attributes": {"air": 0, "fire": 0, "earth": 0, "water": 0, "vitality": 0},
                    "characterPoints": 0,
                    "spellPoints": 0,
                    "spellRanks": {},
                    "knownSpellIds": ["farstrider_fleet_arrow", "farstrider_briar_pin"],
                    "inventory": [],
                    "trackedQuestId": None,
                    "questProgress": [["first_steps", "available", [0, 0]]],
                    "adventureQuest": {
                        "encounterGroups": [
                            {
                                "id": "roaming-mossling-mw-01-1",
                                "mapId": "MW-01",
                                "encounterType": "mossling",
                                "enemyEncounterTypes": ["mossling"],
                                "position": {"x": 15, "y": 15},
                                "size": 1,
                                "respawnAt": 0,
                            },
                            {
                                "id": "roaming-mossling-mw-01-3",
                                "mapId": "MW-01",
                                "encounterType": "mossling",
                                "enemyEncounterTypes": ["mossling"],
                                "position": {"x": 19, "y": 18},
                                "size": 1,
                                "respawnAt": 0,
                            },
                        ]
                    },
                },
                "battle": None,
                "calls": [],
            }

            def _snap():
                return {"character": dict(server["char"]), "openBattles": [], "adventureEntities": []}

            bot.client.login = lambda prefer_browser=True: None
            bot.client.list_characters = lambda: [dict(server["char"])]
            bot.client.get_character = lambda cid: dict(server["char"])
            bot.client.get_world = lambda cid: _snap()

            def mock_world_move(cid, x, y):
                server["calls"].append(("move", server["char"]["currentMapId"], x, y))
                server["char"]["position"] = {"x": x, "y": y}
                return _snap()

            def mock_world_interact(cid, eid):
                server["calls"].append(("interact", server["char"]["currentMapId"], eid))
                if eid == "to-mw-01":
                    server["char"]["currentMapId"] = "MW-01"
                    server["char"]["position"] = {"x": 7, "y": 23}
                    qp = server["char"]["questProgress"][0]
                    if qp[1] == "active":
                        qp[2][0] = 1
                elif eid == "to-lw-h0":
                    server["char"]["currentMapId"] = "LW-H0"
                    server["char"]["position"] = {"x": 7, "y": 0}
                return _snap()

            def mock_quest_action(cid, atype, qid):
                server["calls"].append(("quest", atype, qid))
                qp = server["char"]["questProgress"][0]
                if atype == "accept":
                    qp[1] = "active"
                elif atype == "track":
                    server["char"]["trackedQuestId"] = qid
                elif atype == "claim":
                    qp[1] = "complete"
                    server["char"]["xp"] += 180
                    server["char"]["gold"] += 20
                    server["char"]["level"] = 2
                return dict(server["char"])

            def mock_start_battle(cid, enc_id=None):
                server["calls"].append(("start_battle", enc_id))
                server["battle"] = {
                    "phase": "PLACEMENT",
                    "activeUnitId": "player",
                    "round": 1,
                    "barriers": [],
                    "units": {
                        "player": {
                            "id": "player", "team": "player", "alive": True, "ap": 6, "mp": 3,
                            "position": {"x": 2, "y": 5}, "walkedThisTurn": 0,
                            "knownSpellIds": ["farstrider_fleet_arrow", "farstrider_briar_pin"],
                            "cooldowns": {}, "castsThisTurn": {}, "castsOnTarget": {},
                        },
                        "e1": {
                            "id": "e1", "team": "enemy", "alive": True, "hp": 10,
                            "position": {"x": 6, "y": 5}, "resistances": {"air": 0, "earth": 0},
                        },
                    },
                }
                return dict(server["battle"])

            def mock_get_battle(cid):
                if server["battle"] is None:
                    raise ApiHttpError(404, "GET", f"/v1/battles/{cid}", "no battle")
                return dict(server["battle"])

            def mock_battle_cmd(cid, cmd):
                b = server["battle"]
                if cmd["type"] == "battle.ready":
                    b["phase"] = "ACTIVE"
                elif cmd["type"] == "battle.move":
                    b["units"]["player"]["position"] = cmd["destination"]
                    b["units"]["player"]["walkedThisTurn"] += 2
                    b["units"]["player"]["mp"] = max(0, b["units"]["player"]["mp"] - 2)
                elif cmd["type"] == "battle.cast":
                    b["units"]["e1"]["hp"] = 0
                    b["units"]["e1"]["alive"] = False
                    b["phase"] = "COMPLETED"
                    b["winner"] = "player"
                    server["char"]["xp"] += 55
                    server["char"]["gold"] += 3
                    qp = server["char"]["questProgress"][0]
                    if qp[1] == "active":
                        qp[2][1] = min(2, qp[2][1] + 1)
                        if qp[2][0] >= 1 and qp[2][1] >= 2:
                            qp[1] = "return"
                return dict(b)

            bot.client.world_move = mock_world_move
            bot.client.world_interact = mock_world_interact
            bot.client.quest_action = mock_quest_action
            bot.client.start_battle = mock_start_battle
            bot.client.get_battle = mock_get_battle
            bot.client.battle_command = mock_battle_cmd

            # Run 5 cycles: accept -> visit MW-01 -> kill #1 -> kill #2 -> return LW-H0 & claim
            outcomes = [bot.run_single_cycle(allow_idle_skip=False) for _ in range(5)]
            self.assertEqual([o["plan_kind"] for o in outcomes], [
                "accept_quest",
                "quest_visit",
                "quest_kill",
                "quest_kill",
                "claim_quest",
            ])
            self.assertEqual(server["char"]["questProgress"][0][1], "complete")
            self.assertEqual(server["char"]["gold"], 26)   # 3 + 3 + 20
            self.assertEqual(server["char"]["xp"], 290)    # 55 + 55 + 180
            self.assertEqual(bot.state.data["battles_won"], 2)
            self.assertEqual(bot.state.data["quests_completed"], 1)
            self.assertEqual(bot.state.data["last_map_id"], "LW-H0")


class TestAuditFixesAndResilience(unittest.TestCase):
    """Regression tests for all bugs fixed during the DawnGlass bot audit."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def _make_bot(self, td_path: Path) -> DawnGlassBot:
        td_path.mkdir(parents=True, exist_ok=True)
        sec = td_path / "account.json"
        sec.write_text(json.dumps({
            "email": "audit@example.com",
            "password": "AuditPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = BotConfig(
            secrets_path=sec,
            session_path=td_path / "session.json",
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=ScheduleConfig(
                active_start_hour=0,
                active_end_hour=24,
                action_delay_min_s=0.0,
                action_delay_max_s=0.0,
                micro_pause_prob=0.0,
                random_side_action_prob=0.0,
                skip_tick_prob=0.0,
            ),
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        return bot

    def test_dismantle_guards_live_affixes_recyclable_equipped_req_level_and_payload(self) -> None:
        # 1. Live API Rare with integer tier 3/4 mono-element roll inside equipmentRoll.affixes -> NEVER dismantle
        rare_t3_live = {
            "id": "uuid-rare-t3",
            "definitionId": "mossbound_ring",
            "slot": "ring",
            "rarity": "rare",
            "bonuses": {"fire": 4, "vitality": 1},
            "cardSlots": 1,
            "insertedCards": [],
            "equipped": False,
            "equipmentRoll": {
                "itemLevel": 10,
                "implicit": {"vitality": 1},
                "affixes": [{"stat": "fire", "tier": 3, "value": 4, "min": 3, "max": 4}],
            },
        }
        d_t3 = self.engine.evaluate_equipment(rare_t3_live, primary_element="earth", current_equipped_score=20.0, player_level=10)
        self.assertEqual(d_t3.action, "keep_sell_market")

        # 2. Non-recyclable pet/mount/quest items (Hearth Hound dog, Trail Horse, Patient Lantern Charm) -> NEVER dismantle
        for def_id, slot in (("hearth_hound", "pet"), ("trail_horse", "mount"), ("patient_lantern_charm", "amulet")):
            item = {
                "id": f"uuid-{def_id}",
                "definitionId": def_id,
                "slot": slot,
                "equipped": False,
                "bonuses": {"vitality": 1},
                "cardSlots": 0,
                "insertedCards": [],
            }
            dec = self.engine.evaluate_equipment(item, primary_element="earth", current_equipped_score=99.0, player_level=5)
            self.assertNotEqual(dec.action, "dismantle", f"{def_id} must never be dismantled")
            self.assertEqual(dec.action, "keep_protected")

        # 3. Equipped item -> NEVER dismantle
        equipped_junk = {
            "id": "uuid-eq", "definitionId": "mossbound_ring", "slot": "ring",
            "rarity": "common", "equipped": True, "bonuses": {"water": 1}, "cardSlots": 0, "insertedCards": [],
        }
        d_eq = self.engine.evaluate_equipment(equipped_junk, primary_element="earth", current_equipped_score=50.0, player_level=5)
        self.assertEqual(d_eq.action, "keep_equipped")

        # 4. Higher requiredCharacterLevel upgrade -> keep_future_upgrade (do NOT fail equip loop or dismantle)
        high_lv_upgrade = {
            "id": "uuid-hi", "slot": "weapon", "rarity": "uncommon", "level": 15,
            "requiredCharacterLevel": 15, "equipped": False, "bonuses": {"earth": 12}, "cardSlots": 0, "insertedCards": [],
        }
        d_hi = self.engine.evaluate_equipment(high_lv_upgrade, primary_element="earth", current_equipped_score=3.0, player_level=2)
        self.assertEqual(d_hi.action, "keep_future_upgrade")

        # 5. forge_dismantle sends exact ForgeWorkshop contract: {"action": "dismantle", "itemIds": [id]}
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            captured = {}

            def mock_api(path, method="GET", body=None, idempotent=False, auth_required=True, **kw):
                captured.update({"path": path, "method": method, "body": body, "idempotent": idempotent})
                return {"dust": 2}

            bot.client.api_request = mock_api
            bot.client.forge_dismantle("char-1", "item-uuid-1")
            self.assertEqual(captured["path"], "/v1/characters/char-1/forge")
            self.assertEqual(captured["method"], "POST")
            self.assertEqual(captured["body"], {"action": "dismantle", "itemIds": ["item-uuid-1"]})
            self.assertTrue(captured["idempotent"])

    def test_arena_obstacles_resistance_fallback_and_battle_reject_loop_termination(self) -> None:
        # 1. Arena obstacles loaded from arenas.json block movement & sight
        self.assertGreaterEqual(len(self.catalog.arenas), 27)
        move_obs, sight_obs = self.catalog.arena_obstacles("amberhollow-resin-pools-v1")
        self.assertGreater(len(move_obs), len(sight_obs))  # Pools block movement, not sight

        # Obstacle at (5,5) inside mosswake-dewroot-clearing-v1? Let's test default arena obstacle (6,3)
        battle_obs = {
            "phase": "ACTIVE",
            "activeUnitId": "player",
            "barriers": [],
            "encounterType": "glasswing_needle",
            "units": {
                "player": {
                    "id": "player", "team": "player", "alive": True, "ap": 6, "mp": 3,
                    "position": {"x": 4, "y": 3}, "walkedThisTurn": 0,
                    "knownSpellIds": ["farstrider_fleet_arrow", "farstrider_briar_pin"],
                    "spellRanks": {"farstrider_briar_pin": 2},
                    "cooldowns": {}, "castsThisTurn": {}, "castsOnTarget": {},
                },
                "e1": {
                    "id": "e1", "team": "enemy", "alive": True, "hp": 80,
                    "encounterType": "glasswing_needle",  # No inline resistances -> must use catalog (-10% earth, +20% air)
                    "position": {"x": 8, "y": 3},
                },
            },
        }
        # Direct LOS (4,3)->(8,3) is blocked by default arena obstacles (6,3) and (7,3) -> must move!
        cmd = self.engine.choose_battle_action(battle_obs, primary_element="earth", player_attrs={"earth": 20})
        self.assertEqual(cmd["type"], "battle.move")
        self.assertNotIn((cmd["destination"]["x"], cmd["destination"]["y"]), {(6, 3), (7, 3)})

        # Clear LOS against glasswing_needle (no inline resistances) -> must pick Earth briar_pin over Air fleet_arrow
        battle_clear = {
            **battle_obs,
            "units": {
                "player": {**battle_obs["units"]["player"], "position": {"x": 4, "y": 5}, "mp": 0, "walkedThisTurn": 2},
                "e1": {**battle_obs["units"]["e1"], "position": {"x": 8, "y": 5}},
            },
        }
        cmd_cast = self.engine.choose_battle_action(battle_clear, primary_element="earth", player_attrs={"earth": 20})
        self.assertEqual(cmd_cast["type"], "battle.cast")
        self.assertEqual(cmd_cast["spellId"], "farstrider_briar_pin")

        # 2. Battle reject loop forces battle.end_turn after 5 rejections and terminates cleanly
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            sent_cmds = []
            state_b = {
                "phase": "ACTIVE",
                "round": 1,
                "activeUnitId": "player",
                "barriers": [],
                "units": {
                    "player": {
                        "id": "player", "team": "player", "alive": True, "ap": 6, "mp": 2,
                        "position": {"x": 2, "y": 5}, "walkedThisTurn": 0,
                        "knownSpellIds": ["farstrider_fleet_arrow"],
                        "cooldowns": {}, "castsThisTurn": {}, "castsOnTarget": {},
                    },
                    "e1": {
                        "id": "e1", "team": "enemy", "alive": True, "hp": 40,
                        "position": {"x": 6, "y": 5}, "resistances": {"air": 0},
                    },
                },
            }

            def mock_cmd(cid, cmd):
                sent_cmds.append(cmd["type"])
                if cmd["type"] == "battle.end_turn":
                    state_b["phase"] = "COMPLETED"
                    state_b["winner"] = "player"
                    return dict(state_b)
                raise ApiHttpError(400, "POST", f"/v1/battles/{cid}/commands", "REJECTED")

            bot.client.battle_command = mock_cmd
            bot.client.get_battle = lambda cid: dict(state_b)
            res = bot._run_battle_to_completion("char-1", "earth", {"earth": 10}, initial_battle=dict(state_b))
            self.assertEqual(res["phase"], "COMPLETED")
            self.assertIn("battle.end_turn", sent_cmds)
            self.assertLessEqual(len(sent_cmds), 8)

    def test_scheduler_stale_session_does_not_waste_slot_and_clock_skew_guard(self) -> None:
        tz = ZoneInfo("Asia/Ho_Chi_Minh")
        with tempfile.TemporaryDirectory() as td:
            sp = Path(td) / "sched.json"
            sched = HumanScheduler(
                ScheduleConfig(
                    active_start_hour=8,
                    active_end_hour=23,
                    min_session_minutes=20,
                    max_session_minutes=40,
                    min_break_minutes=5,
                    max_break_minutes=15,
                ),
                state_path=sp,
                rng=random.Random(7),
            )
            # Simulate session started at 17:45 with 20-min target (ended 18:05)
            t_start = datetime.datetime(2026, 12, 28, 17, 45, tzinfo=tz).timestamp()
            ok0, _ = sched.can_play(now_ts=t_start)
            self.assertTrue(ok0)
            sched.state.session_target_duration_s = 20 * 60.0
            sched.save_state()

            # Case A: right after session ends (18:06, 1 min past end) -> enters remaining break
            t_right_after = t_start + 21 * 60.0
            ok_break, reason_break = sched.can_play(now_ts=t_right_after)
            self.assertFalse(ok_break)
            self.assertIn("break", reason_break)

            # Case B: stale session from yesterday (overnight) -> break already elapsed -> starts fresh session immediately!
            sched.state.session_started_at = t_start
            sched.state.session_target_duration_s = 20 * 60.0
            sched.state.break_until = 0.0
            sched.save_state()
            t_next_morning = datetime.datetime(2026, 12, 29, 8, 5, tzinfo=tz).timestamp()
            ok_morning, reason_morning = sched.can_play(now_ts=t_next_morning)
            self.assertTrue(ok_morning, f"Expected fresh session next morning, got: {reason_morning}")
            self.assertEqual(reason_morning, "active_session")

            # Case C: corrupt far-future break_until (clock skew) -> auto-sanitized instead of stuck forever
            sched.state.break_until = t_next_morning + 999999.0
            sched.save_state()
            ok_skew, _ = sched.can_play(now_ts=t_next_morning + 10.0)
            self.assertTrue(ok_skew)

    def test_process_lock_preserves_holder_pid_on_contention(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lp = Path(td) / "bot.lock"
            l1 = ProcessLock(lp)
            l2 = ProcessLock(lp)
            self.assertTrue(l1.acquire())
            pid_before = lp.read_text().strip()
            self.assertEqual(pid_before, str(os.getpid()))
            self.assertFalse(l2.acquire())
            # Competing lock attempt must NOT truncate the lock file!
            self.assertEqual(lp.read_text().strip(), pid_before)
            l1.release()

    def test_api_401_refresh_and_transient_503_does_not_resign_siwe(self) -> None:
        import io
        import urllib.error
        import urllib.request

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            bot = self._make_bot(td_path)
            save_session_token(bot.config.session_path, "expired_tok", "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A")

            # 1. Transient 503 during _try_resume_saved_session must propagate, NOT trigger SIWE sign
            siwe_calls = []
            bot.client.wallet_auth.authenticate = lambda **kw: siwe_calls.append(kw)
            bot.client.api_request = lambda *a, **kw: (_ for _ in ()).throw(ApiHttpError(503, "GET", "/v1/auth/methods", "down"))
            with self.assertRaises(ApiHttpError):
                bot.client.login_with_wallet()
            self.assertEqual(len(siwe_calls), 0)

            # 2. 401 on authenticated API call triggers refresh_auth() exactly once and replays request
            bot2 = self._make_bot(td_path)
            bot2.client._access_token = "old_token"
            refresh_calls = []

            def fake_refresh():
                refresh_calls.append(1)
                bot2.client._access_token = "fresh_token"

            bot2.client.refresh_auth = fake_refresh

            orig_urlopen = urllib.request.urlopen
            call_tokens = []

            class _FakeResp:
                def __init__(self, data: bytes):
                    self._data = data
                def read(self):
                    return self._data
                def __enter__(self):
                    return self
                def __exit__(self, *a):
                    return False

            def mock_urlopen(req, timeout=15):
                auth_h = req.get_header("Authorization")
                call_tokens.append(auth_h)
                if auth_h == "Bearer old_token":
                    raise urllib.error.HTTPError(req.full_url, 401, "Unauthorized", {}, io.BytesIO(b'{"error":{"code":"UNAUTHORIZED"}}'))
                return _FakeResp(b'{"data":{"ok":true}}')

            urllib.request.urlopen = mock_urlopen
            try:
                res = bot2.client.api_request("/v1/characters")
                self.assertEqual(res, {"ok": True})
                self.assertEqual(len(refresh_calls), 1)
                self.assertEqual(call_tokens, ["Bearer old_token", "Bearer fresh_token"])
            finally:
                urllib.request.urlopen = orig_urlopen

    def test_quest_409_conflict_consumable_instance_id_and_inspect_trace_resolution(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            # 1. Plan resolves trace_nell via NPC nell's map (MW-22) and live adventureEntities
            char_lwh0 = {
                "id": "c1", "level": 2, "currentMapId": "LW-H0", "position": {"x": 8, "y": 17},
                "questProgress": [["nell_bloom", "active", [0, 0]]],
            }
            p_travel = self.engine.plan_next_action(char_lwh0, {"adventureEntities": []})
            self.assertEqual(p_travel.kind, "quest_inspect")
            self.assertEqual(p_travel.target_map_id, "MW-22")
            self.assertEqual(p_travel.entity_id, "trace_nell")

            char_mw22 = {**char_lwh0, "currentMapId": "MW-22"}
            p_live = self.engine.plan_next_action(
                char_mw22,
                {"adventureEntities": [{"id": "trace_nell", "kind": "vestige", "x": 14, "y": 9, "available": True}]},
            )
            self.assertEqual(p_live.kind, "quest_inspect")
            self.assertEqual(p_live.entity_pos, {"x": 14, "y": 9})

            # 2. Consumable uses inventory instance UUID (not definitionId) & 409 quest accept skips cleanly
            used_ids = []
            char_low = {
                "id": "c1", "name": "HeroMain", "classId": "farstrider", "level": 15, "xp": 0,
                "hp": 100, "derivedStats": {"maxHp": 200}, "energy": 800, "gold": 10,
                "currentMapId": "AH-07", "position": {"x": 5, "y": 5},
                "attributes": {"air": 60, "fire": 0, "earth": 0, "water": 0, "vitality": 15},
                "characterPoints": 0, "spellPoints": 0, "spellRanks": {}, "knownSpellIds": ["farstrider_fleet_arrow"],
                "inventory": [
                    {"id": "meal-uuid-999", "definitionId": "glazed_ember_eel", "quantity": 2},
                ],
                "questProgress": [["first_steps", "available", [0, 0]]],
                "adventureQuest": {"encounterGroups": []},
            }
            bot.client.login = lambda prefer_browser=True: None
            bot.client.list_characters = lambda: [dict(char_low)]
            bot.client.get_character = lambda cid: dict(char_low)
            bot.client.get_world = lambda cid: {"character": dict(char_low), "openBattles": [], "adventureEntities": []}
            bot.client.get_battle = lambda cid: (_ for _ in ()).throw(ApiHttpError(404, "GET", f"/v1/battles/{cid}", "none"))

            def mock_use(cid, iid):
                used_ids.append(iid)
                char_low["hp"] = 200
                return dict(char_low)

            bot.client.use_consumable = mock_use
            bot.client.travel_to_map = lambda *a, **kw: {"character": dict(char_low)}
            bot.client.approach_and_interact = lambda *a, **kw: {"character": dict(char_low)}
            bot.client.quest_action = lambda cid, t, q: (_ for _ in ()).throw(ApiHttpError(409, "POST", "/v1/quests", "already accepted"))

            out = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(used_ids, ["meal-uuid-999"])
            self.assertEqual(out["status"], "ok")
            self.assertEqual(out["outcome"]["status"], "conflict_skipped")

            # 3. Verify cycle_plan log line preserved string severity "INFO" (not integer char level!)
            lines = (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines()
            plan_recs = [json.loads(l) for l in lines if json.loads(l).get("event") == "cycle_plan"]
            self.assertEqual(len(plan_recs), 1)
            self.assertEqual(plan_recs[0]["level"], "INFO")
            self.assertEqual(plan_recs[0]["char_level"], 15)

    def test_logger_rotation_secret_string_redaction_corrupt_state_and_no_blank_chrome_screenshot(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            # 1. String-level secret redaction + log rotation
            lg = EventLogger(td_path / "events.jsonl", max_bytes=1024, backup_count=2)
            fake_jwt = "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxMjM0NTY3ODkwIn0.abcdefghijklmnop123456"
            fake_key = "0x" + "ab" * 32
            for i in range(25):
                lg.emit("err_test", level="ERROR", error=f"Auth failed Bearer {fake_jwt} key={fake_key} idx={i}")
            log_all = (td_path / "events.jsonl").read_text()
            self.assertTrue((td_path / "events.jsonl.1").exists())
            self.assertNotIn(fake_jwt, log_all)
            self.assertNotIn(fake_key, log_all)
            self.assertIn("***REDACTED***", log_all)

            # 2. Corrupt state recovery preserves backup and restores defaults
            st_path = td_path / "bot_state.json"
            st_path.write_text("{corrupt json!!!", encoding="utf-8")
            st = StateStore(st_path)
            self.assertEqual(st.data["consecutive_errors"], 0)
            self.assertTrue((td_path / "bot_state.corrupt.json").exists())
            st.update(last_level=3)
            self.assertEqual(json.loads(st_path.read_text())["last_level"], 3)

            # 3. capture_error_screenshot does NOT launch Chrome when Chrome isn't running
            bot = self._make_bot(td_path)
            started = []
            bot.client.chrome.start = lambda: started.append(True)
            shot = bot.client.capture_error_screenshot("test")
            self.assertIsNone(shot)
            self.assertEqual(started, [])

    def test_world_channel_disconnect_reconnect_and_start_battle_409_resume(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.client._access_token = "tok-1"

            # 1. Simulate transport disconnect on attempt 1 -> reconnect & succeed on attempt 2
            attempts = {"n": 0, "closed": 0}

            class _FakeChannel:
                def __init__(self, tok):
                    self.access_token = tok
                    self.is_connected = True
                def connect(self):
                    self.is_connected = True
                def close(self):
                    attempts["closed"] += 1
                    self.is_connected = False
                def send_world_command(self, cmd):
                    attempts["n"] += 1
                    if attempts["n"] == 1:
                        raise RuntimeError("World connection closed: 1006")
                    return {"character": {"id": "c1", "movementRemainingMs": 0}}

            bot.client._get_world_channel = lambda cid: _FakeChannel(bot.client._access_token)
            snap = bot.client.world_command("c1", {"type": "world.move", "destination": {"x": 5, "y": 5}})
            self.assertEqual(snap["character"]["id"], "c1")
            self.assertEqual(attempts["n"], 2)
            self.assertEqual(attempts["closed"], 1)

            # 2. start_battle 409 resumes existing in-progress battle instead of crashing
            resumed = []
            bot.client.approach_and_interact = lambda *a, **kw: {"character": {"id": "c1"}}
            bot.client.start_battle = lambda cid, eid=None: (_ for _ in ()).throw(
                ApiHttpError(409, "POST", f"/v1/battles/{cid}/start", "ALREADY_IN_BATTLE")
            )
            bot.client.get_battle = lambda cid: {"phase": "ACTIVE", "round": 1, "activeUnitId": "player", "units": {}}
            bot._run_battle_to_completion = lambda cid, elem, attrs, initial_battle=None: (
                resumed.append(initial_battle["phase"]) or {"phase": "COMPLETED", "winner": "player"}
            )
            res = bot._engage_encounter_group(
                {"id": "c1", "currentMapId": "MW-01", "position": {"x": 5, "y": 5}},
                {"id": "enc-1", "position": {"x": 6, "y": 5}},
                "earth",
                {"earth": 10},
            )
            self.assertEqual(resumed, ["ACTIVE"])
            self.assertEqual(res["winner"], "player")

    def test_spell_upgrade_cost_rule_prevents_422_insufficient_spell_points(self) -> None:
        known = ["farstrider_fleet_arrow", "farstrider_briar_pin"]
        # Rank 1 -> 2 costs 1 SP
        self.assertEqual(
            self.engine.choose_spell_to_upgrade(known, {"farstrider_briar_pin": 1}, "earth", spell_points=1),
            "farstrider_briar_pin",
        )
        # Rank 2 -> 3 costs 2 SP: with only 1 SP, must return None (save points, do NOT send 422)
        self.assertIsNone(
            self.engine.choose_spell_to_upgrade(known, {"farstrider_briar_pin": 2}, "earth", spell_points=1)
        )
        # With 2 SP -> upgrades briar_pin to rank 3
        self.assertEqual(
            self.engine.choose_spell_to_upgrade(known, {"farstrider_briar_pin": 2}, "earth", spell_points=2),
            "farstrider_briar_pin",
        )
        # Once briar_pin is max rank 5 -> moves to next priority spell (fleet_arrow)
        self.assertEqual(
            self.engine.choose_spell_to_upgrade(known, {"farstrider_briar_pin": 5, "farstrider_fleet_arrow": 1}, "earth", spell_points=1),
            "farstrider_fleet_arrow",
        )

    def test_quest_kill_filters_allowed_maps_to_actual_monster_spawns(self) -> None:
        # roots_across_road lists ["MW-02", "MW-03"], but only MW-03 actually spawns rootsnare!
        char_mw02 = {
            "id": "c1", "level": 5, "currentMapId": "MW-02", "position": {"x": 10, "y": 10},
            "questProgress": [["roots_across_road", "active", [0]]],
            "adventureQuest": {"encounterGroups": []},
        }
        plan = self.engine.plan_next_action(char_mw02)
        self.assertEqual(plan.kind, "quest_kill")
        self.assertEqual(plan.monster_id, "rootsnare")
        self.assertEqual(plan.target_map_id, "MW-03")


class TestTooFarEncounterResilience(unittest.TestCase):
    """Offline tests for HTTP 422 TOO_FAR recovery, roaming drift, position & cooldown handling."""

    def _make_bot(self, td: Path) -> DawnGlassBot:
        secrets = td / "account.json"
        secrets.write_text(json.dumps({
            "email": "test@example.com",
            "password": "secret",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "k",
        }))
        os.chmod(secrets, 0o600)
        cfg = BotConfig(
            auth_mode="wallet",
            secrets_path=secrets,
            wallet_key_path=td / "wallet.json",
            session_path=td / "session.json",
            logs_dir=td / "logs",
            state_dir=td / "state",
            chrome_profile_dir=td / "chrome",
            schedule=ScheduleConfig(
                active_start_hour=0,
                active_end_hour=24,
                action_delay_min_s=0.0,
                action_delay_max_s=0.0,
                micro_pause_prob=0.0,
                random_side_action_prob=0.0,
                skip_tick_prob=0.0,
            ),
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        return bot

    def _base_mw03_char(self, groups: list[dict]) -> dict:
        return {
            "id": "c-mw03",
            "name": "HeroMain",
            "classId": "farstrider",
            "level": 5,
            "xp": 633,
            "hp": 143,
            "derivedStats": {"maxHp": 143},
            "energy": 1000,
            "gold": 181,
            "currentMapId": "MW-03",
            "position": {"x": 6, "y": 7},
            "movementRemainingMs": 0,
            "attributes": {"earth": 20, "fire": 0, "air": 0, "water": 0, "vitality": 0},
            "characterPoints": 0,
            "spellPoints": 0,
            "spellRanks": {"farstrider_briar_pin": 2},
            "knownSpellIds": ["farstrider_fleet_arrow", "farstrider_briar_pin"],
            "inventory": [],
            "questProgress": [["roots_across_road", "active", [1]]],
            "adventureQuest": {"encounterGroups": groups},
        }

    def _too_far_exc(self, char_id: str) -> ApiHttpError:
        body = '{"error":{"code":"TOO_FAR","message":"Move closer before starting this battle.","retryable":false}}'
        return ApiHttpError(422, "POST", f"/v1/battles/{char_id}/start", body, code="TOO_FAR")

    def test_too_far_recovers_after_roaming_drift_on_quest_kill_and_hunt(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            roam_positions = [
                {"x": 15, "y": 12},  # initial snapshot
                {"x": 16, "y": 12},  # after 1st TOO_FAR refresh
                {"x": 17, "y": 12},  # after 2nd TOO_FAR refresh
            ]
            state = {
                "roam_idx": 0,
                "start_calls": 0,
                "moves": [],
                "char": self._base_mw03_char([
                    {
                        "id": "roaming-rootsnare-mw-03-1",
                        "mapId": "MW-03",
                        "encounterType": "rootsnare",
                        "enemyEncounterTypes": ["rootsnare"],
                        "position": dict(roam_positions[0]),
                        "size": 1,
                        "respawnAt": 0,
                    }
                ]),
            }

            def _world_snap():
                pos = roam_positions[min(state["roam_idx"], len(roam_positions) - 1)]
                state["char"]["adventureQuest"]["encounterGroups"][0]["position"] = dict(pos)
                return {"character": json.loads(json.dumps(state["char"])), "openBattles": [], "adventureEntities": []}

            bot.client.login = lambda prefer_browser=True: None
            bot.client.list_characters = lambda: [json.loads(json.dumps(state["char"]))]
            bot.client.get_character = lambda cid: json.loads(json.dumps(state["char"]))
            bot.client.get_world = lambda cid: _world_snap()
            bot.client.get_battle = lambda cid: (_ for _ in ()).throw(ApiHttpError(404, "GET", f"/v1/battles/{cid}", "none"))

            def mock_world_move(cid, x, y):
                state["moves"].append((x, y))
                state["char"]["position"] = {"x": x, "y": y}
                return _world_snap()

            def mock_world_interact(cid, eid):
                return _world_snap()

            def mock_start_battle(cid, enc_id=None):
                state["start_calls"] += 1
                if state["start_calls"] <= 2:
                    state["roam_idx"] = state["start_calls"]
                    raise self._too_far_exc(cid)
                return {"phase": "COMPLETED", "winner": "player"}

            bot.client.world_move = mock_world_move
            bot.client.world_interact = mock_world_interact
            bot.client.start_battle = mock_start_battle

            sleeps: list[float] = []
            with mock.patch("bot.bot.time.sleep", side_effect=lambda s: sleeps.append(s)):
                out = bot.run_single_cycle(allow_idle_skip=False)

            self.assertEqual(out["status"], "ok")
            self.assertEqual(out["plan_kind"], "quest_kill")
            self.assertTrue(out["outcome"]["battle_fought"])
            self.assertEqual(out["outcome"]["battle_winner"], "player")
            self.assertEqual(state["start_calls"], 3)
            self.assertEqual(state["moves"], [(15, 12), (16, 12), (17, 12)])
            self.assertEqual(bot.state.data["consecutive_errors"], 0)
            # Bounded backoff recorded for 2 retries (0.35s, 0.70s)
            self.assertEqual([round(s, 2) for s in sleeps], [0.35, 0.7])

            # Verify log levels: 2 INFOs for recovered TOO_FAR retries, 0 WARNs/ERRORs
            recs = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines()]
            info_retries = [r for r in recs if r.get("event") == "start_battle_too_far_retry"]
            err_recs = [r for r in recs if r.get("level") == "ERROR"]
            self.assertEqual(len(info_retries), 2)
            self.assertTrue(all(r.get("level") == "INFO" for r in info_retries))
            self.assertEqual(len(err_recs), 0)

            # Verify identical recovery path works for `hunt` branch (quest already complete)
            state["char"]["questProgress"] = [["roots_across_road", "complete", [2]]]
            state["roam_idx"] = 0
            state["start_calls"] = 0
            state["moves"].clear()
            hunt_plan = ActionPlan(kind="hunt", target_map_id="MW-03", monster_id="rootsnare", reason="test hunt")
            with mock.patch("bot.bot.time.sleep", side_effect=lambda s: None):
                hunt_out = bot._execute_action_plan(
                    bot._hydrate_char(state["char"]),
                    hunt_plan,
                    "earth",
                    {"earth": 20},
                    world=_world_snap(),
                )
            self.assertEqual(hunt_out["action"], "hunt")
            self.assertTrue(hunt_out["battle_fought"])
            self.assertEqual(state["start_calls"], 3)

    def test_too_far_exhausted_skips_cleanly_records_error_and_avoids_repeat_stuck(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            state = {
                "start_calls": [],
                "char": self._base_mw03_char([
                    {
                        "id": "roaming-rootsnare-mw-03-1",
                        "mapId": "MW-03",
                        "encounterType": "rootsnare",
                        "enemyEncounterTypes": ["rootsnare"],
                        "position": {"x": 17, "y": 13},
                        "size": 1,
                        "respawnAt": 0,
                    },
                    {
                        "id": "rare-mossling-mw-03",
                        "mapId": "MW-03",
                        "encounterType": "mossling",
                        "enemyEncounterTypes": ["mossling"],
                        "position": {"x": 9, "y": 2},
                        "size": 1,
                        "respawnAt": 0,
                    },
                ]),
            }

            def _world_snap():
                return {"character": json.loads(json.dumps(state["char"])), "openBattles": [], "adventureEntities": []}

            bot.client.login = lambda prefer_browser=True: None
            bot.client.list_characters = lambda: [json.loads(json.dumps(state["char"]))]
            bot.client.get_character = lambda cid: json.loads(json.dumps(state["char"]))
            bot.client.get_world = lambda cid: _world_snap()
            bot.client.get_battle = lambda cid: (_ for _ in ()).throw(ApiHttpError(404, "GET", f"/v1/battles/{cid}", "none"))

            def mock_world_move(cid, x, y):
                state["char"]["position"] = {"x": x, "y": y}
                return _world_snap()

            bot.client.world_move = mock_world_move
            bot.client.world_interact = lambda cid, eid: _world_snap()

            def mock_start_battle(cid, enc_id=None):
                state["start_calls"].append(enc_id)
                if enc_id == "roaming-rootsnare-mw-03-1":
                    raise self._too_far_exc(cid)
                return {"phase": "COMPLETED", "winner": "player"}

            bot.client.start_battle = mock_start_battle

            sleeps: list[float] = []
            with mock.patch("bot.bot.time.sleep", side_effect=lambda s: sleeps.append(s)):
                out1 = bot.run_single_cycle(allow_idle_skip=False)

            # Cycle 1 must NOT crash; strictly bounded to 1 initial + 3 retries = 4 attempts
            self.assertEqual(out1["status"], "ok")
            self.assertEqual(out1["outcome"]["status"], "too_far_skipped")
            self.assertFalse(out1["outcome"]["battle_fought"])
            self.assertEqual(state["start_calls"].count("roaming-rootsnare-mw-03-1"), 4)
            self.assertEqual([round(s, 2) for s in sleeps], [0.35, 0.7, 1.05])
            self.assertEqual(bot.state.data["consecutive_errors"], 1)
            self.assertIn("TOO_FAR", str(bot.state.data["last_error"]))

            recs = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines()]
            retries = [r for r in recs if r.get("event") == "start_battle_too_far_retry"]
            errs = [r for r in recs if r.get("event") == "start_battle_too_far_exhausted"]
            self.assertEqual(len(retries), 3)
            self.assertTrue(all(r.get("level") == "INFO" for r in retries))
            self.assertEqual(len(errs), 1)
            self.assertEqual(errs[0]["level"], "ERROR")

            # Cycle 2 skips the recently failed encounter (anti-stuck) and fights rare-mossling-mw-03 cleanly
            with mock.patch("bot.bot.time.sleep", side_effect=lambda s: None):
                out2 = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(out2["status"], "ok")
            self.assertEqual(out2["outcome"]["encounter_id"], "rare-mossling-mw-03")
            self.assertTrue(out2["outcome"]["battle_fought"])
            self.assertEqual(bot.state.data["consecutive_errors"], 0)

    def test_pre_start_roaming_drift_resource_avoidance_and_movement_cooldown(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char_id = "c-mw03"
            # 1. Verify movementRemainingMs & movementReadyAt cooldowns are awaited before interact & start_battle
            timeline: list[str] = []
            now_ms = int(time.time() * 1000)

            class _FakeChannel:
                def __init__(self):
                    self.access_token = "tok"
                    self.is_connected = True
                    self.latest_encounters: dict[str, list[dict]] = {}
                    self.move_count = 0

                def close(self):
                    self.is_connected = False

                def send_world_command(self, cmd):
                    ctype = cmd["type"]
                    if ctype == "world.move":
                        self.move_count += 1
                        dest = cmd["destination"]
                        timeline.append(f"move:{dest['x']},{dest['y']}")
                        # On 1st move, simulate roaming encounter drifting 2 tiles away during walk
                        if self.move_count == 1:
                            self.latest_encounters["MW-03"] = [{
                                "id": "roaming-rootsnare-mw-03-1",
                                "mapId": "MW-03",
                                "position": {"x": 12, "y": 10},
                                "respawnAt": 0,
                            }]
                        return {
                            "character": {
                                "id": char_id,
                                "position": dict(dest),
                                "movementRemainingMs": 400,
                            }
                        }
                    timeline.append(f"interact:{cmd['entityId']}")
                    return {
                        "character": {
                            "id": char_id,
                            "position": {"x": 12, "y": 10} if self.move_count >= 2 else {"x": 10, "y": 10},
                            "movementRemainingMs": 0,
                        }
                    }

            fake_ch = _FakeChannel()
            bot.client._access_token = "tok"
            bot.client._world_channels[char_id] = fake_ch
            bot.client._get_world_channel = lambda cid: fake_ch

            def mock_start(cid, eid=None):
                timeline.append(f"start:{eid}")
                return {"phase": "COMPLETED", "winner": "player"}

            bot.client.start_battle = mock_start

            char = self._base_mw03_char([
                {
                    "id": "roaming-rootsnare-mw-03-1",
                    "mapId": "MW-03",
                    "encounterType": "rootsnare",
                    "enemyEncounterTypes": ["rootsnare"],
                    "position": {"x": 10, "y": 10},
                    "size": 1,
                    "respawnAt": 0,
                }
            ])
            # Pre-existing movement cooldown on char snapshot must also be waited
            char["movementReadyAt"] = now_ms + 300

            waited: list[float] = []
            with mock.patch("bot.client.time.sleep", side_effect=lambda s: (waited.append(s), timeline.append("sleep_cd"))):
                res = bot._engage_encounter_group(
                    char,
                    char["adventureQuest"]["encounterGroups"][0],
                    "earth",
                    {"earth": 20},
                )

            self.assertEqual(res["winner"], "player")
            # Must wait pre-existing cooldown BEFORE first move, move to (10,10), wait cooldown,
            # detect drift to (12,10), move to (12,10), wait cooldown, interact, THEN start_battle!
            self.assertEqual(timeline[0], "sleep_cd")
            self.assertIn("move:10,10", timeline)
            self.assertIn("move:12,10", timeline)
            self.assertEqual(timeline[-1], "start:roaming-rootsnare-mw-03-1")
            self.assertTrue(all(w > 0.25 for w in waited))

            # 2. Verify resource-blocked encounter tile uses orthogonal adjacent free tile (mirrors frontend `Gn()`)
            moves_blocked: list[tuple[int, int]] = []
            bot.client.world_move = lambda cid, x, y: (
                moves_blocked.append((x, y)) or {"character": {"id": cid, "position": {"x": x, "y": y}, "movementRemainingMs": 0}}
            )
            bot.client.world_interact = lambda cid, eid: {
                "character": {
                    "id": cid,
                    "position": {"x": (moves_blocked[-1][0] if moves_blocked else 9), "y": (moves_blocked[-1][1] if moves_blocked else 4)},
                }
            }
            bot.client.approach_and_interact(
                char_id,
                "enc-on-tree",
                {"x": 10, "y": 4},
                adjacent=False,
                current_pos={"x": 9, "y": 4},
                blocked_positions={(10, 4)},
                interact_delay_multiplier=0.0,
            )
            # Already at free adjacent tile (9, 4) when (10, 4) is resource-blocked -> no needless move onto tree
            self.assertEqual(moves_blocked, [])

            bot.client.approach_and_interact(
                char_id,
                "enc-on-tree",
                {"x": 10, "y": 4},
                adjacent=False,
                current_pos={"x": 6, "y": 4},
                blocked_positions={(10, 4)},
                interact_delay_multiplier=0.0,
            )
            self.assertEqual(moves_blocked, [(9, 4)])

            # 3. Verify snapshot position verification retries next candidate when server places char too far
            moves_verify: list[tuple[int, int]] = []

            def partial_move(cid, x, y):
                moves_verify.append((x, y))
                if (x, y) == (14, 14):
                    # Server clamped position far away from (14, 14) -> must try next candidate
                    return {"character": {"id": cid, "position": {"x": 10, "y": 14}, "movementRemainingMs": 0}}
                return {"character": {"id": cid, "position": {"x": x, "y": y}, "movementRemainingMs": 0}}

            bot.client.world_move = partial_move
            bot.client.world_interact = lambda cid, eid: {"character": {"id": cid, "position": {"x": 13, "y": 14}}}
            bot.client.approach_and_interact(
                char_id,
                "enc-verify",
                {"x": 14, "y": 14},
                adjacent=False,
                current_pos={"x": 10, "y": 14},
                interact_delay_multiplier=0.0,
            )
            self.assertEqual(moves_verify, [(14, 14), (13, 14)])

    def test_too_far_encounter_despawned_during_retry_skips_without_error(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char_id = "c-mw03"
            future_ms = int(time.time() * 1000) + 60_000
            char = self._base_mw03_char([
                {
                    "id": "roaming-rootsnare-mw-03-1",
                    "mapId": "MW-03",
                    "encounterType": "rootsnare",
                    "enemyEncounterTypes": ["rootsnare"],
                    "position": {"x": 15, "y": 12},
                    "size": 1,
                    "respawnAt": 0,
                }
            ])

            bot.client.approach_and_interact = lambda *a, **kw: {"character": {"id": char_id, "position": {"x": 15, "y": 12}}}
            bot.client.start_battle = lambda cid, eid=None: (_ for _ in ()).throw(self._too_far_exc(cid))
            bot.client.get_world = lambda cid: {
                "character": {
                    **char,
                    "adventureQuest": {
                        "encounterGroups": [{
                            "id": "roaming-rootsnare-mw-03-1",
                            "mapId": "MW-03",
                            "position": {"x": 15, "y": 12},
                            "respawnAt": future_ms,
                        }]
                    },
                },
                "adventureEntities": [],
            }

            with mock.patch("bot.bot.time.sleep", side_effect=lambda s: None):
                res = bot._engage_encounter_group(
                    char,
                    char["adventureQuest"]["encounterGroups"][0],
                    "earth",
                    {"earth": 20},
                )
            self.assertEqual(res["status"], "encounter_unavailable")
            self.assertEqual(res["too_far_attempts"], 1)
            self.assertEqual(bot.state.data["consecutive_errors"], 0)


class TestPhase1ATownHubAndSmithy(unittest.TestCase):
    """Phase 1A: Town Hub batcher — Smithy dismantle only in place, batch, cap and fallback."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def _make_bot(self, td_path: Path) -> DawnGlassBot:
        td_path.mkdir(parents=True, exist_ok=True)
        sec = td_path / "account.json"
        sec.write_text(json.dumps({
            "email": "phase1a@example.com",
            "password": "AuditPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = BotConfig(
            secrets_path=sec,
            session_path=td_path / "session.json",
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=ScheduleConfig(
                active_start_hour=0,
                active_end_hour=24,
                action_delay_min_s=0.0,
                action_delay_max_s=0.0,
                micro_pause_prob=0.0,
                random_side_action_prob=0.0,
                skip_tick_prob=0.0,
            ),
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        return bot

    def _equipped_ring(self) -> dict:
        return {
            "id": "eq-ring", "definitionId": "mossbound_ring", "slot": "ring",
            "rarity": "common", "bonuses": {"earth": 50}, "cardSlots": 0,
            "insertedCards": [], "equipped": True, "level": 1,
        }

    def _junk(self, iid: str, rarity: str = "common", def_id: str = "mossbound_ring") -> dict:
        return {
            "id": iid, "definitionId": def_id, "slot": "ring", "rarity": rarity,
            "bonuses": {"water": 1}, "cardSlots": 0, "insertedCards": [],
            "equipped": False, "level": 1,
        }

    def _char(self, *, map_id: str = "MW-03", pos: dict | None = None,
              inv: list | None = None, gold: int = 100, hp: int = 143,
              max_hp: int = 143) -> dict:
        return {
            "id": "char-1", "name": "TestRunner", "level": 5, "xp": 0, "gold": gold,
            "hp": hp, "maxHp": max_hp, "energy": 1000, "currentMapId": map_id,
            "position": pos or {"x": 5, "y": 5}, "inventory": inv if inv is not None else [self._equipped_ring()],
            "bagUpgrades": 0, "derivedStats": {"maxHp": max_hp}, "attributes": {"earth": 10},
            "questProgress": [],
        }

    def _wire_bot(self, bot: DawnGlassBot, initial_char: dict):
        """Stub client movement/get_character/forge/bank with a mutable location map."""
        bot.config.economy.enable_market_selling = False  # Phase 1A tests isolate TownHub/Smithy
        loc = {"map": initial_char["currentMapId"], "pos": dict(initial_char["position"])}
        calls = {"travel": [], "move": [], "forge": [], "bank": []}

        def get_character(char_id):
            c = dict(initial_char)
            c["currentMapId"] = loc["map"]
            c["position"] = dict(loc["pos"])
            return c

        def travel_to_map(char_id, cur, target, catalog, current_pos=None, on_hop=None, **kw):
            calls["travel"].append((cur, target))
            loc["map"] = target
            # destinations for DG-FORGE/LW-H0 are close enough for tests
            loc["pos"] = {"x": 18, "y": 18} if target == "DG-FORGE" else {"x": 7, "y": 0}
            return {"character": {"currentMapId": target, "position": dict(loc["pos"])}}

        def move_to_position(char_id, pos, **kw):
            calls["move"].append((loc["map"], int(pos["x"]), int(pos["y"])))
            loc["pos"] = {"x": int(pos["x"]), "y": int(pos["y"])}
            return {"character": {"currentMapId": loc["map"], "position": dict(loc["pos"])}}

        def forge_dismantle(char_id, item_ids):
            calls["forge"].append(list(item_ids) if isinstance(item_ids, (list, tuple)) else [item_ids])
            return {"dust": 6}

        def bank_gold(char_id, direction, amount):
            calls["bank"].append((direction, amount))
            return {"bankGold": amount}

        bot.client.get_character = get_character
        bot.client.travel_to_map = travel_to_map
        bot.client.move_to_position = move_to_position
        bot.client.forge_dismantle = forge_dismantle
        bot.client.bank_gold = bank_gold
        return loc, calls

    def test_toolless_outside_smithy_and_catalog_helpers(self) -> None:
        # Catalog helpers resolve the exact workshop/service anchors from the bundle data.
        ws = self.catalog.find_workshop("forgecrafter", prefer_outdoor=True)
        self.assertIsNotNone(ws)
        self.assertEqual(ws[0], "LW-H0")
        self.assertEqual(ws[1]["approach"], {"x": 17, "y": 17})
        indoor = self.catalog.find_workshop("forgecrafter", prefer_outdoor=False)
        self.assertEqual(indoor[0], "DG-FORGE")
        self.assertEqual(indoor[1]["approach"], {"x": 5, "y": 7})
        bank = self.catalog.find_service("dawnglass-bank")
        self.assertEqual(bank[1]["approach"], {"x": 6, "y": 18})
        self.assertEqual(self.catalog.find_exit_to("DG-FORGE", from_map="LW-H0")[1]["position"], {"x": 18, "y": 18})

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            inv = [self._equipped_ring(), self._junk("junk-1")]
            char = self._char(map_id="MW-03", inv=inv)
            loc, calls = self._wire_bot(bot, char)
            # 1 junk < batch threshold and bag not full -> no town trip, no dismantle
            self.assertIsNone(bot._maybe_town_hub(char, "earth"))
            bot._optimize_inventory_and_gold(char, "earth")
            self.assertEqual(calls["travel"], [])
            self.assertEqual(calls["forge"], [])
            self.assertEqual(bot.state.data.get("consecutive_errors", 0), 0)

    def test_proactive_smithy_trip_at_batch_threshold_or_bag_full(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            inv = [self._equipped_ring(), self._junk("j1"), self._junk("j2"), self._junk("j3")]
            char = self._char(map_id="MW-03", inv=inv)
            loc, calls = self._wire_bot(bot, char)
            res = bot._maybe_town_hub(char, "earth")
            self.assertIsNotNone(res)
            self.assertEqual(res["status"], "ok")
            self.assertIn("dismantle", res["tended"])
            self.assertEqual(loc["map"], "LW-H0")
            self.assertEqual(calls["travel"][0], ("MW-03", "LW-H0"))
            self.assertEqual(len(calls["forge"]), 1)
            self.assertEqual(sorted(calls["forge"][0]), ["j1", "j2", "j3"])
            self.assertEqual(bot.state.data.get("smithy_mode"), "outdoor")
            self.assertEqual(int(bot.state.data.get("items_dismantled", 0)), 3)
            self.assertEqual(int(bot.state.data.get("total_dust_dismantled", 0)), 6)

            # Bag full (16/20 used) with only 1 junk -> still trips home
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            inv = [self._equipped_ring(), self._junk("j1")] + [
                {"id": f"mat-{i}", "definitionId": "moss_fibre", "quantity": 1, "equipped": False}
                for i in range(15)
            ]
            char = self._char(map_id="MW-03", inv=inv)
            loc, calls = self._wire_bot(bot, char)
            res = bot._maybe_town_hub(char, "earth")
            self.assertIsNotNone(res)
            self.assertIn("dismantle", res["tended"])
            self.assertEqual(calls["forge"][0], ["j1"])

    def test_opportunistic_dismantle_when_already_in_hamlet(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            inv = [self._equipped_ring(), self._junk("j1")]
            char = self._char(map_id="LW-H0", pos={"x": 10, "y": 10}, inv=inv)
            loc, calls = self._wire_bot(bot, char)
            res = bot._maybe_town_hub(char, "earth")
            self.assertIsNotNone(res)
            self.assertIn("dismantle", res["tended"])
            self.assertEqual(calls["travel"], [])  # already in LW-H0
            self.assertEqual(calls["forge"], [["j1"]])

    def test_smithy_workshop_required_fallback_to_dg_forge_and_cooldown(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            inv = [self._equipped_ring(), self._junk("j1"), self._junk("j2"), self._junk("j3")]
            char = self._char(map_id="MW-03", inv=inv)
            loc, calls = self._wire_bot(bot, char)
            attempts = {"n": 0}

            def forge_fallback(char_id, ids):
                attempts["n"] += 1
                calls["forge"].append(list(ids))
                if attempts["n"] == 1:
                    raise ApiHttpError(
                        422, "POST", f"/v1/characters/{char_id}/forge",
                        '{"error":{"code":"WORKSHOP_REQUIRED","message":"Visit the Forgecrafter Smithy"}}',
                        code="WORKSHOP_REQUIRED",
                    )
                return {"dust": 6}

            bot.client.forge_dismantle = forge_fallback
            res = bot._maybe_town_hub(char, "earth")
            self.assertIn("dismantle", res["tended"])
            self.assertEqual(attempts["n"], 2)
            self.assertEqual(loc["map"], "DG-FORGE")
            self.assertEqual(bot.state.data.get("smithy_mode"), "indoor")
            self.assertIn(("LW-H0", "DG-FORGE"), calls["travel"])

        # Both candidates reject WORKSHOP_REQUIRED -> ERROR + cooldown set, no loop
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            inv = [self._equipped_ring(), self._junk("j1"), self._junk("j2"), self._junk("j3")]
            char = self._char(map_id="MW-03", inv=inv)
            loc, calls = self._wire_bot(bot, char)

            def forge_fail(char_id, ids):
                calls["forge"].append(list(ids))
                raise ApiHttpError(
                    422, "POST", f"/v1/characters/{char_id}/forge",
                    '{"error":{"code":"WORKSHOP_REQUIRED"}}', code="WORKSHOP_REQUIRED",
                )

            bot.client.forge_dismantle = forge_fail
            before = int(time.time())
            res = bot._maybe_town_hub(char, "earth")
            self.assertIsNotNone(res)
            self.assertGreater(int(bot.state.data.get("smithy_cooldown_until", 0)), before)
            self.assertEqual(len(calls["forge"]), 2)
            # Next call within cooldown does not attempt
            before_n = len(calls["forge"])
            bot._maybe_town_hub(char, "earth")
            self.assertEqual(len(calls["forge"]), before_n)

    def test_dismantle_batch_respects_999_dust_cap_and_protections(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            protected_rare = {
                "id": "rare-2slot", "definitionId": "glasswing_charm", "slot": "amulet",
                "rarity": "rare", "cardSlots": 2, "insertedCards": [], "equipped": False,
                "bonuses": {"water": 1}, "level": 5,
            }
            pet = {
                "id": "pet-hound", "definitionId": "hearth_hound", "slot": "pet",
                "rarity": "common", "cardSlots": 0, "insertedCards": [], "equipped": False,
                "bonuses": {"water": 1}, "level": 1,
            }
            carded = {
                "id": "junk-carded", "definitionId": "mossbound_ring", "slot": "ring",
                "rarity": "common", "cardSlots": 1, "insertedCards": [{"cardId": "c1"}],
                "equipped": False, "bonuses": {"water": 1}, "level": 1,
            }
            inv = [
                self._equipped_ring(),
                {"id": "dust-stack", "definitionId": "memory_dust", "quantity": 995, "equipped": False},
                self._junk("junk-2dust", rarity="common"),      # yields 2 -> 997 ok
                self._junk("junk-5dust", rarity="uncommon"),    # yields 5 -> 1002 > 999 -> hold
                protected_rare, pet, carded,
            ]
            char = self._char(map_id="LW-H0", pos={"x": 10, "y": 10}, inv=inv)
            loc, calls = self._wire_bot(bot, char)
            res = bot._maybe_town_hub(char, "earth")
            self.assertIn("dismantle", res["tended"])
            self.assertEqual(len(calls["forge"]), 1)
            self.assertEqual(calls["forge"][0], ["junk-2dust"])

    def test_indoor_smithy_fallback_exits_dg_forge_before_bank_and_warns_on_bank_error(self) -> None:
        """Audit fix: after DG-FORGE dismantle, bank deposit must travel back to LW-H0 (6,18) and warn cleanly on failure."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            inv = [self._equipped_ring(), self._junk("j1"), self._junk("j2"), self._junk("j3")]
            char = self._char(map_id="MW-03", inv=inv, gold=250)
            loc, calls = self._wire_bot(bot, char)
            attempts = {"n": 0}

            def forge_fallback(char_id, ids):
                attempts["n"] += 1
                calls["forge"].append(list(ids))
                if attempts["n"] == 1:
                    raise ApiHttpError(
                        422, "POST", f"/v1/characters/{char_id}/forge",
                        '{"error":{"code":"WORKSHOP_REQUIRED"}}',
                        code="WORKSHOP_REQUIRED",
                    )
                return {"dust": 6}

            bot.client.forge_dismantle = forge_fallback
            res = bot._maybe_town_hub(char, "earth")
            self.assertEqual(res["status"], "ok")
            self.assertEqual(res["tended"], ["dismantle", "bank"])
            # Must travel MW-03 -> LW-H0 -> DG-FORGE -> LW-H0 before bank move (6, 18)
            self.assertEqual(calls["travel"], [("MW-03", "LW-H0"), ("LW-H0", "DG-FORGE"), ("DG-FORGE", "LW-H0")])
            self.assertEqual(calls["move"][-1], ("LW-H0", 6, 18))
            self.assertEqual(calls["bank"], [("deposit", 190)])
            self.assertEqual(loc["map"], "LW-H0")

            # Bank failure logs WARN without crashing
            bot2 = self._make_bot(Path(td) / "b2")
            char2 = self._char(map_id="LW-H0", inv=[self._equipped_ring()], gold=260)
            _, calls2 = self._wire_bot(bot2, char2)
            bot2.client.bank_gold = lambda cid, d, a: (_ for _ in ()).throw(ApiHttpError(422, "POST", "/v1/bank", "INSUFFICIENT_GOLD"))
            res2 = bot2._maybe_town_hub(char2, "earth")
            self.assertEqual(res2["status"], "ok")
            self.assertEqual(res2["tended"], [])
            recs = [json.loads(l) for l in (bot2.config.logs_dir / "bot_events.jsonl").read_text().splitlines()]
            self.assertTrue(any(r.get("event") == "bank_gold_deposit_skipped" and r.get("level") == "WARN" for r in recs))

    def test_travel_failure_and_non_workshop_422_set_cooldown_without_loop(self) -> None:
        """Audit fix: travel errors handle cleanly; non-WORKSHOP_REQUIRED 422 sets cooldown to prevent infinite loop."""
        with tempfile.TemporaryDirectory() as td:
            # 1. Travel failure in _town_hub_routine returns failed_travel without crashing
            bot = self._make_bot(Path(td) / "t1")
            inv = [self._equipped_ring(), self._junk("j1"), self._junk("j2"), self._junk("j3")]
            char = self._char(map_id="MW-03", inv=inv)
            self._wire_bot(bot, char)
            bot.client.travel_to_map = lambda *a, **k: (_ for _ in ()).throw(RuntimeError("No map path found"))
            res = bot._maybe_town_hub(char, "earth")
            self.assertEqual(res["status"], "failed_travel")
            self.assertGreater(int(bot.state.data.get("last_town_trip_at") or 0), 0)
            # Immediate retry blocked by town_hub_min_interval_s
            self.assertIsNone(bot._maybe_town_hub(char, "earth"))

            # 2. Non-WORKSHOP_REQUIRED 422 (e.g. DUST_CAP) sets smithy_cooldown_until -> no retry loop
            bot2 = self._make_bot(Path(td) / "t2")
            char2 = self._char(map_id="LW-H0", inv=[self._equipped_ring(), self._junk("j1")])
            _, calls2 = self._wire_bot(bot2, char2)

            def forge_other_422(char_id, ids):
                calls2["forge"].append(list(ids))
                raise ApiHttpError(422, "POST", f"/v1/characters/{char_id}/forge", '{"error":{"code":"DUST_CAP"}}', code="DUST_CAP")

            bot2.client.forge_dismantle = forge_other_422
            before = int(time.time())
            bot2._maybe_town_hub(char2, "earth")
            self.assertEqual(len(calls2["forge"]), 1)
            self.assertGreater(int(bot2.state.data.get("smithy_cooldown_until") or 0), before)
            # Next call in LW-H0 respects cooldown -> 0 additional forge calls
            self.assertIsNone(bot2._maybe_town_hub(char2, "earth"))
            self.assertEqual(len(calls2["forge"]), 1)

    def test_audit_edge_cases_bag_dust_ids_smithy_indoor_and_state_migration(self) -> None:
        """Audit fix: bag/dust/id/slot edge cases, DG-* non-smithy maps, move_to_position guards, state migration."""
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            # Legacy bot_state.json without Phase 1A fields loads cleanly with defaults
            (td_path / "state").mkdir(parents=True, exist_ok=True)
            (td_path / "state" / "bot_state.json").write_text(json.dumps({
                "active_character_id": "char-1",
                "items_dismantled": None,
                "consecutive_errors": 0,
            }), encoding="utf-8")
            bot = self._make_bot(td_path)
            self.assertEqual(bot.state.data["smithy_mode"], "outdoor")
            self.assertEqual(bot.state.data["last_town_trip_at"], 0)
            self.assertEqual(bot.state.data["smithy_cooldown_until"], 0)

            # _bag_used_and_cap edge cases: missing quantity=1, quantity=0 -> 0, bagUpgrades int/list/None/bool/>4
            c_bag = self._char(inv=[
                self._equipped_ring(),
                {"id": "no-qty", "definitionId": "mossbound_ring", "equipped": False},
                {"id": "zero-qty", "definitionId": "moss_fibre", "quantity": 0, "equipped": False},
                {"id": "none-qty", "definitionId": "moss_fibre", "quantity": None, "equipped": False},
                {"id": "pos-qty", "definitionId": "moss_fibre", "quantity": 3, "equipped": False},
            ])
            self.assertEqual(bot._bag_used_and_cap({**c_bag, "bagUpgrades": None}), (3, 20))
            self.assertEqual(bot._bag_used_and_cap({**c_bag, "bagUpgrades": 2}), (3, 40))
            self.assertEqual(bot._bag_used_and_cap({**c_bag, "bagUpgrades": [1, 2, 3]}), (3, 50))
            self.assertEqual(bot._bag_used_and_cap({**c_bag, "bagUpgrades": True}), (3, 20))
            self.assertEqual(bot._bag_used_and_cap({**c_bag, "bagUpgrades": 99}), (3, 60))

            # _inv_dust handles duplicate dust stacks + None quantity
            c_dust = self._char(inv=[
                {"id": "d1", "definitionId": "memory_dust", "quantity": 10},
                {"id": "d2", "itemId": "memory_dust", "quantity": 5},
                {"id": "d3", "definitionId": "memory_dust", "quantity": None},
            ])
            self.assertEqual(bot._inv_dust(c_dust), 15)

            # _pending_dismantle rejects items missing real instance `id`, deduplicates, and does not mutate state
            c_ids = self._char(inv=[
                self._equipped_ring(),
                {"definitionId": "mossbound_ring", "slot": "ring", "rarity": "common", "bonuses": {"water": 1}, "equipped": False},
                {"id": None, "definitionId": "mossbound_ring", "slot": "ring", "rarity": "common", "bonuses": {"water": 1}, "equipped": False},
                self._junk("dup-1"),
                self._junk("dup-1"),
            ])
            state_before = dict(bot.state.data)
            cands = bot._pending_dismantle(c_ids, "earth")
            self.assertEqual([d.item_id for d, _ in cands], ["dup-1"])
            self.assertEqual(bot.state.data, state_before)

            # Empty batch returns early without moving or calling forge
            _, calls = self._wire_bot(bot, self._char(map_id="MW-03"))
            self.assertEqual(bot._dismantle_batch_at_smithy(self._char(), [])["reason"], "no_candidates")
            self.assertEqual(calls["travel"], [])
            self.assertEqual(calls["forge"], [])

            # _is_at_smithy returns False for non-forge DG-* interiors & respects smithy_mode == "indoor"
            for other_dg in ("DG-INN", "DG-MILL", "DG-SMELTERY", "DG-HUT"):
                self.assertFalse(bot._is_at_smithy(self._char(map_id=other_dg, pos={"x": 5, "y": 7})))
            self.assertTrue(bot._is_at_smithy(self._char(map_id="DG-FORGE", pos={"x": 5, "y": 9})))
            self.assertTrue(bot._is_at_smithy(self._char(map_id="LW-H0", pos={"x": 17, "y": 17})))
            bot.state.update(smithy_mode="indoor")
            self.assertFalse(bot._is_at_smithy(self._char(map_id="LW-H0", pos={"x": 17, "y": 17})))
            self.assertTrue(bot._is_at_smithy(self._char(map_id="DG-FORGE", pos={"x": 5, "y": 7})))

            # bag_full with 0 junk + need_bank MUST NOT bypass town_hub_min_interval_s
            bot.state.update(smithy_mode="outdoor", last_town_trip_at=int(time.time()) - 30)
            full_mats = [self._equipped_ring()] + [
                {"id": f"m-{i}", "definitionId": "moss_fibre", "quantity": 1, "equipped": False}
                for i in range(17)
            ]
            c_full_no_junk = self._char(map_id="MW-03", inv=full_mats, gold=300)
            self.assertIsNone(bot._maybe_town_hub(c_full_no_junk, "earth"))

            # move_to_position respects blocked_positions and raises if server clamps all attempts far away
            bot_m = self._make_bot(td_path / "move_check")
            moves = []
            bot_m.client.world_move = lambda cid, x, y: (
                moves.append((x, y)) or {"character": {"position": {"x": 0, "y": 0}}}
            )
            with self.assertRaises(RuntimeError):
                bot_m.client.move_to_position("char-1", {"x": 10, "y": 10}, current_pos={"x": 5, "y": 5})
            self.assertGreaterEqual(len(moves), 4)

            moves.clear()
            bot_m.client.world_move = lambda cid, x, y: (
                moves.append((x, y)) or {"character": {"position": {"x": x, "y": y}}}
            )
            bot_m.client.move_to_position(
                "char-1", {"x": 10, "y": 10}, current_pos={"x": 8, "y": 10},
                blocked_positions={(10, 10)},
            )
            self.assertEqual(moves, [(9, 10)])

    def test_run_single_cycle_refreshes_state_after_town_hub_and_optimize_refreshes_after_equip(self) -> None:
        """Audit fix: run_single_cycle refreshes cur_map/hp/attrs after _maybe_town_hub; optimize refreshes after equip."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            state = {
                "char": {
                    "id": "char-1", "name": "TestRunner", "classId": "farstrider",
                    "level": 5, "xp": 100, "gold": 100, "hp": 140, "maxHp": 143,
                    "derivedStats": {"maxHp": 143}, "energy": 1000,
                    "currentMapId": "MW-03", "position": {"x": 5, "y": 5},
                    "attributes": {"earth": 20, "fire": 0, "air": 0, "water": 0, "vitality": 0},
                    "characterPoints": 0, "spellPoints": 0, "spellRanks": {},
                    "knownSpellIds": ["farstrider_briar_pin"],
                    "inventory": [
                        self._equipped_ring(),
                        self._junk("j1"), self._junk("j2"), self._junk("j3"),
                    ],
                    "bagUpgrades": 0, "questProgress": [],
                    "adventureQuest": {"encounterGroups": []},
                },
                "equip_calls": [],
                "forge_calls": [],
            }
            bot.client.login = lambda prefer_browser=True: None
            bot.client.list_characters = lambda: [json.loads(json.dumps(state["char"]))]
            bot.client.get_character = lambda cid: json.loads(json.dumps(state["char"]))
            # Omit `character` from get_world so we prove run_single_cycle refreshed cur_map from town_hub!
            bot.client.get_world = lambda cid: {"openBattles": [], "adventureEntities": []}
            bot.client.get_battle = lambda cid: (_ for _ in ()).throw(ApiHttpError(404, "GET", "/v1/battles", "none"))

            def mock_travel(cid, cur, target, catalog, **kw):
                state["char"]["currentMapId"] = target
                state["char"]["position"] = {"x": 7, "y": 0}
                return {"character": json.loads(json.dumps(state["char"]))}

            def mock_move(cid, pos, **kw):
                state["char"]["position"] = {"x": int(pos["x"]), "y": int(pos["y"])}
                return {"character": json.loads(json.dumps(state["char"]))}

            def mock_forge(cid, ids):
                state["forge_calls"].append(list(ids))
                state["char"]["inventory"] = [
                    i for i in state["char"]["inventory"] if i.get("id") not in ids
                ]
                return {"dust": 6}

            bot.client.travel_to_map = mock_travel
            bot.client.move_to_position = mock_move
            bot.client.forge_dismantle = mock_forge
            bot._execute_action_plan = lambda ch, plan, elem, attrs, world=None: {
                "action": plan.kind, "battle_fought": False, "seen_map": ch["currentMapId"],
            }

            out = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(out["status"], "ok")
            self.assertEqual(out["outcome"]["seen_map"], "LW-H0")
            recs = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines()]
            plan_recs = [r for r in recs if r.get("event") == "cycle_plan"]
            self.assertEqual(plan_recs[-1]["map_id"], "LW-H0")

            # Now test _optimize_inventory_and_gold at Smithy: equip better ring -> refreshes char -> dismantles old ring!
            state["forge_calls"].clear()
            state["char"]["currentMapId"] = "LW-H0"
            state["char"]["position"] = {"x": 17, "y": 17}
            old_ring = {
                "id": "old-ring", "definitionId": "mossbound_ring", "slot": "ring",
                "rarity": "common", "bonuses": {"earth": 5}, "cardSlots": 0,
                "insertedCards": [], "equipped": True, "level": 1,
            }
            new_ring = {
                "id": "new-ring", "definitionId": "mossbound_ring", "slot": "ring",
                "rarity": "common", "bonuses": {"earth": 25}, "cardSlots": 0,
                "insertedCards": [], "equipped": False, "level": 1,
            }
            state["char"]["inventory"] = [old_ring, new_ring]

            def mock_equip(cid, iid):
                state["equip_calls"].append(iid)
                for it in state["char"]["inventory"]:
                    if it.get("slot") == "ring":
                        it["equipped"] = (it.get("id") == iid)
                return json.loads(json.dumps(state["char"]))

            bot.client.equip_item = mock_equip
            bot._optimize_inventory_and_gold(json.loads(json.dumps(state["char"])), "earth")
            self.assertEqual(state["equip_calls"], ["new-ring"])
            # After refreshing post-equip, old-ring (now unequipped & weaker) is dismantled, new-ring is protected!
            self.assertEqual(state["forge_calls"], [["old-ring"]])


class TestPhase1BMarket(unittest.TestCase):
    """Phase 1B: Market selling safety rules, pricing, deliveries, anti-spam."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def _make_bot(self, td_path: Path) -> DawnGlassBot:
        td_path.mkdir(parents=True, exist_ok=True)
        from bot.bot import DawnGlassBot as _Bot
        from bot.config import BotConfig as _Cfg, ScheduleConfig as _Sched
        sec = td_path / "account.json"
        sec.write_text(json.dumps({
            "email": "phase1b@example.com",
            "password": "AuditPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = _Cfg(
            secrets_path=sec,
            session_path=td_path / "session.json",
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=_Sched(
                active_start_hour=0, active_end_hour=24,
                action_delay_min_s=0.0, action_delay_max_s=0.0,
                micro_pause_prob=0.0, random_side_action_prob=0.0, skip_tick_prob=0.0,
            ),
        )
        bot = _Bot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        return bot

    def _char(self, *, inv=None, gold: int = 200, hp: int = 143,
              level: int = 5, map_id: str = "LW-H0", pos: dict | None = None) -> dict:
        return {
            "id": "char-1", "name": "TestRunner", "level": level, "xp": 0, "gold": gold,
            "hp": hp, "maxHp": 143, "energy": 1000, "currentMapId": map_id,
            "position": pos or {"x": 10, "y": 10},
            "inventory": inv if inv is not None else [],
            "bagUpgrades": 0, "derivedStats": {"maxHp": 143}, "attributes": {"earth": 10},
            "questProgress": [],
        }

    def test_market_purchase_hard_blocked_phase1(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            with self.assertRaises(PermissionError):
                bot.client._assert_path_allowed("/v1/market/char-1/listings/lid-9/purchase")
            # other market read/write paths are allowed
            bot.client._assert_path_allowed("/v1/market/char-1/listings")
            bot.client._assert_path_allowed("/v1/market/char-1/listings/lid-9")
            with self.assertRaises(PermissionError):
                bot.client._assert_path_allowed("/v1/payments/market")

    def test_market_listing_cap_and_fixed_lots(self) -> None:
        self.assertEqual(market_rules.max_listings(5), 7)
        self.assertEqual(market_rules.max_listings(10), 10)
        self.assertEqual(market_rules.max_listings(30), 20)
        char = self._char(inv=[
            {"id": "stack-1", "definitionId": "moss_fibre", "quantity": 37, "equipped": False},
            {"id": "stack-2", "definitionId": "oak_log", "quantity": 7, "equipped": False},
            {"id": "dust-1", "definitionId": "memory_dust", "quantity": 40, "equipped": False},
        ])
        cands = market_rules.select_stackable_candidates(char, self.catalog.items, EconomyPolicy())
        by_def = {c.definition_id: c for c in cands}
        self.assertIn("moss_fibre", by_def)
        self.assertEqual(by_def["moss_fibre"].quantity, 10)  # never 37
        self.assertNotIn("oak_log", by_def)   # below lot 10, waits to collect
        self.assertNotIn("memory_dust", by_def)  # dust needs 100 (or >=500 for lot 10)
        char_big = self._char(inv=[{"id": "dust-2", "definitionId": "memory_dust", "quantity": 150, "equipped": False}])
        cands_big = market_rules.select_stackable_candidates(char_big, self.catalog.items, EconomyPolicy())
        self.assertEqual(cands_big[0].quantity, 100)
        # cap: active 6 of 7 -> only 1 new listing on a trip
        policy = EconomyPolicy()
        self.assertEqual(min(policy.market_max_listings_per_trip, 7 - 6), 1)

    def test_market_pricing_undercut_floor_and_anti_dump_guard(self) -> None:
        policy = EconomyPolicy()
        mresp = {"catalog": [{"definitionId": "moss_fibre", "offers": [
            {"quantity": 10, "listing": {"status": "ACTIVE", "quantity": 10, "totalPrice": 100, "unitPrice": 10}}
        ]}], "equipment": []}
        prices = {"lowest": 10, "week": 10, "month": 10, "volume": 3}
        q = market_rules.price_stackable("moss_fibre", 10, mresp, prices, 2.0, policy)
        self.assertTrue(q.ok)
        self.assertIn(q.target_total, (95, 99))
        self.assertEqual(q.floor_total, 100)
        # anti-dump: floor 30*10=300 while week*10=1000 -> do not list at 295; hint 950
        mresp_dump = {"catalog": [{"definitionId": "moss_fibre", "offers": [
            {"quantity": 10, "listing": {"status": "ACTIVE", "quantity": 10, "totalPrice": 300, "unitPrice": 30}}
        ]}], "equipment": []}
        prices_dump = {"lowest": 30, "week": 100, "month": 100, "volume": 5}
        q2 = market_rules.price_stackable("moss_fibre", 10, mresp_dump, prices_dump, 2.0, policy)
        self.assertTrue(q2.ok)
        self.assertEqual(q2.target_total, 950)
        self.assertNotEqual(q2.target_total, 295)

    def test_market_fee_efficiency_blocks_1g_fee_on_cheap_single(self) -> None:
        policy = EconomyPolicy()
        self.assertEqual(market_rules.listing_fee(2), 1)
        self.assertGreater(market_rules.fee_ratio(2), 0.05)
        mresp = {"catalog": [{"definitionId": "oak_log", "offers": [
            {"quantity": 1, "listing": {"status": "ACTIVE", "quantity": 1, "totalPrice": 2, "unitPrice": 2}}
        ]}], "equipment": []}
        q = market_rules.price_stackable("oak_log", 1, mresp, {"lowest": 2, "week": 2}, 2.0, policy)
        self.assertFalse(q.ok)
        self.assertIn(q.reason, ("fee_over_5pct", "below_min_listing_total"))
        self.assertEqual(q.fee_ratio, 0.0)  # validation rejected before fee ratio

    def test_market_events_ack_and_recoveries_collect(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._char(inv=[
                {"id": "stack-1", "definitionId": "moss_fibre", "quantity": 37, "equipped": False},
                {"id": "card-boss", "definitionId": "broodmother_vitralis_card", "quantity": 1, "equipped": False},
            ])
            calls = {"ack": [], "collect": 0, "create": []}

            def get_character(cid):
                return char

            bot.client.get_character = get_character
            bot.client.move_to_position = lambda cid, pos, **kw: {"character": {"position": pos}}
            bot.client.market_events = lambda cid: [
                {"id": "ev-1", "status": "SOLD", "gold": 120, "quantity": 1, "name": "Moss Fibre"},
                {"id": "ev-2", "status": "EXPIRED", "gold": 0, "quantity": 1, "name": "Moss Fibre"},
            ]

            def ack(cid, ids):
                calls["ack"].append(list(ids)); return {}

            def collect(cid):
                calls["collect"] += 1; return {"collected": 1, "remaining": 0}

            bot.client.market_ack_events = ack
            bot.client.market_recoveries = lambda cid: [{"id": "rec-1", "reason": "MARKET_RETURN"}]
            bot.client.market_collect_recoveries = collect
            bot.client.market_listings = lambda cid: []
            bot.client.market_prices = lambda cid, d: {"lowest": 5, "week": 1, "month": 1, "volume": 1, "days": []}
            bot.client.market_definition = lambda cid, d: {
                "catalog": [{"definitionId": "moss_fibre", "offers": [
                    {"quantity": 1, "listing": {"status": "ACTIVE", "quantity": 1, "unitPrice": 5, "totalPrice": 5}}
                ]}], "equipment": [],
            }

            def create(cid, item_id, qty, total):
                calls["create"].append((cid, item_id, qty, total)); return {"id": "new-listing-1"}

            bot.client.market_create_listing = create
            bot.client.market_report = lambda cid, page=0: {"today": 120, "week": 120, "month": 120, "count": 1}
            res = bot._market_sync_and_sell(char, "earth")
            self.assertTrue(res["ok"])
            self.assertEqual(res["events_acked"], 2)
            self.assertEqual(res["sales_gold"], 120)
            self.assertEqual(calls["ack"], [["ev-1", "ev-2"]])
            self.assertEqual(calls["collect"], 1)
            self.assertEqual(res["recoveries"], 1)
            self.assertEqual(len(calls["create"]), 1)
            cid, item_id, qty, total = calls["create"][0]
            self.assertEqual((cid, item_id, qty), ("char-1", "stack-1", 10))
            self.assertIn(total, (49, 50))
            self.assertEqual(int(bot.market_state.data.get("sales_total_gold", 0)), 120)
            self.assertEqual(int(bot.market_state.data.get("fees_total_gold", 0)), 1)
            self.assertIn("new-listing-1", (bot.market_state.data.get("listing_meta") or {}))

    def test_market_cap_limits_creates_and_bag_full_skips_collect(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            inv = [
                {"id": "stack-1", "definitionId": "moss_fibre", "quantity": 37, "equipped": False},
                {"id": "stack-2", "definitionId": "binding_root", "quantity": 22, "equipped": False},
            ] + [{"id": f"f-{i}", "definitionId": "memory_dust", "quantity": 1, "equipped": False} for i in range(18)]
            char = self._char(inv=inv)
            calls = {"collect": 0, "create": []}
            bot.client.get_character = lambda cid: char
            bot.client.move_to_position = lambda cid, pos, **kw: {"character": {"position": pos}}
            bot.client.market_events = lambda cid: []
            bot.client.market_recoveries = lambda cid: [{"id": "rec-1"}]
            bot.client.market_collect_recoveries = lambda cid: calls.__setitem__("collect", calls["collect"] + 1) or {"collected": 1}
            # 20 items used => bag full -> no collect
            bot.client.market_listings = lambda cid: [{"id": f"L{i}"} for i in range(6)]  # cap 7 -> 1 slot
            bot.client.market_prices = lambda cid, d: {"lowest": 10, "week": 10, "month": 10, "volume": 2}
            bot.client.market_definition = lambda cid, d: {
                "catalog": [{"definitionId": d, "offers": [
                    {"quantity": 10, "listing": {"status": "ACTIVE", "quantity": 10, "totalPrice": 100, "unitPrice": 10}}
                ]}], "equipment": [],
            }
            bot.client.market_create_listing = lambda cid, iid, q, total: calls["create"].append((iid, q, total)) or {"id": "L-new"}
            bot.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}
            res = bot._market_sync_and_sell(char, "earth")
            self.assertEqual(calls["collect"], 0)
            self.assertEqual(len(calls["create"]), 1)

    def test_market_anti_cancel_spam_and_boss_card_protection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._char(inv=[])
            canceled = []
            bot.client.market_cancel_listing = lambda cid, lid: canceled.append(lid) or {}
            bot.client.market_definition = lambda cid, d: {"equipment": [{"totalPrice": 50, "status": "ACTIVE"}]}
            now = int(time.time())
            meta = {"lid-1": {"def_id": "mossbound_ring", "listed_at": now - 24 * 3600, "reprice_count": 0, "total_price": 100}}
            bot.market_state.update(listing_meta=meta)
            listings = [{"id": "lid-1", "totalPrice": 100}]
            self.assertFalse(bot._maybe_cancel_overpriced_listing(char, "char-1", listings))
            self.assertEqual(canceled, [])
            meta["lid-1"]["listed_at"] = now - 80 * 3600
            bot.market_state.update(listing_meta=meta)
            self.assertTrue(bot._maybe_cancel_overpriced_listing(char, "char-1", listings))
            self.assertEqual(canceled, ["lid-1"])
            self.assertEqual(int((bot.market_state.data["listing_meta"]["lid-1"]).get("reprice_count", 0)), 1)
            # boss card never auto-sold; ordinary monster card sellable
            char2 = self._char(inv=[
                {"id": "boss", "definitionId": "broodmother_vitralis_card", "quantity": 1, "equipped": False},
                {"id": "norm", "definitionId": "mossling_card", "quantity": 1, "equipped": False},
            ])
            cands = market_rules.select_stackable_candidates(char2, self.catalog.items, EconomyPolicy())
            defs = {c.definition_id for c in cands}
            self.assertNotIn("broodmother_vitralis_card", defs)
            self.assertIn("mossling_card", defs)

    def test_rare_2_3_slot_pricing_not_undercut_against_0_slot(self) -> None:
        policy = EconomyPolicy()
        item = {"id": "rare-2", "definitionId": "glasswing_charm", "cardSlots": 2, "rarity": "rare"}
        mresp = {"equipment": [
            {"totalPrice": 100, "status": "ACTIVE", "item": {"cardSlots": 0}},
            {"totalPrice": 120, "status": "ACTIVE", "item": {"cardSlots": 0}},
        ]}
        q = market_rules.price_equipment(item, mresp, {"lowest": 100}, min_total=50, policy=policy)
        self.assertTrue(q.ok)
        self.assertGreaterEqual(q.floor_total, 180)  # 2-slot premium x1.8 over 0-slot floor
        self.assertGreater(q.target_total, 100)
        # same-cardSlots offer exists -> anchor to it
        mresp2 = {"equipment": [
            {"totalPrice": 100, "status": "ACTIVE", "item": {"cardSlots": 0}},
            {"totalPrice": 300, "status": "ACTIVE", "item": {"cardSlots": 2}},
        ]}
        q2 = market_rules.price_equipment(item, mresp2, {"lowest": 100}, min_total=50, policy=policy)
        self.assertEqual(q2.floor_total, 300)
        self.assertEqual(q2.target_total, 295)

    def test_market_purchase_variants_and_create_validation(self) -> None:
        """Audit fix: block every purchase path variant + validate listing payload & ack array."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            blocked_variants = [
                "/v1/market/char-1/listings/lid-9/purchase",
                "/v1/market/char-1/listings/lid-9/purchase/",
                "/v1/market/char-1/listings/lid-9/purchase?confirm=1",
                "/v1/market/char-1/listings/lid-9/PURCHASE",
                "/v1/market/char-1/listings/lid-9/%70urchase",
                "/v1/market/char-1/listings/lid-9/%2570urchase",
                "/v1/market/char-1/listings/lid-9/purchase/extra",
                "/v1/market/char-1/listings/../listings/lid-9/purchase",
                "/v1/payments/%6d%61%72%6b%65%74",
            ]
            for p in blocked_variants:
                with self.assertRaises(PermissionError, msg=f"Failed to block {p}"):
                    bot.client._assert_path_allowed(p)
            # Valid market endpoints remain allowed
            for ok_p in (
                "/v1/market/char-1/listings",
                "/v1/market/char-1/listings/lid-9",
                "/v1/market/char-1/events",
                "/v1/market/char-1/collect",
                "/v1/market/char-1/recoveries",
                "/v1/market/char-1/report?page=0",
                "/v1/market/char-1/prices/moss_fibre",
                "/v1/market/char-1?definition=moss_fibre",
            ):
                bot.client._assert_path_allowed(ok_p)

            # Client-side validation for market_create_listing
            with self.assertRaises(ValueError):
                bot.client.market_create_listing("char-1", "", 10, 50)
            with self.assertRaises(ValueError):
                bot.client.market_create_listing("char-1", "inst-1", 37, 50)
            with self.assertRaises(ValueError):
                bot.client.market_create_listing("char-1", "inst-1", 10, 0)
            with self.assertRaises(ValueError):
                bot.client.market_create_listing("char-1", "inst-1", 10, 2147483648)

            # market_ack_events sends JSON list body and skips empty lists
            captured = []
            bot.client.api_request = lambda path, method="GET", body=None, idempotent=False, **kw: (
                captured.append((path, method, body, idempotent)) or {}
            )
            self.assertEqual(bot.client.market_ack_events("char-1", []), {})
            self.assertEqual(captured, [])
            bot.client.market_ack_events("char-1", ["e1", "e2"])
            self.assertEqual(captured, [("/v1/market/char-1/events", "POST", ["e1", "e2"], True)])

    def test_quest_reserved_craft_ingredients_and_item_safety_guards(self) -> None:
        """Audit fix: craft quest raw inputs reserved, catalog bound/keys/all 7 boss cards guarded."""
        # HeroMain live questProgress snapshot
        qp = [
            ["roots_across_road", "return", [2]],
            ["worked_by_hand", "active", [0]],
            ["river_provisions", "active", [0]],
            ["village_iron", "active", [0]],
            ["nell_bloom", "active", [0, 0]],
        ]
        reserved = market_rules.active_quest_reserved_defs(qp, self.catalog.quests, self.catalog.recipes)
        for must_reserve in ("oak_plank", "oak_log", "iron_ingot", "iron_ore", "silverfin"):
            self.assertIn(must_reserve, reserved)
        self.assertNotIn("moss_fibre", reserved)

        # Recursive craft quest (forge_rivets -> simple_iron_rivets -> iron_ingot -> iron_ore)
        reserved_rec = market_rules.active_quest_reserved_defs(
            [["forge_rivets", "active", [0]]], self.catalog.quests, self.catalog.recipes
        )
        self.assertTrue({"simple_iron_rivets", "iron_ingot", "iron_ore"}.issubset(reserved_rec))

        # All 7 boss cards blocked even when item_def is None/empty
        for boss_id in (
            "old_wickroot_card",
            "broodmother_vitralis_card",
            "splitjaw_matron_card",
            "amberheart_warden_card",
            "amberheart_matron_card",
            "unremembered_guide_card",
            "crownless_stag_card",
        ):
            self.assertTrue(market_rules.is_boss_card(boss_id, None), msg=boss_id)
            self.assertTrue(market_rules.is_boss_card(boss_id, self.catalog.items.get(boss_id)), msg=boss_id)

        # Catalog-bound keys blocked even if item dict omits `bound`
        for bound_key in ("rootglass_initiate_key", "amberheart_initiate_key", "crownless_initiate_key"):
            self.assertTrue(
                market_rules.is_never_sell(
                    {"id": f"k-{bound_key}", "definitionId": bound_key, "quantity": 5},
                    self.catalog.items.get(bound_key),
                )
            )

        # rootglass_burrow_key (type="resource" in game_data.json) treated as key: min 40g, reserve 2, lot 1
        self.assertEqual(
            market_rules.unit_min_price("rootglass_burrow_key", self.catalog.items.get("rootglass_burrow_key"), 5),
            40.0,
        )
        char = self._char(inv=[
            {"id": "k-rg-2", "definitionId": "rootglass_burrow_key", "quantity": 2},  # not >2 -> keep
            {"id": "k-ah-3", "definitionId": "amberheart_vault_key", "quantity": 3},  # >2 -> sell lot 1
            {"id": "cards-legacy", "definitionId": "moss_fibre", "quantity": 20, "cards": ["c1"]},
            {"id": "", "definitionId": "moss_fibre", "quantity": 20},  # missing instance id
            {"id": "zero-q", "definitionId": "moss_fibre", "quantity": 0},
            {"id": "oak-1", "definitionId": "oak_log", "quantity": 20},  # reserved by worked_by_hand
            {"id": "chowder-1", "definitionId": "silverfin_chowder", "quantity": 12},  # reserve 5 -> usable 7 < 10
            {"id": "dust-small", "definitionId": "memory_dust", "quantity": 2},
        ])
        cands = market_rules.select_stackable_candidates(
            char, self.catalog.items, EconomyPolicy(), reserved_defs=reserved
        )
        self.assertEqual([(c.item_id, c.definition_id, c.quantity, c.category) for c in cands], [
            ("k-ah-3", "amberheart_vault_key", 1, "key"),
        ])
        # With 3 rootglass_burrow_key -> sells lot 1 at min_total 40
        char_rg3 = self._char(inv=[{"id": "k-rg-3", "definitionId": "rootglass_burrow_key", "quantity": 3}])
        cands_rg3 = market_rules.select_stackable_candidates(char_rg3, self.catalog.items, EconomyPolicy())
        self.assertEqual([(c.definition_id, c.quantity, c.min_total) for c in cands_rg3], [
            ("rootglass_burrow_key", 1, 40),
        ])

    def test_pricing_edge_cases_float_unit_equipment_anti_dump_and_fee_boundary(self) -> None:
        """Audit fix: float unitPrice precision, empty/zero floors, fee boundary, equipment premium fallback."""
        policy = EconomyPolicy()
        # Float unitPrice (4.9) -> floor=49 (not truncated to 40!)
        mresp_float = {"catalog": [{"definitionId": "moss_fibre", "offers": [
            {"quantity": 10, "listing": {"status": "ACTIVE", "quantity": 1, "unitPrice": 4.9, "totalPrice": 0}}
        ]}]}
        q_float = market_rules.price_stackable("moss_fibre", 10, mresp_float, {}, 2.0, policy)
        self.assertTrue(q_float.ok)
        self.assertEqual(q_float.floor_total, 49)
        self.assertEqual(q_float.target_total, 48)

        # Invalid lot & missing/zero market prices
        self.assertFalse(market_rules.price_stackable("moss_fibre", 7, {}, {}, 2.0, policy).ok)
        self.assertEqual(market_rules.price_stackable("moss_fibre", 10, {}, {"lowest": 0, "week": None}, 2.0, policy).reason, "no_market_price")

        # Fee boundary: 20g -> fee 1g (5.0%) OK; 19g -> rejected; low policy min_listing still blocked by 5% fee
        self.assertTrue(market_rules._validate_quote(20, 21, 1, 20, policy).ok)
        self.assertFalse(market_rules._validate_quote(19, 20, 1, 10, policy).ok)
        low_pol = EconomyPolicy(market_min_listing_total_gold=0)
        q_fee = market_rules._validate_quote(10, 11, 1, 5, low_pol)
        self.assertFalse(q_fee.ok)
        self.assertEqual(q_fee.reason, "fee_over_5pct")
        self.assertFalse(market_rules._validate_quote(0, 0, 1, 0, low_pol).ok)

        # Equipment with no live offers applies 2-slot/3-slot premium to prices.lowest & anti-dump works for 1-slot
        item_3 = {"id": "r3", "definitionId": "glasswing_charm", "cardSlots": 3, "rarity": "rare"}
        q_fb = market_rules.price_equipment(item_3, {"equipment": []}, {"lowest": 100}, min_total=150, policy=policy)
        self.assertTrue(q_fb.ok)
        self.assertEqual(q_fb.floor_total, 300)
        self.assertEqual(q_fb.target_total, 295)

        item_1 = {"id": "r1", "definitionId": "glasswing_charm", "cardSlots": 1, "rarity": "rare"}
        mresp_eq_dump = {"equipment": [{"id": "o1", "status": "ACTIVE", "totalPrice": 40, "item": {"cardSlots": 1}}]}
        q_dump = market_rules.price_equipment(item_1, mresp_eq_dump, {"week": 100}, min_total=35, policy=policy)
        self.assertTrue(q_dump.ok)
        self.assertEqual(q_dump.target_total, 95)

    def test_market_cache_reuse_pruning_pocket_gold_and_indoor_hub_integration(self) -> None:
        """Audit fix: price_cache TTL reuse, clean schema, meta pruning, pocket gold after bank, DG-FORGE->LW-H0."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            # Clean market_state schema (no bot_state fields like battles_won)
            self.assertNotIn("battles_won", bot.market_state.data)
            self.assertIn("price_cache", bot.market_state.data)

            # Seed stale listing_meta + active listing + 2 sellable stacks with gold == keep_pocket_gold (60)
            bot.market_state.update(listing_meta={
                "stale-sold": {"def_id": "oak_log", "listed_at": int(time.time()) - 100, "total_price": 40},
                "active-1": {"def_id": "moss_fibre", "listed_at": int(time.time()) - 100, "total_price": 49},
            })
            char = self._char(gold=60, inv=[
                {"id": "s1", "definitionId": "moss_fibre", "quantity": 20},
                {"id": "s2", "definitionId": "binding_root", "quantity": 20},
                {"id": "s3", "definitionId": "glass_dust", "quantity": 20},
            ])
            price_calls = []
            created = []
            bot.client.get_character = lambda cid: char
            bot.client.move_to_position = lambda cid, pos, **kw: {"character": {"position": pos}}
            bot.client.market_events = lambda cid: []
            bot.client.market_recoveries = lambda cid: []
            # Include a non-ACTIVE listing that must NOT count toward cap
            bot.client.market_listings = lambda cid: [
                {"id": "active-1", "status": "ACTIVE"},
                {"id": "expired-old", "status": "EXPIRED"},
            ]

            def mock_prices(cid, d):
                price_calls.append(d)
                if d == "glass_dust":
                    return {"lowest": None, "week": None, "volume": 0}
                return {"lowest": 5, "week": 5, "volume": 2}

            def mock_def(cid, d):
                if d == "glass_dust":
                    return {"catalog": [], "equipment": []}
                return {"catalog": [{"definitionId": d, "offers": [
                    {"quantity": 10, "listing": {"status": "ACTIVE", "quantity": 10, "totalPrice": 50, "unitPrice": 5}}
                ]}], "equipment": []}

            bot.client.market_prices = mock_prices
            bot.client.market_definition = mock_def
            bot.client.market_create_listing = lambda cid, iid, q, total: (
                created.append((iid, q, total)) or {"id": f"L-{len(created)}"}
            )
            bot.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}

            res1 = bot._market_sync_and_sell(char, "earth")
            self.assertTrue(res1["ok"])
            # Both s1 & s2 listed even though gold started at 60 (keep_pocket_gold) -> 59 -> 58!
            self.assertEqual(len(created), 2)
            # Stale listing pruned, active-1 retained
            self.assertNotIn("stale-sold", bot.market_state.data["listing_meta"])
            self.assertIn("active-1", bot.market_state.data["listing_meta"])
            # Second sync reuses cached price for skipped glass_dust (0 extra API call for glass_dust!)
            price_calls.clear()
            char_only_gd = self._char(gold=58, inv=[{"id": "s3", "definitionId": "glass_dust", "quantity": 20}])
            bot.client.get_character = lambda cid: char_only_gd
            res2 = bot._market_sync_and_sell(char_only_gd, "earth")
            self.assertEqual(price_calls, [])
            self.assertEqual(res2["skipped"][0]["reason"], "no_market_price")

            # Indoor DG-FORGE -> Bank skipped (gold<210) -> Market step travels back to LW-H0!
            bot2 = self._make_bot(Path(td) / "hub_indoor")
            bot2.state.update(smithy_mode="indoor")
            loc = {"map": "LW-H0", "pos": {"x": 10, "y": 10}}
            travels = []
            junk = {
                "id": "j1", "definitionId": "mossbound_ring", "slot": "ring",
                "rarity": "common", "bonuses": {"water": 1}, "cardSlots": 0,
                "insertedCards": [], "equipped": False, "level": 1,
            }
            eq = {
                "id": "e1", "definitionId": "mossbound_ring", "slot": "ring",
                "rarity": "common", "bonuses": {"earth": 50}, "cardSlots": 0,
                "insertedCards": [], "equipped": True, "level": 1,
            }
            c_hub = self._char(gold=100, inv=[eq, junk])

            def get_ch(cid):
                out = dict(c_hub)
                out["currentMapId"] = loc["map"]
                out["position"] = dict(loc["pos"])
                return out

            def trav(cid, cur, target, catalog, **kw):
                travels.append((cur, target))
                loc["map"] = target
                loc["pos"] = {"x": 5, "y": 9} if target == "DG-FORGE" else {"x": 18, "y": 18}
                return {"character": get_ch(cid)}

            bot2.client.get_character = get_ch
            bot2.client.travel_to_map = trav
            bot2.client.move_to_position = lambda cid, pos, **kw: loc.__setitem__("pos", pos) or {"character": get_ch(cid)}
            bot2.client.forge_dismantle = lambda cid, ids: c_hub.__setitem__("inventory", [eq]) or {"dust": 2}
            bot2.client.market_events = lambda cid: []
            bot2.client.market_recoveries = lambda cid: []
            bot2.client.market_listings = lambda cid: []
            bot2.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}
            hub_res = bot2._town_hub_routine(get_ch("char-1"), "earth", proactive_trip=False)
            self.assertIn(("LW-H0", "DG-FORGE"), travels)
            self.assertIn(("DG-FORGE", "LW-H0"), travels)
            self.assertIn("dismantle", hub_res["tended"])
            self.assertIn("market", hub_res["tended"])

    def test_reprice_cancel_edge_cases_and_persistent_reprice_count(self) -> None:
        """Audit fix: no ValueError on empty/0 offers, match cardSlots, support stackables, persist reprice_count."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            now = int(time.time())
            char = self._char(inv=[])
            canceled = []
            bot.client.market_cancel_listing = lambda cid, lid: canceled.append(lid) or {}

            # 1) Non-empty offers with totalPrice=0 must NOT raise ValueError
            bot.market_state.update(listing_meta={
                "lid-eq": {
                    "def_id": "glasswing_charm", "item_id": "item-rare-2", "qty": 1,
                    "card_slots": 2, "listed_at": now - 90 * 3600, "reprice_count": 0, "total_price": 300,
                }
            })
            listings = [{"id": "lid-eq", "status": "ACTIVE", "totalPrice": 300}]
            bot.client.market_definition = lambda cid, d: {"equipment": [{"id": "o0", "status": "ACTIVE", "totalPrice": 0}]}
            self.assertFalse(bot._maybe_cancel_overpriced_listing(char, "char-1", listings))

            # 2) 2-slot Rare NOT canceled because only 0-slot offers are cheaper; also ignores own listing
            bot.client.market_definition = lambda cid, d: {"equipment": [
                {"id": "other-0", "status": "ACTIVE", "totalPrice": 50, "item": {"cardSlots": 0}},
                {"id": "lid-eq", "status": "ACTIVE", "totalPrice": 300, "item": {"cardSlots": 2}},
            ]}
            self.assertFalse(bot._maybe_cancel_overpriced_listing(char, "char-1", listings))

            # 3) Same-slot cheaper offer triggers cancel & persists item_reprice_counts
            bot.client.market_definition = lambda cid, d: {"equipment": [
                {"id": "other-2", "status": "ACTIVE", "totalPrice": 150, "item": {"cardSlots": 2}},
            ]}
            self.assertTrue(bot._maybe_cancel_overpriced_listing(char, "char-1", listings))
            self.assertEqual(canceled, ["lid-eq"])
            self.assertEqual(bot.market_state.data["item_reprice_counts"]["item-rare-2"], 1)

            # 4) Re-listed under new lid-eq-2 with reprice_count=0 in meta still honors item_reprice_counts >= max (2)
            bot.market_state.update(
                item_reprice_counts={"item-rare-2": 2},
                listing_meta={
                    "lid-eq-2": {
                        "def_id": "glasswing_charm", "item_id": "item-rare-2", "qty": 1,
                        "card_slots": 2, "listed_at": now - 90 * 3600, "reprice_count": 0, "total_price": 300,
                    }
                },
            )
            self.assertFalse(bot._maybe_cancel_overpriced_listing(char, "char-1", [{"id": "lid-eq-2", "status": "ACTIVE", "totalPrice": 300}]))

            # 5) Stackable 72h overpriced listing IS canceled when bag has space, skipped when bag full
            canceled.clear()
            bot.market_state.update(
                item_reprice_counts={},
                listing_meta={
                    "lid-stk": {
                        "def_id": "moss_fibre", "item_id": "stk-1", "qty": 10,
                        "listed_at": now - 80 * 3600, "reprice_count": 0, "total_price": 100,
                    }
                },
            )
            bot.client.market_definition = lambda cid, d: {
                "catalog": [{"definitionId": "moss_fibre", "offers": [
                    {"quantity": 10, "listing": {"id": "other-stk", "status": "ACTIVE", "quantity": 10, "totalPrice": 50, "unitPrice": 5}}
                ]}],
                "equipment": [],
            }
            full_char = self._char(inv=[{"id": f"x-{i}", "definitionId": "moss_fibre", "quantity": 1} for i in range(20)])
            self.assertFalse(bot._maybe_cancel_overpriced_listing(full_char, "char-1", [{"id": "lid-stk", "status": "ACTIVE", "totalPrice": 100}]))
            self.assertTrue(bot._maybe_cancel_overpriced_listing(char, "char-1", [{"id": "lid-stk", "status": "ACTIVE", "totalPrice": 100}]))
            self.assertEqual(canceled, ["lid-stk"])


class TestPhase1CGatheringAndCraftQuests(unittest.TestCase):
    """Phase 1C: 2,383 resource nodes, craft quest planning/execution, gathering guards."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def _make_bot(self, td_path: Path) -> DawnGlassBot:
        from bot.bot import DawnGlassBot as _Bot
        from bot.config import BotConfig as _Cfg, ScheduleConfig as _Sched
        td_path.mkdir(parents=True, exist_ok=True)
        sec = td_path / "account.json"
        sec.write_text(json.dumps({
            "email": "phase1c@example.com",
            "password": "AuditPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = _Cfg(
            secrets_path=sec,
            session_path=td_path / "session.json",
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=_Sched(
                active_start_hour=0, active_end_hour=24,
                action_delay_min_s=0.0, action_delay_max_s=0.0,
                micro_pause_prob=0.0, random_side_action_prob=0.0, skip_tick_prob=0.0,
            ),
        )
        bot = _Bot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        return bot

    def _char(self, *, inv=None, map_id: str = "LW-H0", pos: dict | None = None,
              profs: dict | None = None, quest_progress: list | None = None,
              level: int = 5, gold: int = 100) -> dict:
        professions = profs or {"woodworker": 1, "miner": 1, "hunter_fisher": 1, "forgecrafter": 1}
        return {
            "id": "char-1", "name": "TestRunner", "classId": "farstrider", "level": level,
            "xp": 0, "gold": gold, "hp": 143, "maxHp": 143, "energy": 1000,
            "currentMapId": map_id, "position": pos or {"x": 12, "y": 12},
            "inventory": inv if inv is not None else [],
            "professions": [{"id": k, "level": v, "xp": 0, "xpNext": 55} for k, v in professions.items()],
            "attributes": {"earth": 10}, "derivedStats": {"maxHp": 143},
            "questProgress": quest_progress if quest_progress is not None else [],
            "achievementProgress": [],
        }

    def test_catalog_contains_2383_resource_nodes_across_12_resources(self) -> None:
        total = sum(len(m.get("resources", [])) for m in self.catalog.maps.values())
        by_res: dict[str, int] = {}
        for m in self.catalog.maps.values():
            for r in m.get("resources", []):
                by_res[r["resourceId"]] = by_res.get(r["resourceId"], 0) + 1
        self.assertEqual(total, 2383)
        self.assertEqual(len(by_res), 12)
        self.assertEqual(by_res["oak_log"], 809)
        self.assertEqual(by_res["iron_ore"], 360)
        self.assertEqual(by_res["silverfin"], 120)
        self.assertEqual(by_res["glass_carp"], 18)
        # High-density spots claimed by plan
        self.assertEqual(sum(1 for r in self.catalog.maps["MW-02"]["resources"] if r["resourceId"] == "iron_ore"), 14)
        self.assertEqual(sum(1 for r in self.catalog.maps["MW-22"]["resources"] if r["resourceId"] == "oak_log"), 24)
        self.assertEqual(sum(1 for r in self.catalog.maps["MW-13"]["resources"] if r["resourceId"] == "silverfin"), 16)
        # Professions + workshops from bundle exports
        self.assertEqual(set(self.catalog.professions), {"woodworker", "miner", "hunter_fisher", "forgecrafter"})
        ws = self.catalog.workshop_for_profession("miner")
        self.assertEqual(ws[0], "LW-H0")
        self.assertEqual(ws[1]["id"], "miner-workshop")
        self.assertEqual(ws[1]["approach"], {"x": 16, "y": 9})

    def test_craft_quest_plan_gathers_missing_mats_then_crafts_at_workshop(self) -> None:
        # village_iron: craft iron_ingot = 5 iron_ore. With only 3 ore -> plan harvest iron_ore.
        char_low = self._char(
            inv=[{"id": "ore-1", "definitionId": "iron_ore", "quantity": 3, "equipped": False}],
            quest_progress=[["village_iron", "active", [0]]],
        )
        char_low["quests"] = self.catalog.hydrate_quests(char_low["questProgress"])
        plan = self.engine.plan_next_action(char_low, {}, primary_element="earth")
        self.assertEqual(plan.kind, "quest_harvest")
        self.assertEqual(plan.resource_id, "iron_ore")
        self.assertEqual(plan.quest_id, "village_iron")
        self.assertEqual(plan.target_map_id, "MW-02")  # 1 hop from LW-H0, 14 nodes
        self.assertTrue(plan.adjacent)
        # With 5 ore -> craft at miner-workshop on LW-H0
        char_ok = self._char(
            inv=[{"id": "ore-1", "definitionId": "iron_ore", "quantity": 5, "equipped": False}],
            quest_progress=[["village_iron", "active", [0]]],
        )
        char_ok["quests"] = self.catalog.hydrate_quests(char_ok["questProgress"])
        plan2 = self.engine.plan_next_action(char_ok, {}, primary_element="earth")
        self.assertEqual(plan2.kind, "quest_craft")
        self.assertEqual(plan2.recipe_id, "iron_ingot")
        self.assertEqual(plan2.workshop_id, "miner-workshop")
        self.assertEqual(plan2.target_map_id, "LW-H0")
        # worked_by_hand: 6 oak_log -> craft oak_plank at woodworker workshop
        char_wood = self._char(
            inv=[{"id": "log-1", "definitionId": "oak_log", "quantity": 6, "equipped": False}],
            quest_progress=[["worked_by_hand", "active", [0]]],
        )
        char_wood["quests"] = self.catalog.hydrate_quests(char_wood["questProgress"])
        plan3 = self.engine.plan_next_action(char_wood, {}, primary_element="earth")
        self.assertEqual(plan3.kind, "quest_craft")
        self.assertEqual(plan3.recipe_id, "oak_plank")
        self.assertEqual(plan3.workshop_id, "woodworker-workshop")

        # Execute quest_craft against stubbed client: calls craft_recipe with right payload
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            calls = {"craft": [], "move": []}
            updated = dict(char_ok)
            updated["professions"] = [{"id": "miner", "level": 1, "xp": 16, "xpNext": 55}]
            bot.client.get_character = lambda cid: updated
            bot.client.move_to_position = lambda cid, pos, **kw: calls["move"].append(pos) or {}
            bot.client.craft_recipe = lambda cid, rid, ws, quantity=1: calls["craft"].append((cid, rid, ws, quantity)) or {"result": "Iron Ingot"}
            bot.client.achievementProgress = []
            out = bot._execute_action_plan(char_ok, plan2, "earth", {"earth": 10})
            self.assertEqual(out["action"], "quest_craft")
            self.assertEqual(calls["craft"], [("char-1", "iron_ingot", "miner-workshop", 1)])
            self.assertIn({"x": 16, "y": 9}, calls["move"])

    def test_gathering_skips_respawning_nodes_from_ws_push(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            nodes = self.catalog.maps["MW-03"]["resources"]
            n1 = next(r for r in nodes if r["resourceId"] == "moss_fibre")
            n2 = next(r for r in nodes if r["resourceId"] == "moss_fibre" and r["id"] != n1["id"])
            char = self._char(
                map_id="MW-03",
                pos={"x": 12, "y": 12},
                inv=[{"id": "mf", "definitionId": "moss_fibre", "quantity": 5, "equipped": False}],
            )
            now_ms = int(time.time() * 1000)
            world = {"adventureEntities": [
                {"id": n1["id"], "kind": "resource", "name": "Moss Fibre", "x": n1["position"]["x"],
                 "y": n1["position"]["y"], "available": False, "availableAt": now_ms + 60_000},
                {"id": n2["id"], "kind": "resource", "name": "Moss Fibre", "x": n2["position"]["x"],
                 "y": n2["position"]["y"], "available": True},
            ]}
            # Make n2 within radius: move char near n2
            char["position"] = {"x": n2["position"]["x"] + 1, "y": n2["position"]["y"]}
            plan = bot._maybe_opportunistic_gather(char, world)
            self.assertIsNotNone(plan)
            self.assertEqual(plan.kind, "gather")
            self.assertEqual(plan.entity_id, n2["id"])
            self.assertTrue(plan.adjacent)

    def test_gathering_respects_profession_level_and_bag_full(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            # Ember Eel requires Hunter-Fisher Lv15; char Lv3 must not gather it
            eel = next(r for r in self.catalog.maps["MW-05"]["resources"] if r["resourceId"] == "ember_eel")
            char = self._char(
                map_id="MW-05",
                pos={"x": eel["position"]["x"], "y": eel["position"]["y"] + 1},
                profs={"woodworker": 1, "miner": 1, "hunter_fisher": 3, "forgecrafter": 1},
            )
            world = {"adventureEntities": [
                {"id": eel["id"], "kind": "resource", "name": "Ember Eel",
                 "x": eel["position"]["x"], "y": eel["position"]["y"], "available": True},
            ]}
            self.assertIsNone(bot._maybe_opportunistic_gather(char, world))
            # Bag full (20/20) and no existing stack for a new resource -> no gather
            sf = next(r for r in self.catalog.maps["MW-04"]["resources"] if r["resourceId"] == "silverfin")
            full_inv = [{"id": f"x-{i}", "definitionId": "memory_dust", "quantity": 1, "equipped": False} for i in range(20)]
            char2 = self._char(map_id="MW-04", pos={"x": sf["position"]["x"], "y": sf["position"]["y"] + 1}, inv=full_inv)
            world2 = {"adventureEntities": [
                {"id": sf["id"], "kind": "resource", "name": "Silverfin",
                 "x": sf["position"]["x"], "y": sf["position"]["y"], "available": True},
            ]}
            self.assertIsNone(bot._maybe_opportunistic_gather(char2, world2))

    def test_node_stolen_conflict_marks_cooldown_and_switches_node(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            nodes = [r for r in self.catalog.maps["MW-03"]["resources"] if r["resourceId"] == "moss_fibre"]
            n1, n2 = nodes[0], nodes[1]
            char = self._char(
                map_id="MW-03",
                pos={"x": n1["position"]["x"], "y": n1["position"]["y"] + 1},
                inv=[{"id": "mf", "definitionId": "moss_fibre", "quantity": 5, "equipped": False}],
            )
            world = {"adventureEntities": [
                {"id": n1["id"], "kind": "resource", "name": "Moss Fibre",
                 "x": n1["position"]["x"], "y": n1["position"]["y"], "available": True},
                {"id": n2["id"], "kind": "resource", "name": "Moss Fibre",
                 "x": n2["position"]["x"], "y": n2["position"]["y"], "available": True},
            ]}
            plan = bot._maybe_opportunistic_gather(char, world)
            self.assertEqual(plan.entity_id, n1["id"])
            bot.client.approach_and_interact = lambda *a, **k: (_ for _ in ()).throw(
                ColyseusCommandError("node already harvested", code="UNAVAILABLE")
            )
            out = bot._execute_action_plan(char, plan, "earth", {"earth": 10}, world=world)
            self.assertEqual(out["status"], "node_unavailable")
            self.assertIn(n1["id"], bot._node_cooldown_until)
            # Next opportunistic pick skips cooled-down node and switches to n2
            bot.state.update(last_opportunistic_gather_at=0)
            char["position"] = {"x": n2["position"]["x"], "y": n2["position"]["y"]}
            plan2 = bot._maybe_opportunistic_gather(char, world)
            self.assertIsNotNone(plan2)
            self.assertEqual(plan2.entity_id, n2["id"])

    def test_intermediate_craft_chain_monster_drop_prof_level_and_zero_hop_priority(self) -> None:
        # 1) Intermediate chain: forge_rivets (simple_iron_rivets x4 <- iron_ingot <- 5 iron_ore)
        c0 = self._char(inv=[], quest_progress=[["forge_rivets", "active", [0]]])
        c0["quests"] = self.catalog.hydrate_quests(c0["questProgress"])
        p0 = self.engine.plan_next_action(c0, {}, primary_element="earth")
        self.assertEqual(p0.kind, "quest_harvest")
        self.assertEqual(p0.resource_id, "iron_ore")

        c1 = self._char(
            inv=[{"id": "ore", "definitionId": "iron_ore", "quantity": 5, "equipped": False}],
            quest_progress=[["forge_rivets", "active", [0]]],
        )
        c1["quests"] = self.catalog.hydrate_quests(c1["questProgress"])
        p1 = self.engine.plan_next_action(c1, {}, primary_element="earth")
        self.assertEqual(p1.kind, "quest_craft")
        self.assertEqual(p1.recipe_id, "iron_ingot")
        self.assertEqual(p1.workshop_id, "miner-workshop")

        c2 = self._char(
            inv=[{"id": "ing", "definitionId": "iron_ingot", "quantity": 1, "equipped": False}],
            quest_progress=[["forge_rivets", "active", [0]]],
        )
        c2["quests"] = self.catalog.hydrate_quests(c2["questProgress"])
        p2 = self.engine.plan_next_action(c2, {}, primary_element="earth")
        self.assertEqual(p2.kind, "quest_craft")
        self.assertEqual(p2.recipe_id, "simple_iron_rivets")
        self.assertEqual(p2.craft_quantity, 1)

        # 2) Monster-drop ingredient: chair_last (silverfin_chowder needs 2 silverfin + 1 dewcap_milk)
        c_drop = self._char(
            level=7,
            inv=[{"id": "sf", "definitionId": "silverfin", "quantity": 2, "equipped": False}],
            quest_progress=[["chair_last", "active", [0]]],
        )
        c_drop["quests"] = self.catalog.hydrate_quests(c_drop["questProgress"])
        p_drop = self.engine.plan_next_action(c_drop, {}, primary_element="earth")
        self.assertEqual(p_drop.kind, "quest_kill")
        self.assertEqual(p_drop.monster_id, "dewcap")

        # 3) Profession level required: amber_worked_wood (ironbark_plank reqLv 5) with woodworker Lv1 -> oak_log
        c_lvl = self._char(
            level=13,
            profs={"woodworker": 1, "miner": 1, "hunter_fisher": 1, "forgecrafter": 1},
            quest_progress=[["amber_worked_wood", "active", [0]]],
        )
        c_lvl["quests"] = self.catalog.hydrate_quests(c_lvl["questProgress"])
        p_lvl = self.engine.plan_next_action(c_lvl, {}, primary_element="earth")
        self.assertEqual(p_lvl.kind, "quest_harvest")
        self.assertEqual(p_lvl.resource_id, "oak_log")

        # 4) Highest-XP leveling resource for hunter_fisher Lv1 -> silverfin (12 XP) over moss_fibre (8 XP)
        p_hf = self.engine._plan_level_profession(c_lvl, "hunter_fisher", 5, "q1", "LW-H0", "moss_tea")
        self.assertIsNotNone(p_hf)
        self.assertEqual(p_hf.resource_id, "silverfin")

        # 5) Harvest objective requiring prof Lv5 (loom_glass -> glass_quartz) with miner Lv1 -> levels miner via iron_ore
        c_harv = self._char(
            level=13,
            profs={"woodworker": 1, "miner": 1, "hunter_fisher": 1, "forgecrafter": 1},
            quest_progress=[["loom_glass", "active", [0]]],
        )
        c_harv["quests"] = self.catalog.hydrate_quests(c_harv["questProgress"])
        p_harv = self.engine.plan_next_action(c_harv, {}, primary_element="earth")
        self.assertEqual(p_harv.kind, "quest_harvest")
        self.assertEqual(p_harv.resource_id, "iron_ore")

        # 6) Gold cost guard (rootglass_burrow_key costs 25g)
        key_inv = [
            {"id": "i1", "definitionId": "reinforced_oak_frame", "quantity": 1, "equipped": False},
            {"id": "i2", "definitionId": "iron_lock_mechanism", "quantity": 1, "equipped": False},
            {"id": "i3", "definitionId": "moss_binding_cord", "quantity": 1, "equipped": False},
            {"id": "i4", "definitionId": "glass_dust", "quantity": 6, "equipped": False},
            {"id": "i5", "definitionId": "dewcap_milk", "quantity": 2, "equipped": False},
        ]
        c_broke = self._char(
            level=12, gold=10, inv=key_inv,
            profs={"woodworker": 10, "miner": 10, "hunter_fisher": 10, "forgecrafter": 10},
        )
        self.assertIsNone(self.engine.plan_craft_for_item(c_broke, "rootglass_burrow_key", "k1", "LW-H0"))
        c_rich = dict(c_broke, gold=50)
        p_key = self.engine.plan_craft_for_item(c_rich, "rootglass_burrow_key", "k1", "LW-H0")
        self.assertIsNotNone(p_key)
        self.assertEqual(p_key.kind, "quest_craft")

        # 7) Zero-hop ready craft on LW-H0 runs BEFORE accept_quest (e.g. needle_watch / side quests)
        c_lwh0 = self._char(
            level=7, map_id="LW-H0",
            inv=[{"id": "log", "definitionId": "oak_log", "quantity": 6, "equipped": False}],
            quest_progress=[
                ["worked_by_hand", "active", [0]],
                ["needle_watch", "available", [0]],
                ["post_spill", "available", [0, 0]],
            ],
        )
        c_lwh0["quests"] = self.catalog.hydrate_quests(c_lwh0["questProgress"])
        p_zero = self.engine.plan_next_action(c_lwh0, {}, primary_element="earth")
        self.assertEqual(p_zero.kind, "quest_craft")
        self.assertEqual(p_zero.quest_id, "worked_by_hand")
        self.assertEqual(p_zero.recipe_id, "oak_plank")

    def test_craft_422_workshop_required_fallback_and_error_handling(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._char(
                inv=[{"id": "ore-1", "definitionId": "iron_ore", "quantity": 5, "equipped": False}],
                quest_progress=[["village_iron", "active", [0]]],
            )
            char["quests"] = self.catalog.hydrate_quests(char["questProgress"])
            plan = self.engine.plan_next_action(char, {}, primary_element="earth")
            self.assertEqual(plan.kind, "quest_craft")

            # Case 1: 422 WORKSHOP_REQUIRED outdoors -> falls back to DG-SMELTERY indoor and succeeds
            loc = {"map": "LW-H0"}
            travels = []
            craft_maps = []
            bot.client.get_character = lambda cid: dict(char, currentMapId=loc["map"])
            bot.client.travel_to_map = lambda cid, frm, to, cat, **kw: travels.append((frm, to)) or loc.__setitem__("map", to) or {"character": dict(char, currentMapId=to)}
            bot.client.move_to_position = lambda cid, pos, **kw: {}

            def craft_fallback(cid, rid, ws, quantity=1):
                craft_maps.append(loc["map"])
                if loc["map"] == "LW-H0":
                    raise ApiHttpError(422, "POST", f"/v1/characters/{cid}/craft", '{"error":{"code":"WORKSHOP_REQUIRED"}}', code="WORKSHOP_REQUIRED")
                return {"result": "Iron Ingot"}

            bot.client.craft_recipe = craft_fallback
            out = bot._execute_action_plan(char, plan, "earth", {"earth": 10})
            self.assertEqual(out["action"], "quest_craft")
            self.assertNotIn("status", out)
            self.assertEqual(craft_maps, ["LW-H0", "DG-SMELTERY"])
            self.assertIn(("LW-H0", "DG-SMELTERY"), travels)

            # Case 2: Non-workshop 422 (e.g. INSUFFICIENT_INGREDIENTS) returns craft_failed cleanly
            loc["map"] = "LW-H0"
            bot.client.craft_recipe = lambda cid, rid, ws, quantity=1: (_ for _ in ()).throw(
                ApiHttpError(422, "POST", f"/v1/characters/{cid}/craft", '{"error":{"code":"INSUFFICIENT_INGREDIENTS"}}', code="INSUFFICIENT_INGREDIENTS")
            )
            out2 = bot._execute_action_plan(char, plan, "earth", {"earth": 10})
            self.assertEqual(out2["status"], "craft_failed")
            self.assertEqual(out2["error_code"], "INSUFFICIENT_INGREDIENTS")

    def test_quest_harvest_ws_resources_error_404_and_bag_guards(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            nodes = [r for r in self.catalog.maps["MW-02"]["resources"] if r["resourceId"] == "iron_ore"]
            n1, n2 = nodes[0], nodes[1]
            now_ms = int(time.time() * 1000)

            # Inject Colyseus WS latest_resources marking n1 respawning in the future
            class _FakeCh:
                latest_resources = {"MW-02": {n1["id"]: now_ms + 90_000}}

            bot.client._world_channels["char-1"] = _FakeCh()
            char = self._char(
                map_id="MW-02",
                pos={"x": n1["position"]["x"], "y": n1["position"]["y"] + 1},
                inv=[{"id": "ore", "definitionId": "iron_ore", "quantity": 2, "equipped": False}],
            )
            world = {"adventureEntities": [
                {"id": n1["id"], "kind": "resource", "name": "Iron Ore",
                 "x": n1["position"]["x"], "y": n1["position"]["y"], "available": True},
                {"id": n2["id"], "kind": "resource", "name": "Iron Ore",
                 "x": n2["position"]["x"], "y": n2["position"]["y"], "available": True},
            ]}

            # 1) Opportunistic gather honors WS latest_resources (skips n1, picks n2 if within radius)
            char_near_n2 = dict(char, position={"x": n2["position"]["x"], "y": n2["position"]["y"] + 1})
            og = bot._maybe_opportunistic_gather(char_near_n2, world)
            self.assertIsNotNone(og)
            self.assertEqual(og.entity_id, n2["id"])
            # Planning alone must NOT mutate last_opportunistic_gather_at
            self.assertEqual(int(bot.state.data.get("last_opportunistic_gather_at") or 0), 0)

            # 2) quest_harvest refreshes live availability, skips WS-respawning n1 -> picks n2 -> handles 404 without crash!
            qh_plan = ActionPlan(
                kind="quest_harvest", target_map_id="MW-02", quest_id="village_iron",
                entity_id=n1["id"], entity_pos=n1["position"], adjacent=True,
                resource_id="iron_ore", reason="Gather iron_ore",
            )
            interacted = []

            def fail_404(cid, eid, pos, **kw):
                interacted.append(eid)
                raise ApiHttpError(404, "POST", "/v1/world/node", "Node not found", code="NOT_FOUND")

            bot.client.approach_and_interact = fail_404
            out = bot._execute_action_plan(char, qh_plan, "earth", {"earth": 10}, world=world)
            self.assertEqual(interacted, [n2["id"]])  # Skipped WS-respawning n1!
            self.assertEqual(out["status"], "node_unavailable")
            self.assertIn(n2["id"], bot._node_cooldown_until)

            # 3) Bag full guard on quest_harvest (refuses without calling approach_and_interact)
            full_inv = [{"id": f"x-{i}", "definitionId": "memory_dust", "quantity": 1, "equipped": False} for i in range(20)]
            char_full = self._char(map_id="MW-02", inv=full_inv)
            interacted.clear()
            out_full = bot._execute_action_plan(char_full, qh_plan, "earth", {"earth": 10}, world=world)
            self.assertEqual(out_full["status"], "bag_full_or_stack_cap")
            self.assertEqual(interacted, [])

            # 4) Profession level guard on quest_harvest (ember_eel reqLv 15, char hunter_fisher Lv1)
            eel_plan = ActionPlan(
                kind="quest_harvest", target_map_id="MW-05", quest_id="q_eel",
                entity_id="mw-05-ember_eel-1", entity_pos={"x": 5, "y": 5}, adjacent=True,
                resource_id="ember_eel", reason="Gather ember_eel",
            )
            char_mw05 = self._char(map_id="MW-05")
            out_lv = bot._execute_action_plan(char_mw05, eel_plan, "earth", {"earth": 10}, world={"adventureEntities": []})
            self.assertEqual(out_lv["status"], "profession_level_required")

    def test_achievement_claim_ready_409_hydrated_and_safe_logging(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._char()
            char["achievementProgress"] = [
                ["level_5", "ready", 5, 5],
                ["first_craft", "ready", 1, 1],
                ["level_10", "locked", 7, 10],
            ]
            # Also include a hydrated dict (one duplicate ready + one distinct ready)
            char["achievements"] = [
                {"id": "first_craft", "status": "ready"},
                {"id": "profession_5", "status": "ready"},
            ]
            calls = []

            def fake_claim(cid, aid):
                calls.append(aid)
                if aid == "first_craft":
                    raise ApiHttpError(409, "POST", f"/v1/characters/{cid}/achievements/claim", "Already claimed", code="ALREADY_CLAIMED")
                return {"character": {"id": cid, "secretLeakCheck": "DO_NOT_DUMP_RAW_DICT"}, "rewards": {"gold": 25, "xp": 0}}

            bot.client.claim_achievement = fake_claim
            claimed = bot._claim_ready_achievements("char-1", char)
            self.assertEqual(calls, ["level_5", "first_craft", "profession_5"])
            self.assertEqual(claimed, ["level_5", "profession_5"])
            self.assertEqual(bot.state.data["achievements_claimed"], 2)

            log_text = (Path(td) / "logs" / "bot_events.jsonl").read_text(encoding="utf-8")
            self.assertIn("achievement_claimed", log_text)
            self.assertIn("achievement_already_claimed", log_text)
            self.assertNotIn("DO_NOT_DUMP_RAW_DICT", log_text)


class TestPhase1DCraftArbitrage(unittest.TestCase):
    """Phase 1D: profitable-only crafting, fee caps, stock caps, multi-step cost."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def _make_bot(self, td_path: Path) -> DawnGlassBot:
        from bot.bot import DawnGlassBot as _Bot
        from bot.config import BotConfig as _Cfg, ScheduleConfig as _Sched
        td_path.mkdir(parents=True, exist_ok=True)
        sec = td_path / "account.json"
        sec.write_text(json.dumps({
            "email": "phase1d@example.com",
            "password": "AuditPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5DdD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = _Cfg(
            secrets_path=sec,
            session_path=td_path / "session.json",
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=_Sched(
                active_start_hour=0, active_end_hour=24,
                action_delay_min_s=0.0, action_delay_max_s=0.0,
                micro_pause_prob=0.0, random_side_action_prob=0.0, skip_tick_prob=0.0,
            ),
        )
        bot = _Bot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        return bot

    def _char(self, inv: list, gold: int = 200) -> dict:
        return {
            "id": "char-1", "name": "TestRunner", "classId": "farstrider", "level": 5,
            "xp": 0, "gold": gold, "hp": 143, "maxHp": 143, "energy": 1000,
            "currentMapId": "LW-H0", "position": {"x": 10, "y": 10}, "inventory": inv,
            "professions": [{"id": p, "level": 5, "xp": 0, "xpNext": 55} for p in ("woodworker", "miner", "hunter_fisher", "forgecrafter")],
            "attributes": {"earth": 10}, "derivedStats": {"maxHp": 143},
            "questProgress": [], "achievementProgress": [],
        }

    def _prices(self, table: dict) -> dict:
        return {k: {"lowest": low, "week": wk, "volume": vol, "month": wk} for k, (low, wk, vol) in table.items()}

    def test_craft_arbitrage_skips_unprofitable_or_illiquid_recipe(self) -> None:
        recipe = self.catalog.recipes["silverfin_chowder"]
        char = self._char([])
        inv = {"silverfin": 20, "dewcap_milk": 10}
        policy = EconomyPolicy()
        # output sells at 5g/unit; materials cost 12g per chowder -> loss
        prices_tbl = self._prices({"silverfin_chowder": (5, 5, 3), "silverfin": (4, 4, 5), "dewcap_milk": (4, 4, 5)})
        cand = craft_rules.evaluate_arbitrage(
            recipe, char, inv, {}, self.catalog, self.engine, policy,
            lambda did: prices_tbl.get(did),
        )
        self.assertIsNone(cand)
        # illiquid output (both lowest & week null) -> refuse even if price would be great
        prices_tbl2 = self._prices({"silverfin_chowder": (None, None, 0), "silverfin": (1, 1, 5), "dewcap_milk": (1, 1, 5)})
        cand2 = craft_rules.evaluate_arbitrage(
            recipe, char, inv, {}, self.catalog, self.engine, policy,
            lambda did: prices_tbl2.get(did),
        )
        self.assertIsNone(cand2)

    def test_craft_arbitrage_executes_profitable_meal_batch_10_at_hut(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.economy.craft_allow_self_supply = False  # isolate profit path
            inv = [
                {"id": "sf", "definitionId": "silverfin", "quantity": 20, "equipped": False},
                {"id": "dm", "definitionId": "dewcap_milk", "quantity": 10, "equipped": False},
            ]
            char = self._char(inv)
            calls = {"craft": [], "move": []}
            price_tbl = self._prices({
                "silverfin_chowder": (12, 12, 5),
                "silverfin": (2, 2, 5),
                "dewcap_milk": (1, 1, 5),
            })
            bot.client.get_character = lambda cid: char
            bot.client.market_listings = lambda cid: []
            bot.client.market_prices = lambda cid, did: price_tbl.get(did, {"lowest": None, "week": None, "volume": 0})
            bot.client.move_to_position = lambda cid, pos, **kw: calls["move"].append(dict(pos)) or {}
            bot.client.craft_recipe = lambda cid, rid, ws, quantity=1: calls["craft"].append((cid, rid, ws, quantity)) or {"result": "Silverfin Chowder"}
            res = bot._craft_arbitrage_at_hub(char, "earth")
            self.assertEqual(res["executed"], 1)
            self.assertEqual(calls["craft"], [("char-1", "silverfin_chowder", "hunter-fisher-workshop", 10)])
            self.assertIn({"x": 6, "y": 14}, calls["move"])
            rec = res["executed_recipes"][0]
            self.assertEqual(rec["expected_sell"], 120)
            # material opportunity cost = 20*2 + 10*1 = 50; market fee 1% = 2 -> net 68
            self.assertEqual(rec["material_cost"], 50)
            self.assertEqual(rec["net_profit"], 68)
            self.assertGreaterEqual(rec["margin"], 0.15)
            self.assertEqual(int(bot.market_state.data.get("crafts_completed_count", 0)), 1)
            self.assertEqual(int(bot.market_state.data.get("crafts_estimated_profit_gold", 0)), 68)

    def test_craft_dungeon_key_respects_gold_fee_cap_and_quantity_1(self) -> None:
        recipe = self.catalog.recipes["rootglass_burrow_key"]
        self.assertEqual(int(recipe.get("goldCost") or 0), 25)
        # populate every ingredient directly so the recipe is craftable
        inv: dict[str, int] = {}
        items = []
        for idx, ing in enumerate(recipe["ingredients"]):
            q = int(ing["quantity"])
            inv[ing["itemId"]] = q
            items.append({"id": f"i-{idx}", "definitionId": ing["itemId"], "quantity": q, "equipped": False})
        char = self._char(items)
        # rootglass_burrow_key requires Forgecrafter Lv10
        for p in char["professions"]:
            if p["id"] == "forgecrafter":
                p["level"] = 20
        price_tbl = self._prices({"rootglass_burrow_key": (400, 400, 3)})
        for ing in recipe["ingredients"]:
            price_tbl[ing["itemId"]] = {"lowest": 1, "week": 1, "volume": 5, "month": 1}
        policy = EconomyPolicy()
        cand = craft_rules.evaluate_arbitrage(
            recipe, char, inv, {}, self.catalog, self.engine, policy,
            lambda did: price_tbl.get(did),
        )
        self.assertIsNotNone(cand)
        self.assertEqual(cand["quantity"], 1)  # non-consumable always quantity=1
        self.assertEqual(cand["craft_fee"], 25)
        ok, why = craft_rules.can_pay_craft_fee(70, 25, 0, policy)
        self.assertFalse(ok)
        self.assertEqual(why, "gold_below_keep_pocket")  # 70-25 < 60
        ok2, why2 = craft_rules.can_pay_craft_fee(300, 25, 110, policy)
        self.assertFalse(ok2)
        self.assertEqual(why2, "session_gold_fee_cap")  # 110+25 > 120
        ok3, _ = craft_rules.can_pay_craft_fee(300, 25, 0, policy)
        self.assertTrue(ok3)

    def test_craft_stock_cap_prevents_overproduction_when_unsold(self) -> None:
        recipe = self.catalog.recipes["silverfin_chowder"]
        char = self._char([])
        inv = {"silverfin": 20, "dewcap_milk": 10}
        price_tbl = self._prices({"silverfin_chowder": (12, 12, 5), "silverfin": (2, 2, 5), "dewcap_milk": (1, 1, 5)})
        policy = EconomyPolicy()
        # 20 already listed on market -> at cap 20 -> no craft
        cand = craft_rules.evaluate_arbitrage(
            recipe, char, inv, {"silverfin_chowder": 20}, self.catalog, self.engine, policy,
            lambda did: price_tbl.get(did),
        )
        self.assertIsNone(cand)
        # 20 already in inventory -> no craft
        inv20 = dict(inv)
        inv20["silverfin_chowder"] = 20
        char20 = self._char([{"id": "sc", "definitionId": "silverfin_chowder", "quantity": 20, "equipped": False}])
        cand2 = craft_rules.evaluate_arbitrage(
            recipe, char20, inv20, {}, self.catalog, self.engine, policy,
            lambda did: price_tbl.get(did),
        )
        self.assertIsNone(cand2)
        # 0 stock -> candidate exists
        cand3 = craft_rules.evaluate_arbitrage(
            recipe, char, inv, {}, self.catalog, self.engine, policy,
            lambda did: price_tbl.get(did),
        )
        self.assertIsNotNone(cand3)

    def test_multi_step_intermediate_cost_calculation(self) -> None:
        # reinforced_oak_frame = 3 oak_plank + 1 moss_fibre; oak_plank = 5 oak_log
        # oak_log=2g, moss_fibre=1g => reinforced raw cost = 3*(5*2)+1 = 31g
        prices_tbl = self._prices({"oak_log": (2, 2, 5), "moss_fibre": (1, 1, 5)})
        val = craft_rules.effective_unit_value(
            "reinforced_oak_frame", self.catalog,
            lambda did: prices_tbl.get(did), lambda did: 1.0,
        )
        self.assertAlmostEqual(val, 31.0, places=2)
        # intermediate market price cheaper than raw -> use market price (20)
        prices_tbl["reinforced_oak_frame"] = {"lowest": 20, "week": 20, "volume": 5, "month": 20}
        val2 = craft_rules.effective_unit_value(
            "reinforced_oak_frame", self.catalog,
            lambda did: prices_tbl.get(did), lambda did: 1.0,
        )
        self.assertAlmostEqual(val2, 20.0, places=2)

    def test_result_quantity_gt_1_rivets_zero_price_and_liquid_opportunity_cost(self) -> None:
        # 1) resultQuantity > 1 (simple_iron_rivets yields 4 per craft; non-consumable -> quantity=1)
        rivets = self.catalog.recipes["simple_iron_rivets"]
        self.assertEqual(int(rivets.get("resultQuantity") or 1), 4)
        char = self._char([])
        inv = {"iron_ingot": 5}
        policy = EconomyPolicy()
        # 1 iron_ingot = 10g; 4 rivets @ 5g each = 20g sell; fee 1g -> cost 11g, net 9g (margin 81.8%)
        ptbl = self._prices({"simple_iron_rivets": (5, 5, 4), "iron_ingot": (10, 10, 5)})
        cand = craft_rules.evaluate_arbitrage(
            rivets, char, inv, {}, self.catalog, self.engine, policy, lambda d: ptbl.get(d),
        )
        self.assertIsNotNone(cand)
        self.assertEqual(cand["quantity"], 1)
        self.assertEqual(cand["result_quantity"], 4)
        self.assertEqual(cand["expected_sell"], 20)
        self.assertEqual(cand["material_cost"], 10)
        self.assertEqual(cand["net_profit"], 9)

        # 2) Zero / negative prices are ignored (cannot make ingredient free or illiquid output liquid)
        self.assertFalse(craft_rules.is_liquid({"lowest": 0, "week": None, "volume": 5}))
        self.assertIsNone(craft_rules.market_unit_price({"lowest": 0, "week": -2, "volume": 5}))
        ptbl_zero = {"oak_log": {"lowest": 0, "week": None, "volume": 5}}
        # Falls back to conservative unit_min_price (4.0 at lvl 5), NOT 0.0
        val_zero = craft_rules.effective_unit_value(
            "oak_log", self.catalog, lambda d: ptbl_zero.get(d), lambda d: 4.0,
        )
        self.assertEqual(val_zero, 4.0)

        # 3) Liquid intermediate higher than raw cost: opportunity cost = liquid market price (50g), not raw (31g)
        ptbl_opp = self._prices({
            "oak_log": (2, 2, 5), "moss_fibre": (1, 1, 5),
            "reinforced_oak_frame": (50, 50, 5),
        })
        self.assertAlmostEqual(
            craft_rules.effective_unit_value(
                "reinforced_oak_frame", self.catalog, lambda d: ptbl_opp.get(d), lambda d: 1.0,
            ),
            50.0,
            places=2,
        )
        # Illiquid crazy ask (500g, week=None, vol=0) falls back to recursive raw cost (31g)
        ptbl_opp["reinforced_oak_frame"] = {"lowest": 500, "week": None, "volume": 0}
        self.assertAlmostEqual(
            craft_rules.effective_unit_value(
                "reinforced_oak_frame", self.catalog, lambda d: ptbl_opp.get(d), lambda d: 1.0,
            ),
            31.0,
            places=2,
        )

        # 4) Plan 4.5 guardrail: Dungeon Key rejected when 24h volume == 0 even if week price exists
        key_rec = self.catalog.recipes["rootglass_burrow_key"]
        key_inv = {ing["itemId"]: int(ing["quantity"]) for ing in key_rec["ingredients"]}
        char_fc = self._char([])
        for p in char_fc["professions"]:
            if p["id"] == "forgecrafter":
                p["level"] = 20
        ptbl_key0 = self._prices({"rootglass_burrow_key": (400, 400, 0)})
        for ing in key_rec["ingredients"]:
            ptbl_key0[ing["itemId"]] = {"lowest": 1, "week": 1, "volume": 5}
        self.assertIsNone(
            craft_rules.evaluate_arbitrage(
                key_rec, char_fc, key_inv, {}, self.catalog, self.engine, policy, lambda d: ptbl_key0.get(d),
            )
        )

    def test_craft_fee_cap_and_bank_refresh_gold_guard(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.economy.enable_market_selling = False
            bot.config.economy.craft_allow_self_supply = False
            key_rec = self.catalog.recipes["rootglass_burrow_key"]
            items = [
                {"id": f"k-{idx}", "definitionId": ing["itemId"], "quantity": int(ing["quantity"]) * 2, "equipped": False}
                for idx, ing in enumerate(key_rec["ingredients"])
            ]
            # Start with 260g (>= 150 + 60) -> Bank deposits 200g leaving 60g pocket gold.
            # Without post-bank refresh, step (d) would see stale 260g and spend 25g fee dropping gold to 35g < 60g!
            state = {"char": self._char(items, gold=260)}
            for p in state["char"]["professions"]:
                if p["id"] == "forgecrafter":
                    p["level"] = 20
            price_tbl = self._prices({"rootglass_burrow_key": (400, 400, 3)})
            for ing in key_rec["ingredients"]:
                price_tbl[ing["itemId"]] = {"lowest": 1, "week": 1, "volume": 5}
            craft_calls = []

            def fake_bank_gold(cid, direction, amount):
                state["char"]["gold"] -= int(amount)
                return {"bankGold": int(amount)}

            bot.client.get_character = lambda cid: dict(state["char"])
            bot.client.move_to_position = lambda cid, pos, **kw: {}
            bot.client.bank_gold = fake_bank_gold
            bot.client.market_listings = lambda cid: []
            bot.client.market_prices = lambda cid, did: price_tbl.get(did, {"lowest": None, "week": None, "volume": 0})
            bot.client.craft_recipe = lambda cid, rid, ws, quantity=1: craft_calls.append((rid, ws, quantity)) or {"result": "Key"}

            hub_res = bot._town_hub_routine(dict(state["char"]), "earth", proactive_trip=False)
            self.assertIn("bank", hub_res["tended"])
            self.assertNotIn("craft", hub_res["tended"])
            self.assertEqual(craft_calls, [])
            self.assertEqual(state["char"]["gold"], 60)

            # Now give 200g pocket gold + prior persisted session spent = 999 (from old process)
            # Instance session spent starts at 0, cap 120 -> 25g key succeeds, market_state shows session=25, total+=25
            state["char"]["gold"] = 200
            bot.market_state.update(craft_session_gold_spent=999, crafts_total_gold_fee_spent=50)
            cres = bot._craft_arbitrage_at_hub(dict(state["char"]), "earth")
            self.assertEqual(cres["executed"], 1)
            self.assertEqual(craft_calls, [("rootglass_burrow_key", "forgecrafter-workshop", 1)])
            self.assertEqual(bot._craft_session_gold_spent, 25)
            self.assertEqual(int(bot.market_state.data["craft_session_gold_spent"]), 25)
            self.assertEqual(int(bot.market_state.data["crafts_total_gold_fee_spent"]), 75)

            # Session cap check: if spent=100, 100+25=125 > 120 -> blocked
            bot._craft_session_gold_spent = 100
            cres2 = bot._craft_arbitrage_at_hub(dict(state["char"]), "earth")
            self.assertEqual(cres2["executed"], 0)
            self.assertTrue(any(s["reason"] == "session_gold_fee_cap" for s in cres2["skipped"]))

    def test_craft_indoor_fallback_skip_backoff_and_market_return_to_hub(self) -> None:
        from bot.client import ApiHttpError
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.economy.craft_allow_self_supply = False
            inv = [
                {"id": "sf", "definitionId": "silverfin", "quantity": 20, "equipped": False},
                {"id": "dm", "definitionId": "dewcap_milk", "quantity": 10, "equipped": False},
            ]
            state = {"char": self._char(inv, gold=150)}
            price_tbl = self._prices({
                "silverfin_chowder": (12, 12, 5), "silverfin": (2, 2, 5), "dewcap_milk": (1, 1, 5),
            })
            travels = []
            craft_attempts = []
            market_maps = []

            def fake_travel(cid, src, dst, cat, **kw):
                travels.append((src, dst))
                state["char"]["currentMapId"] = dst
                return []

            def fake_craft_fail_both(cid, rid, ws, quantity=1):
                craft_attempts.append((state["char"]["currentMapId"], rid, ws, quantity))
                raise ApiHttpError(422, "POST", f"/v1/characters/{cid}/craft", '{"code":"WORKSHOP_REQUIRED"}', code="WORKSHOP_REQUIRED")

            bot.client.get_character = lambda cid: dict(state["char"])
            bot.client.travel_to_map = fake_travel
            bot.client.move_to_position = lambda cid, pos, **kw: {}
            bot.client.market_listings = lambda cid: []
            bot.client.market_prices = lambda cid, did: price_tbl.get(did, {"lowest": None, "week": None, "volume": 0})
            bot.client.craft_recipe = fake_craft_fail_both
            bot._market_sync_and_sell = lambda ch, elem: market_maps.append(ch.get("currentMapId")) or {"ok": True}

            # 1) Outdoor fails 422 WORKSHOP_REQUIRED -> travels to DG-HUT -> indoor ALSO fails -> executed=0
            #    MUST set craft_skip_until AND _town_hub_routine MUST refresh char & travel back DG-HUT -> LW-H0 before Market!
            hub_res = bot._town_hub_routine(dict(state["char"]), "earth", proactive_trip=False)
            self.assertEqual(craft_attempts, [
                ("LW-H0", "silverfin_chowder", "hunter-fisher-workshop", 10),
                ("DG-HUT", "silverfin_chowder", "hunter-fisher-workshop", 10),
            ])
            self.assertIn(("LW-H0", "DG-HUT"), travels)
            self.assertIn(("DG-HUT", "LW-H0"), travels)
            self.assertEqual(market_maps, ["LW-H0"])
            self.assertIn("market", hub_res["tended"])
            skip_map = bot.market_state.data.get("craft_skip_until") or {}
            self.assertGreater(int(skip_map.get("silverfin_chowder") or 0), int(time.time()))

            # 2) While skip backoff is active, EVEN self-supply is blocked (no retry loop)
            bot.config.economy.craft_allow_self_supply = True
            craft_attempts.clear()
            cres_skip = bot._craft_arbitrage_at_hub(dict(state["char"]), "earth")
            self.assertEqual(cres_skip["executed"], 0)
            self.assertEqual(craft_attempts, [])

            # 3) Clear backoff: outdoor fails 422 WORKSHOP_REQUIRED -> indoor DG-HUT SUCCEEDS on 1 retry
            bot.market_state.update(craft_skip_until={})
            bot.config.economy.craft_allow_self_supply = False
            calls_ok = []

            def fake_craft_indoor_ok(cid, rid, ws, quantity=1):
                calls_ok.append((state["char"]["currentMapId"], rid, ws, quantity))
                if state["char"]["currentMapId"] == "LW-H0":
                    raise ApiHttpError(422, "POST", f"/v1/characters/{cid}/craft", '{"code":"WORKSHOP_REQUIRED"}', code="WORKSHOP_REQUIRED")
                return {"result": "Silverfin Chowder"}

            bot.client.craft_recipe = fake_craft_indoor_ok
            travels.clear()
            market_maps.clear()
            hub_res2 = bot._town_hub_routine(dict(state["char"]), "earth", proactive_trip=False)
            self.assertEqual(calls_ok, [
                ("LW-H0", "silverfin_chowder", "hunter-fisher-workshop", 10),
                ("DG-HUT", "silverfin_chowder", "hunter-fisher-workshop", 10),
            ])
            self.assertIn("craft", hub_res2["tended"])
            self.assertEqual(market_maps, ["LW-H0"])

    def test_self_supply_precedence_no_duplicate_and_quest_ingredient_protection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.economy.craft_allow_self_supply = True
            bot.config.economy.craft_max_recipes_per_town_trip = 2
            # Enough mats for 20 silverfin_chowder + 1 iron_ingot (active quest village_iron reserves iron_ore!)
            inv = [
                {"id": "sf", "definitionId": "silverfin", "quantity": 40, "equipped": False},
                {"id": "dm", "definitionId": "dewcap_milk", "quantity": 20, "equipped": False},
                {"id": "sb", "definitionId": "silverfin_broth", "quantity": 5, "equipped": False},
                {"id": "io", "definitionId": "iron_ore", "quantity": 10, "equipped": False},
                {"id": "mf", "definitionId": "moss_fibre", "quantity": 8, "equipped": False},
            ]
            char = self._char(inv, gold=200)
            char["questProgress"] = [["village_iron", "active", [0]]]  # reserves iron_ingot & iron_ore
            price_tbl = self._prices({
                "silverfin_chowder": (12, 12, 5),
                "silverfin": (2, 2, 5),
                "dewcap_milk": (1, 1, 5),
                "iron_ingot": (100, 100, 5),
                "iron_ore": (1, 1, 5),
                "rough_mosscloth": (50, 50, 5),
                "moss_fibre": (1, 1, 5),
            })
            crafted = []
            bot.client.get_character = lambda cid: char
            bot.client.move_to_position = lambda cid, pos, **kw: {}
            bot.client.market_listings = lambda cid: []
            bot.client.market_prices = lambda cid, did: price_tbl.get(did, {"lowest": None, "week": None, "volume": 0})
            bot.client.craft_recipe = lambda cid, rid, ws, quantity=1: crafted.append((rid, quantity)) or {"result": rid}

            res = bot._craft_arbitrage_at_hub(char, "earth")
            # Self-supply silverfin_chowder runs FIRST (not duplicated into a 2nd chowder batch!),
            # iron_ingot is PROTECTED by active quest village_iron, and rough_mosscloth runs 2nd!
            self.assertEqual(res["executed"], 2)
            self.assertEqual(crafted, [("silverfin_chowder", 10), ("rough_mosscloth", 1)])
            self.assertTrue(res["executed_recipes"][0]["self_supply"])
            self.assertFalse(res["executed_recipes"][1]["self_supply"])

    def test_active_listing_stock_filter_price_cache_batch_flush_and_market_handoff(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.economy.craft_allow_self_supply = False
            bot.config.economy.craft_max_price_fetches_per_trip = 2
            # 1) Active listing filter: SOLD listing of 20 does NOT block crafting, ACTIVE listing of 20 DOES
            inv = [
                {"id": "sf", "definitionId": "silverfin", "quantity": 20, "equipped": False},
                {"id": "dm", "definitionId": "dewcap_milk", "quantity": 10, "equipped": False},
                {"id": "sc0", "definitionId": "silverfin_chowder", "quantity": 5, "equipped": False},
            ]
            state = {"char": self._char(inv, gold=150)}
            price_tbl = self._prices({
                "silverfin_chowder": (12, 12, 5), "silverfin": (2, 2, 5), "dewcap_milk": (1, 1, 5),
            })
            # Pre-seed 1 item in price_cache with Phase 1B quote so budget=2 covers remaining 2 misses
            bot.market_state.update(price_cache={
                "dewcap_milk": {
                    "fetched_at": int(time.time()), "lowest": 1, "week": 1, "month": 1, "volume": 5,
                    "quote": {"ok": True, "target_total": 10, "floor_total": 11, "reason": ""},
                }
            })
            state_writes = []
            orig_update = bot.market_state.update

            def counting_update(**kw):
                state_writes.append(sorted(kw.keys()))
                return orig_update(**kw)

            bot.market_state.update = counting_update
            bot.client.get_character = lambda cid: dict(state["char"])
            bot.client.move_to_position = lambda cid, pos, **kw: {}
            # First test: listings API fails -> fallback to local listing_meta (20 chowder) blocks overproduction!
            bot.market_state.data["listing_meta"] = {"L1": {"def_id": "silverfin_chowder", "qty": 20}}
            bot.client.market_listings = lambda cid: (_ for _ in ()).throw(RuntimeError("api down"))
            bot.client.market_prices = lambda cid, did: price_tbl.get(did, {"lowest": None, "week": None, "volume": 0})
            res_fb = bot._craft_arbitrage_at_hub(dict(state["char"]), "earth")
            self.assertEqual(res_fb["executed"], 0)
            # Only 1 batched disk flush for price_cache (even though silverfin_chowder & silverfin were fetched)
            self.assertLessEqual(len(state_writes), 1)
            # Verify Phase 1B "prices" sub-dict and existing "quote" preserved
            pc = bot.market_state.data["price_cache"]
            self.assertIn("prices", pc["silverfin_chowder"])
            self.assertEqual(pc["dewcap_milk"]["quote"]["target_total"], 10)

            # 2) SOLD listing does NOT count toward stock cap; newly crafted 10 chowder (total 15 = 5 reserve + 10 lot)
            #    is IMMEDIATELY picked up and listed by step (e) _market_sync_and_sell in _town_hub_routine!
            bot.market_state.data["listing_meta"] = {}
            listed_calls = []

            def fake_craft_adds_chowder(cid, rid, ws, quantity=1):
                for it in state["char"]["inventory"]:
                    if it["definitionId"] == "silverfin_chowder":
                        it["quantity"] += quantity
                    elif it["definitionId"] == "silverfin":
                        it["quantity"] -= 2 * quantity
                    elif it["definitionId"] == "dewcap_milk":
                        it["quantity"] -= quantity
                return {"result": "Silverfin Chowder"}

            bot.client.market_listings = lambda cid: [
                {"id": "old-sold", "status": "SOLD", "quantity": 20, "item": {"definitionId": "silverfin_chowder"}},
            ]
            bot.client.craft_recipe = fake_craft_adds_chowder
            bot.client.market_events = lambda cid: []
            bot.client.market_recoveries = lambda cid: []
            bot.client.market_definition = lambda cid, did: {
                "catalog": [{"definitionId": did, "offers": [{"quantity": 10, "totalPrice": 120, "listing": {"id": "o1", "status": "ACTIVE", "quantity": 10, "totalPrice": 120}}]}],
                "equipment": [],
            }
            bot.client.market_create_listing = lambda cid, iid, qty, total: listed_calls.append((iid, qty, total)) or {"id": "new-L1"}
            bot.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}

            hub_res = bot._town_hub_routine(dict(state["char"]), "earth", proactive_trip=False)
            self.assertIn("craft", hub_res["tended"])
            self.assertIn("market", hub_res["tended"])
            self.assertEqual(listed_calls, [("sc0", 10, 115)])


class TestPhase1EAltPipeline(unittest.TestCase):
    """Phase 1E: gated alt creation, 5-char cap, delete block, session ratio, per-char state, bank sweep."""

    def _make_bot(self, td_path: Path) -> DawnGlassBot:
        from bot.bot import DawnGlassBot as _Bot
        from bot.config import BotConfig as _Cfg, ScheduleConfig as _Sched
        td_path.mkdir(parents=True, exist_ok=True)
        sec = td_path / "account.json"
        sec.write_text(json.dumps({
            "email": "phase1e@example.com",
            "password": "AuditPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5DdD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = _Cfg(
            secrets_path=sec,
            session_path=td_path / "session.json",
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=_Sched(
                active_start_hour=0, active_end_hour=24,
                action_delay_min_s=0.0, action_delay_max_s=0.0,
                micro_pause_prob=0.0, random_side_action_prob=0.0, skip_tick_prob=0.0,
            ),
        )
        bot = _Bot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        return bot

    def _char(self, cid: str = "main1", level: int = 16, inv: list | None = None,
              gold: int = 200, map_id: str = "LW-H0") -> dict:
        return {
            "id": cid, "name": "Runner" if cid == "main1" else cid, "classId": "farstrider",
            "level": level, "xp": 0, "gold": gold, "hp": 143, "maxHp": 143, "energy": 1000,
            "currentMapId": map_id, "position": {"x": 10, "y": 10},
            "inventory": inv if inv is not None else [],
            "professions": [{"id": p, "level": 5} for p in ("woodworker", "miner", "hunter_fisher", "forgecrafter")],
            "attributes": {"earth": 10}, "derivedStats": {"maxHp": 143},
            "questProgress": [], "achievementProgress": [],
        }

    def test_alt_pipeline_locked_until_main_reaches_unlock_level(self) -> None:
        policy = EconomyPolicy()
        main = {"id": "m1", "name": "HeroMain", "level": 5, "classId": "farstrider"}
        dec = alt_rules.select_character([main], "m1", {}, policy, 2_000_000_000, "2026-12-28")
        self.assertEqual(dec["action"], "main")
        self.assertEqual(dec["reason"], "main_below_unlock_level")
        # at unlock level the pipeline can act
        main15 = dict(main, level=15)
        dec2 = alt_rules.select_character([main15], "m1", {}, policy, 2_000_000_000, "2026-12-28")
        self.assertEqual(dec2["action"], "create_alt")
        self.assertEqual(dec2["name"], "AltOne")

    def test_alt_creation_rate_limit_and_5_char_cap(self) -> None:
        policy_legacy = EconomyPolicy(alt_rotate_capped_alts=False)
        policy = EconomyPolicy()
        now = 2_000_000_000
        chars = [{"id": "m1", "name": "HeroMain", "level": 16, "classId": "farstrider"}]
        # no alts yet -> allowed to create one
        dec = alt_rules.select_character(chars, "m1", {}, policy, now, "2026-12-28")
        self.assertEqual(dec["action"], "create_alt")
        # created 1h ago -> rate limited (<24h): legacy returns main; V3.3 default rotates existing Lv12 alt (never creates!)
        state = {"alt_character_ids": ["a1"], "last_alt_created_at": now - 3600}
        chars2 = chars + [{"id": "a1", "name": "AltOne", "level": 12, "classId": "farstrider"}]
        dec2_legacy = alt_rules.select_character(chars2, "m1", state, policy_legacy, now, "2026-12-28")
        self.assertEqual(dec2_legacy["action"], "main")
        self.assertEqual(dec2_legacy["reason"], "alt_creation_rate_limited")
        dec2 = alt_rules.select_character(chars2, "m1", state, policy, now, "2026-12-28")
        self.assertEqual(dec2["action"], "alt")
        self.assertEqual(dec2["char"]["id"], "a1")
        self.assertEqual(dec2["reason"], "rotate_alt_lru")
        # explicit: incomplete alt exists -> it is selected regardless of rate limit
        chars3 = chars + [{"id": "a1", "name": "AltOne", "level": 5, "classId": "farstrider"}]
        dec3 = alt_rules.select_character(chars3, "m1", state, policy, now, "2026-12-28")
        self.assertEqual(dec3["action"], "alt")
        self.assertEqual(dec3["char"]["id"], "a1")
        # 5 characters total (all alts at cap level) -> cannot create more (legacy returns main; V3.3 rotates LRU alt)
        chars5 = chars + [{"id": f"a{i}", "name": f"Alt{i}", "level": 12, "classId": "farstrider"} for i in range(1, 5)]
        state5 = {"alt_character_ids": ["a1", "a2", "a3", "a4"], "last_alt_created_at": now - 90_000}
        dec5_legacy = alt_rules.select_character(chars5, "m1", state5, policy_legacy, now, "2026-12-28")
        self.assertEqual(dec5_legacy["action"], "main")
        self.assertEqual(dec5_legacy["reason"], "max_characters_reached")
        dec5 = alt_rules.select_character(chars5, "m1", state5, policy, now, "2026-12-28")
        self.assertEqual(dec5["action"], "alt")
        self.assertEqual(dec5["reason"], "rotate_alt_lru")

    def test_character_delete_hard_blocked(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            with self.assertRaises(PermissionError):
                bot.client.api_request("/v1/characters/abc-123", method="DELETE")
            with self.assertRaises(PermissionError):
                bot.client.api_request("/v1/characters/abc-123/", method="delete")
            # other methods remain reachable at guard level (not blocked by delete guard)
            bot.client._assert_path_allowed("/v1/characters/abc-123")

    def test_session_rotation_respects_ratio_and_per_char_state_isolation(self) -> None:
        policy = EconomyPolicy()
        now = 2_000_000_000
        today = "2026-12-28"
        chars = [
            {"id": "m1", "name": "HeroMain", "level": 16, "classId": "farstrider"},
            {"id": "a1", "name": "AltOne", "level": 5, "classId": "farstrider"},
        ]
        # alt ratio already 30% (3/10) -> back to main
        state = {"alt_character_ids": ["a1"], "daily_sessions_by_char": {today: {"m1": 7, "a1": 3}}}
        dec = alt_rules.select_character(chars, "m1", state, policy, now, today)
        self.assertEqual(dec["action"], "main")
        self.assertEqual(dec["reason"], "alt_session_ratio_reached")
        # alt ratio 10% -> alt selected
        state2 = {"alt_character_ids": ["a1"], "daily_sessions_by_char": {today: {"m1": 9, "a1": 1}}}
        dec2 = alt_rules.select_character(chars, "m1", state2, policy, now, today)
        self.assertEqual(dec2["action"], "alt")

        # Per-character state isolation: consecutive_losses/battles_won do not leak between chars
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot._activate_character("m1", chars[0])
            bot.state.update(consecutive_losses=2, battles_won=7)
            bot._activate_character("a1", chars[1])
            self.assertEqual(int(bot.state.data.get("consecutive_losses", 0)), 0)
            self.assertEqual(int(bot.state.data.get("battles_won", 0)), 0)
            bot.state.update(consecutive_losses=1, battles_won=3)
            bot._activate_character("m1", chars[0])
            self.assertEqual(int(bot.state.data.get("consecutive_losses", 0)), 2)
            self.assertEqual(int(bot.state.data.get("battles_won", 0)), 7)
            bot._activate_character("a1", chars[1])
            self.assertEqual(int(bot.state.data.get("consecutive_losses", 0)), 1)
            self.assertEqual(int(bot.state.data.get("battles_won", 0)), 3)

    def test_alt_sweeps_gold_to_shared_bank_and_respects_bank_slot_reserve(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.economy.enable_craft_arbitrage = False
            bot.config.economy.enable_market_selling = False
            bot.account_state.update(main_character_id="main1", alt_character_ids=["char-1"])
            inv = [
                {"id": "eq", "definitionId": "bentwood_tool", "slot": "weapon", "equipped": True, "quantity": 1},
                {"id": "card1", "definitionId": "broodmother_vitralis_card", "quantity": 1, "equipped": False},
                {"id": "key1", "definitionId": "amberheart_vault_key", "quantity": 1, "equipped": False},
                {"id": "rare1", "definitionId": "glasswing_charm", "slot": "amulet", "rarity": "rare",
                 "cardSlots": 2, "equipped": False, "quantity": 1},
                {"id": "dust1", "definitionId": "memory_dust", "quantity": 50, "equipped": False},
            ]
            char = self._char(cid="char-1", level=5, inv=inv, gold=200)
            calls = {"gold": [], "moves": []}
            bot.client.get_character = lambda cid: char
            bot.client.move_to_position = lambda cid, pos, **kw: {}
            bot.client.bank_gold = lambda cid, direction, amount: calls["gold"].append((direction, amount)) or {"bankGold": amount}
            bot.client.get_bank = lambda cid: {"capacity": 20, "items": [{"id": f"b{i}"} for i in range(10)], "gold": 100}
            bot.client.bank_move_item = lambda cid, item_id, direction, qty=1: calls["moves"].append((item_id, direction, qty)) or {}
            res = bot._town_hub_routine(char, "earth", proactive_trip=False)
            self.assertIn("bank", res["tended"])
            self.assertIn("bank_items", res["tended"])
            self.assertEqual(calls["gold"], [("deposit", 160)])  # alt keeps 40 pocket
            # V2.1c: dungeon keys (amberheart_vault_key) are never banked -> 3 moves (card1, rare1, dust1)
            self.assertEqual(len(calls["moves"]), 3)
            self.assertNotIn("key1", [m[0] for m in calls["moves"]])
            self.assertIn(("dust1", "deposit", 50), calls["moves"])

            # Bank with only 4 free slots (< reserve 5) -> no item deposits, gold still sweeps
            calls2 = {"gold": [], "moves": []}
            Path(td, "b").mkdir(parents=True, exist_ok=True)
            bot2 = self._make_bot(Path(td) / "b")
            bot2.config.economy.enable_craft_arbitrage = False
            bot2.config.economy.enable_market_selling = False
            bot2.account_state.update(main_character_id="main1", alt_character_ids=["char-1"])
            bot2.client.get_character = lambda cid: char
            bot2.client.get_bank = lambda cid: {"capacity": 20, "items": [{"id": f"b{i}"} for i in range(16)], "gold": 100}
            bot2.client.bank_move_item = lambda cid, iid, direction, qty=1: calls2["moves"].append((iid, direction, qty)) or {}
            bot2.client.bank_gold = lambda cid, direction, amount: calls2["gold"].append((direction, amount)) or {"bankGold": amount}
            bot2.client.move_to_position = lambda cid, pos, **kw: {}
            res2 = bot2._town_hub_routine(char, "earth", proactive_trip=False)
            self.assertEqual(res2["tended"].count("bank_items"), 0)
            self.assertEqual(calls2["moves"], [])
            self.assertEqual(calls2["gold"], [("deposit", 160)])

    def test_achievement_auto_claim_handles_409_account_wide_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._char(inv=[])
            char["achievementProgress"] = [
                ["first_craft", "ready", 1, 1, None],
                ["level_5", "ready", 5, 5, None],
            ]
            calls = []
            attempts = {"n": 0}

            def claim(cid, aid):
                calls.append(aid)
                attempts["n"] += 1
                if aid == "first_craft":
                    raise ApiHttpError(409, "POST", "/v1/characters/char-1/achievements/claim",
                                       '{"error":{"code":"ALREADY_CLAIMED"}}', code="ALREADY_CLAIMED")
                return {"rewards": {"gold": 25, "xp": 0}}

            bot.client.claim_achievement = claim
            claimed = bot._claim_ready_achievements("char-1", char)
            self.assertEqual(claimed, ["level_5"])
            self.assertEqual(calls, ["first_craft", "level_5"])  # each attempted once, no loop
            self.assertTrue(bool(bot.account_state.data.get("achievements_claimed_account_wide")))
            self.assertEqual(int(bot.state.data.get("achievements_claimed", 0)), 1)

    def test_character_delete_variants_and_bank_move_validation(self) -> None:
        """Audit fix: block case/encoded/slashless DELETE /v1/characters variants & validate bank_move_item."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            blocked = [
                ("/v1/characters", "DELETE"),
                ("/v1/characters/", "DELETE"),
                ("/v1/characters/abc-123", "delete"),
                ("/V1/CHARACTERS/abc-123", "DELETE"),
                ("/v1/%63haracters/abc-123", "DELETE"),
                ("/v1/%2563haracters/abc-123?force=1", "DELETE"),
                ("/v1/foo/../characters/abc-123", "DELETE"),
            ]
            for path, method in blocked:
                with self.assertRaises(PermissionError, msg=f"Failed to block {method} {path}"):
                    bot.client.api_request(path, method=method)
            # Non-DELETE calls remain allowed by guard
            bot.client._assert_path_allowed("/v1/characters", method="GET")
            bot.client._assert_path_allowed("/v1/characters", method="POST")
            # bank_move_item validation
            with self.assertRaises(ValueError):
                bot.client.bank_move_item("c1", "item1", "invalid", 1)
            with self.assertRaises(ValueError):
                bot.client.bank_move_item("c1", "item1", "deposit", 0)
            with self.assertRaises(ValueError):
                bot.client.bank_move_item("c1", "", "deposit", 1)

    def test_alt_bank_sweep_proximity_bound_filter_and_dust_merge_cap(self) -> None:
        """Audit fix: move to dawnglass-bank when gold<50, include rootglass_burrow_key, skip bound/fav, clamp dust 999."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.economy.enable_craft_arbitrage = False
            bot.config.economy.enable_market_selling = False
            bot.account_state.update(main_character_id="main1", alt_character_ids=["alt1"])
            inv = [
                {"id": "rk1", "definitionId": "rootglass_burrow_key", "quantity": 1, "equipped": False},
                {"id": "ik1", "definitionId": "rootglass_initiate_key", "quantity": 1, "equipped": False},  # bound in catalog
                {"id": "fav1", "definitionId": "glasswing_charm", "slot": "amulet", "rarity": "rare",
                 "cardSlots": 2, "favorite": True, "equipped": False, "quantity": 1},
                {"id": "rare2", "definitionId": "glasswing_charm", "slot": "amulet", "rarity": "rare",
                 "cardSlots": 2, "equipped": False, "quantity": 1},
                {"id": "dust1", "definitionId": "memory_dust", "quantity": 100, "equipped": False},
            ]
            # V2.1c: precious_item_ids_for_bank excludes dungeon keys (rk1/ik1) & skips bound/favorite
            cands = alt_rules.precious_item_ids_for_bank({"inventory": inv}, bot.catalog.items)
            self.assertEqual([iid for iid, _ in cands], ["rare2", "dust1"])

            # Alt starts in DG-FORGE with low gold=20 (< 50g so gold sweep does NOT run!)
            # Bank has 15/20 slots used (free == reserve == 5) AND existing 950 memory_dust stack.
            loc = {"map": "DG-FORGE", "pos": {"x": 5, "y": 7}}
            events = []

            def get_char(cid):
                c = self._char(cid=cid, level=6, inv=inv, gold=20, map_id=loc["map"])
                c["position"] = dict(loc["pos"])
                return c

            def travel(cid, src, dst, cat, **kw):
                events.append(("travel", src, dst))
                loc["map"] = dst
                loc["pos"] = {"x": 18, "y": 18}
                return {"character": get_char(cid)}

            def move(cid, pos, **kw):
                events.append(("move", loc["map"], int(pos["x"]), int(pos["y"])))
                loc["pos"] = {"x": int(pos["x"]), "y": int(pos["y"])}
                return {"character": get_char(cid)}

            def get_bank(cid):
                # Enforce live server proximity check!
                if loc["map"] != "LW-H0" or loc["pos"] != {"x": 6, "y": 18}:
                    raise ApiHttpError(422, "GET", f"/v1/bank/{cid}", '{"error":{"code":"BANK_TOO_FAR"}}', code="BANK_TOO_FAR")
                events.append(("get_bank", cid))
                return {
                    "capacity": 20, "gold": 500,
                    "items": [{"id": "bdust", "definitionId": "memory_dust", "quantity": 950}]
                             + [{"id": f"b{i}", "definitionId": "moss_fibre", "quantity": 1} for i in range(14)],
                }

            def move_item(cid, iid, direction, qty=1):
                events.append(("move_item", iid, direction, qty))
                return {}

            bot.client.get_character = get_char
            bot.client.travel_to_map = travel
            bot.client.move_to_position = move
            bot.client.get_bank = get_bank
            bot.client.bank_move_item = move_item

            moved = bot._alt_bank_item_sweep(get_char("alt1"), "alt1", already_at_bank=False)
            # Moved out of DG-FORGE -> LW-H0 -> (6,18) BEFORE get_bank; only dust merged (clamped to 49 = 999-950)
            # because free==5==reserve blocked new-slot items rk1 and rare2!
            self.assertEqual(moved, 1)
            self.assertEqual(events[0], ("travel", "DG-FORGE", "LW-H0"))
            self.assertEqual(events[1], ("move", "LW-H0", 6, 18))
            self.assertEqual(events[2], ("get_bank", "alt1"))
            self.assertEqual(events[3], ("move_item", "dust1", "deposit", 49))
            self.assertEqual(bot.account_state.data.get("bank_gold_snapshot"), 500)

    def test_legacy_migration_path_safety_and_multi_char_market_meta(self) -> None:
        """Audit fix: legacy bot_state migration preserves counters, char_id sanitized, market listing_meta isolated."""
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            (td_path / "state").mkdir(parents=True, exist_ok=True)
            (td_path / "state" / "bot_state.json").write_text(json.dumps({
                "active_character_id": "main1",
                "active_character_name": "HeroMain",
                "battles_won": 26,
                "quests_completed": 8,
                "items_dismantled": 3,
                "smithy_mode": "indoor",
            }), encoding="utf-8")
            bot = self._make_bot(td_path)
            bot._activate_character("main1", {"id": "main1", "name": "HeroMain"})
            # Legacy counters preserved & persisted to state/characters/main1.json
            self.assertEqual(int(bot.state.data["battles_won"]), 26)
            self.assertEqual(int(bot.state.data["quests_completed"]), 8)
            self.assertEqual(bot.state.data["smithy_mode"], "indoor")
            self.assertTrue((td_path / "state" / "characters" / "main1.json").exists())

            # Switching to alt1 resets counters & in-memory caches
            bot._node_cooldown_until["node-1"] = time.time() + 100
            bot._too_far_skip_until["enc-1"] = time.monotonic() + 30
            bot._craft_session_gold_spent = 50
            bot._activate_character("alt1", {"id": "alt1", "name": "AltOne"})
            self.assertEqual(int(bot.state.data["battles_won"]), 0)
            self.assertEqual(bot.state.data["smithy_mode"], "outdoor")
            self.assertEqual(bot._node_cooldown_until, {})
            self.assertEqual(bot._too_far_skip_until, {})
            self.assertEqual(bot._craft_session_gold_spent, 0)

            # Path traversal attempt in char_id stays strictly inside chars_state_dir
            safe_path = bot._char_state_path("../../etc/passwd")
            self.assertEqual(safe_path.parent.resolve(), bot.chars_state_dir.resolve())

            # Multi-char listing_meta: alt1 sync must NOT prune main1's listing metadata
            now = int(time.time())
            bot.market_state.update(listing_meta={
                "main-L1": {"char_id": "main1", "def_id": "moss_fibre", "listed_at": now - 100},
                "alt-stale": {"char_id": "alt1", "def_id": "oak_log", "listed_at": now - 100},
            })
            alt_char = self._char(cid="alt1", level=5, inv=[], gold=100, map_id="LW-H0")
            bot.client.get_character = lambda cid: alt_char
            bot.client.move_to_position = lambda cid, pos, **kw: {}
            bot.client.market_events = lambda cid: []
            bot.client.market_recoveries = lambda cid: []
            bot.client.market_listings = lambda cid: []
            bot.client.market_report = lambda cid, page=0: {"today": 0}
            bot._market_sync_and_sell(alt_char, "earth")
            meta_after = bot.market_state.data.get("listing_meta") or {}
            self.assertIn("main-L1", meta_after)
            self.assertNotIn("alt-stale", meta_after)

    def test_ratio_untracked_alt_name_conflict_409_and_achievement_no_repeat_spam(self) -> None:
        """Audit fix: untracked alt counts in ratio, 0.0 cap blocks, 409 name retries next, 409 achievement skipped next cycle."""
        policy = EconomyPolicy()
        now = 2_000_000_000
        today = "2026-12-28"
        chars = [
            {"id": "m1", "name": "HeroMain", "level": 16, "classId": "farstrider"},
            {"id": "manual-alt", "name": "HandMade", "level": 4, "classId": "farstrider"},
        ]
        # manual-alt NOT in alt_character_ids, yet ran 3/10 sessions -> ratio 0.30 blocks alt
        state_untracked = {"alt_character_ids": [], "daily_sessions_by_char": {today: {"m1": 7, "manual-alt": 3}}}
        dec = alt_rules.select_character(chars, "m1", state_untracked, policy, now, today)
        self.assertEqual(dec["action"], "main")
        self.assertEqual(dec["reason"], "alt_session_ratio_reached")
        # max_ratio == 0.0 blocks even when total_sessions == 0
        p0 = EconomyPolicy(alt_session_ratio=0.0)
        dec0 = alt_rules.select_character(chars, "m1", {}, p0, now, today)
        self.assertEqual(dec0["action"], "main")
        self.assertEqual(dec0["reason"], "alt_session_ratio_reached")

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            m1 = {"id": "m1", "name": "HeroMain", "level": 16, "classId": "farstrider"}
            list_calls = {"n": 0}
            create_names = []

            def fake_list():
                list_calls["n"] += 1
                return [m1]

            def fake_create(name, class_id="farstrider"):
                create_names.append(name)
                if name == "AltOne":
                    raise ApiHttpError(409, "POST", "/v1/characters", '{"error":{"code":"NAME_TAKEN"}}', code="NAME_TAKEN")
                return {"id": "a-new", "name": name, "level": 1, "classId": class_id}

            bot.client.list_characters = fake_list
            bot.client.create_character = fake_create
            chosen = bot.select_character_for_session()
            self.assertEqual(create_names, ["AltOne", "AltTwo"])
            self.assertEqual(chosen["id"], "a-new")
            # _ensure_character uses cached session char directly (no redundant list_characters / no fallback to main!)
            ensured = bot._ensure_character()
            self.assertEqual(ensured["id"], "a-new")
            self.assertEqual(list_calls["n"], 1)

            # Achievement 409 skipped on subsequent cycles for the same char (zero repeat spam)
            bot._activate_character("a-new", chosen)
            char_ach = self._char(cid="a-new", level=5)
            char_ach["achievementProgress"] = [["first_craft", "ready", 1, 1, None]]
            ach_calls = []

            def claim_409(cid, aid):
                ach_calls.append((cid, aid))
                raise ApiHttpError(409, "POST", f"/v1/characters/{cid}/achievements/claim", '{"code":"ALREADY_CLAIMED"}', code="ALREADY_CLAIMED")

            bot.client.claim_achievement = claim_409
            bot._claim_ready_achievements("a-new", char_ach)
            bot._claim_ready_achievements("a-new", char_ach)
            self.assertEqual(ach_calls, [("a-new", "first_craft")])  # probed once, never spammed!

            # Opportunistic _maybe_town_hub in LW-H0 triggers for alt at 60g (alt threshold 50g < main 210g)
            bot.config.economy.enable_market_selling = False
            bot.config.economy.enable_craft_arbitrage = False
            bot._town_hub_routine = lambda ch, elem, proactive_trip=False: {"status": "ok", "tended": ["bank"]}
            alt_60g = self._char(cid="a-new", level=5, gold=60, map_id="LW-H0")
            self.assertIsNotNone(bot._maybe_town_hub(alt_60g, "earth"))


class TestPhase1FDungeonBoss(unittest.TestCase):
    """Phase 1F: dungeon gates, party gating, key recovery, room progression, emergency leave, key ROI."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.rg = cls.catalog.raw["dungeons"]["rootglass"]
        cls.av = cls.catalog.raw["dungeons"]["amberheart"]
        cls.cs = cls.catalog.raw["dungeons"]["crownless"]

    def _make_bot(self, td_path: Path) -> DawnGlassBot:
        from bot.bot import DawnGlassBot as _Bot
        from bot.config import BotConfig as _Cfg, ScheduleConfig as _Sched
        td_path.mkdir(parents=True, exist_ok=True)
        sec = td_path / "account.json"
        sec.write_text(json.dumps({
            "email": "phase1f@example.com",
            "password": "AuditPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5DdD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = _Cfg(
            secrets_path=sec,
            session_path=td_path / "session.json",
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=_Sched(
                active_start_hour=0, active_end_hour=24,
                action_delay_min_s=0.0, action_delay_max_s=0.0,
                micro_pause_prob=0.0, random_side_action_prob=0.0, skip_tick_prob=0.0,
                max_session_minutes=60.0,
            ),
        )
        bot = _Bot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        bot._session_remaining_seconds = lambda: 3600.0  # type: ignore[method-assign]
        return bot

    def _equip(self) -> list:
        return [
            {"id": f"eq{i}", "definitionId": "bentwood_tool", "slot": s, "equipped": True, "quantity": 1}
            for i, s in enumerate(("weapon", "head", "armor", "ring"))
        ]

    def _meals(self, qty: int = 14) -> list:
        return [{"id": "meal-stack", "definitionId": "silverfin_chowder", "quantity": qty, "equipped": False}]

    def _char(self, *, level: int = 15, max_hp: int = 300, hp: int = 300,
              energy: int = 1000, inv: list | None = None, map_id: str = "MW-06",
              quest_progress: list | None = None) -> dict:
        base = self._equip() + self._meals(14)
        return {
            "id": "char-1", "name": "TestRunner", "classId": "farstrider", "level": level,
            "xp": 0, "gold": 100, "hp": hp, "maxHp": max_hp, "energy": energy,
            "currentMapId": map_id, "position": {"x": 12, "y": 12},
            "inventory": inv if inv is not None else base,
            "professions": [{"id": p, "level": 5} for p in ("woodworker", "miner", "hunter_fisher", "forgecrafter")],
            "attributes": {"earth": 10}, "derivedStats": {"maxHp": max_hp},
            "questProgress": quest_progress if quest_progress is not None else [],
            "achievementProgress": [],
        }

    def test_dungeon_gates_block_underlevel_low_energy_or_missing_meals(self) -> None:
        policy = EconomyPolicy()
        # Lv5 blocked (under soloStoryMinLevel 14)
        ok, why = dungeon_rules.dungeon_can_enter(self.rg, self._char(level=5), policy, first_story=True, session_remaining_s=3600)
        self.assertFalse(ok)
        self.assertEqual(why, "level_too_low")
        # Lv15 but energy 200 blocked
        ok2, why2 = dungeon_rules.dungeon_can_enter(self.rg, self._char(level=15, energy=200), policy, first_story=True, session_remaining_s=3600)
        self.assertFalse(ok2)
        self.assertEqual(why2, "energy_too_low")
        # Lv15 but only 2 meals blocked
        c3 = self._char(level=15, inv=self._equip() + self._meals(2))
        ok3, why3 = dungeon_rules.dungeon_can_enter(self.rg, c3, policy, first_story=True, session_remaining_s=3600)
        self.assertFalse(ok3)
        self.assertEqual(why3, "not_enough_hp_meals")
        # All gates pass
        ok4, why4 = dungeon_rules.dungeon_can_enter(self.rg, self._char(level=15), policy, first_story=True, session_remaining_s=3600)
        self.assertTrue(ok4, why4)

    def test_amberheart_and_crownless_blocked_for_solo_require_party(self) -> None:
        policy = EconomyPolicy()
        ch22 = self._char(level=22)
        ok, why = dungeon_rules.dungeon_can_enter(self.av, ch22, policy, first_story=True, party_size=1, session_remaining_s=3600)
        self.assertFalse(ok)
        self.assertEqual(why, "solo_not_allowed")
        ok2, why2 = dungeon_rules.dungeon_can_enter(self.av, ch22, policy, first_story=True, party_size=3, session_remaining_s=3600)
        self.assertTrue(ok2, why2)
        # Crownless blocked solo; party 3 at Lv22 still too low (requires 28)
        ch28 = self._char(level=28)
        ok3, why3 = dungeon_rules.dungeon_can_enter(self.cs, ch28, policy, first_story=True, party_size=1, session_remaining_s=3600)
        self.assertFalse(ok3)
        ok4, why4 = dungeon_rules.dungeon_can_enter(self.cs, ch22, policy, first_story=True, party_size=3, session_remaining_s=3600)
        self.assertFalse(ok4)
        self.assertEqual(why4, "party_level_too_low")
        ok5, why5 = dungeon_rules.dungeon_can_enter(self.cs, ch28, policy, first_story=True, party_size=3, session_remaining_s=3600)
        self.assertTrue(ok5, why5)

    def test_rootglass_initiate_key_recovery_before_enter(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            qp = [["first_rootglass_key", "complete", [1]], ["rootglass_expedition", "active", [0, 0, 0, 0, 0]]]
            char = self._char(level=15, quest_progress=qp)
            calls = []

            def recover(cid, action_type, qid):
                calls.append((action_type, qid))
                updated = dict(char)
                updated["inventory"] = list(char["inventory"]) + [
                    {"id": "init-key", "definitionId": "rootglass_initiate_key", "quantity": 1, "equipped": False}
                ]
                return updated

            bot.client.quest_action = recover
            plan = bot._plan_dungeon_action(char)
            self.assertIsNotNone(plan)
            self.assertEqual(calls, [("recover_key", "first_rootglass_key")])
            self.assertEqual(plan.kind, "dungeon_enter")
            self.assertEqual(plan.target_map_id, "MW-06")
            self.assertEqual(plan.entity_id, "rootglass_warden")

    def test_rootglass_5_room_progression_and_between_room_healing(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            state = {"char": self._char(level=15, max_hp=300, hp=250, map_id="RB-01")}
            used_meals = []
            priorities = []

            def get_char(cid):
                return state["char"]

            def use_consumable(cid, item_id):
                c = dict(state["char"])
                inv = []
                for it in c["inventory"]:
                    if it.get("id") == item_id:
                        it = dict(it); it["quantity"] = int(it["quantity"]) - 1
                        if it["quantity"] > 0:
                            inv.append(it)
                    else:
                        inv.append(it)
                c["inventory"] = inv
                c["hp"] = min(int(c["maxHp"]), int(c["hp"]) + 40)
                state["char"] = c
                used_meals.append(item_id)
                return c

            def engage(char, group, elem, attrs, **kw):
                priorities.append((state["char"]["currentMapId"], list(bot._battle_priority_monsters)))
                cur = state["char"]["currentMapId"]
                rooms = ["RB-01", "RB-02", "RB-03", "RB-04", "RB-05"]
                idx = rooms.index(cur)
                nxt = rooms[idx + 1] if idx + 1 < len(rooms) else "MW-06"
                c = dict(state["char"]); c["currentMapId"] = nxt
                state["char"] = c
                return {"phase": "COMPLETED", "winner": "player"}

            bot.client.get_character = get_char
            bot.client.use_consumable = use_consumable
            bot._engage_encounter_group = engage
            next_maps = []
            for room in ["RB-01", "RB-02", "RB-03", "RB-04", "RB-05"]:
                state["char"] = dict(state["char"], currentMapId=room)
                plan = ActionPlan(kind="dungeon_room", target_map_id=room, reason="test")
                out = bot._execute_dungeon_room(state["char"], plan, "earth", {"earth": 10})
                self.assertEqual(out["status"], "cleared")
                next_maps.append(out["next_map"])
            self.assertEqual(next_maps, ["RB-02", "RB-03", "RB-04", "RB-05", "MW-06"])
            self.assertGreaterEqual(len(used_meals), 1)  # healed from 250/300 (<92%) before fighting
            # RB-05 boss priority: dewcap healer first, boss last
            rb05_priority = dict(priorities)["RB-05"]
            self.assertEqual(rb05_priority[0], "dewcap")
            self.assertEqual(rb05_priority[-1], "broodmother_vitralis")

    def test_dungeon_emergency_leave_when_out_of_meals_saves_energy(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            # RB-04, 60% HP, no meals
            char = self._char(level=15, max_hp=300, hp=180, inv=self._equip(), map_id="RB-04")
            calls = {"leave": 0, "battle": 0}
            after = dict(char, currentMapId="MW-06")

            def leave(cid):
                calls["leave"] += 1
                return {"character": after}

            bot.client.leave_dungeon = leave
            bot.client.get_character = lambda cid: after
            bot._engage_encounter_group = lambda *a, **k: calls.__setitem__("battle", calls["battle"] + 1) or {}
            plan = ActionPlan(kind="dungeon_room", target_map_id="RB-04", reason="test")
            out = bot._execute_dungeon_room(char, plan, "earth", {"earth": 10})
            self.assertEqual(out["status"], "emergency_left")
            self.assertEqual(calls["leave"], 1)
            self.assertEqual(calls["battle"], 0)

    def test_dungeon_roi_prefers_selling_key_when_market_key_price_higher(self) -> None:
        policy = EconomyPolicy()
        char = self._char(level=16)
        # After story clear (first_story False), key worth 250g > estimated run 180g -> do not spend key
        ok, why = dungeon_rules.dungeon_can_enter(self.rg, char, policy, first_story=False, session_remaining_s=3600,
                                                  key_price=250.0, estimated_run_gold=180)
        self.assertFalse(ok)
        self.assertEqual(why, "key_more_valuable_than_run")
        ok2, why2 = dungeon_rules.dungeon_can_enter(self.rg, char, policy, first_story=False, session_remaining_s=3600,
                                                   key_price=100.0, estimated_run_gold=180)
        self.assertTrue(ok2, why2)

    def test_energy_meals_not_counted_as_hp_meals_and_emergency_threshold_policy(self) -> None:
        policy = EconomyPolicy(dungeon_emergency_leave_hp_ratio=0.80)
        # resinheart_stew & glass_carp_supper are Energy meals in game_data.json, NOT HP meals
        energy_inv = self._equip() + [
            {"id": "stew", "definitionId": "resinheart_stew", "quantity": 10, "equipped": False},
            {"id": "supper", "definitionId": "glass_carp_supper", "quantity": 10, "equipped": False},
        ]
        ch = self._char(level=15, inv=energy_inv)
        ok, why = dungeon_rules.dungeon_can_enter(self.rg, ch, policy, first_story=True, session_remaining_s=3600)
        self.assertFalse(ok)
        self.assertEqual(why, "not_enough_hp_meals")
        # Real HP meals pass (>= 14 dungeon_min_hp_meals)
        hp_inv = self._equip() + [
            {"id": "eel", "definitionId": "glazed_ember_eel", "quantity": 9, "equipped": False},
            {"id": "carp", "definitionId": "restorative_glass_carp", "quantity": 5, "equipped": False},
        ]
        ok2, why2 = dungeon_rules.dungeon_can_enter(
            self.rg, self._char(level=15, inv=hp_inv), policy, first_story=True, session_remaining_s=3600
        )
        self.assertTrue(ok2, why2)
        # Emergency leave respects custom threshold (0.80) and hp <= 0
        self.assertTrue(dungeon_rules.should_emergency_leave(230, 300, 0, threshold=0.80))
        self.assertFalse(dungeon_rules.should_emergency_leave(230, 300, 0, threshold=0.75))
        self.assertTrue(dungeon_rules.should_emergency_leave(0, 300, 5, threshold=0.75))

    def test_dungeon_defeat_sets_cooldown_level_bump_and_leaves_not_cleared(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._char(level=15, max_hp=300, hp=300, map_id="RB-05")
            left = {"n": 0}
            bot.client.get_character = lambda cid: dict(char, currentMapId="RB-05" if left["n"] == 0 else "MW-06")
            bot.client.leave_dungeon = lambda cid: left.__setitem__("n", left["n"] + 1) or {}
            # Real DawnGlass defeat has phase="COMPLETED" and winner="enemy"
            bot._engage_encounter_group = lambda *a, **k: {"phase": "COMPLETED", "winner": "enemy"}
            plan = ActionPlan(kind="dungeon_room", target_map_id="RB-05", reason="test")
            out = bot._execute_dungeon_room(char, plan, "earth", {"earth": 10})
            self.assertEqual(out["status"], "failed")
            self.assertEqual(bot.state.data.get("dungeon_rooms_cleared"), 0)
            self.assertEqual(bot.state.data.get("dungeon_runs_failed"), 1)
            self.assertGreater(int((bot.state.data.get("dungeon_cooldown_until") or {}).get("rootglass") or 0), int(time.time()))
            self.assertEqual((bot.state.data.get("dungeon_fail_level_bump") or {}).get("rootglass"), 2)
            self.assertEqual(left["n"], 1)
            # Fail level bump (+2) raises repeat min level 15 -> 17
            ok_bump, why_bump = dungeon_rules.dungeon_can_enter(
                self.rg, self._char(level=15), EconomyPolicy(), first_story=False, session_remaining_s=3600, level_bump=2
            )
            self.assertFalse(ok_bump)
            self.assertEqual(why_bump, "level_too_low")
            # Transient too_far_skipped does not increment dungeon_runs_failed or clear the room
            bot._engage_encounter_group = lambda *a, **k: {"status": "too_far_skipped", "encounter_id": "rootglass-rb-05"}
            out_skip = bot._execute_dungeon_room(char, plan, "earth", {"earth": 10})
            self.assertEqual(out_skip["status"], "too_far_skipped")
            self.assertEqual(bot.state.data.get("dungeon_runs_failed"), 1)

    def test_battle_priority_uses_real_encounterType_field_and_beats_damage_delta(self) -> None:
        engine = StrategyEngine(self.catalog, CombatPolicy(), EconomyPolicy())
        battle_state = {
            "phase": "ACTIVE",
            "arenaId": "dungeon-rb-05-v1",
            "activeUnitId": "player",
            "barriers": [],
            "units": {
                "player": {
                    "id": "player", "team": "player", "alive": True,
                    "position": {"x": 3, "y": 5}, "ap": 6, "mp": 3, "walkedThisTurn": 2,
                    "knownSpellIds": ["farstrider_briar_pin", "farstrider_fleet_arrow"],
                },
                "enemy-boss": {
                    "id": "enemy-boss", "team": "enemy", "alive": True,
                    "encounterType": "broodmother_vitralis",
                    "position": {"x": 5, "y": 5}, "hp": 520, "resistances": {"earth": 0},
                },
                "enemy-healer": {
                    "id": "enemy-healer", "team": "enemy", "alive": True,
                    "encounterType": "dewcap",
                    "position": {"x": 3, "y": 7}, "hp": 80, "resistances": {"earth": 25},
                },
            },
        }
        prio = dungeon_rules.target_priority_order(["broodmother_vitralis", "glasswing_nibbler", "dewcap"])
        cmd = engine.choose_battle_action(battle_state, "earth", {"earth": 30}, priority_monster_ids=prio)
        self.assertEqual(cmd["type"], "battle.cast")
        self.assertEqual(cmd["targetUnitId"], "enemy-healer")
        # Also verify Vitralis Glass Egg summon is prioritized over boss
        battle_state["units"].pop("enemy-healer")
        battle_state["units"]["enemy-egg"] = {
            "id": "enemy-egg", "team": "enemy", "alive": True,
            "summon": {"kind": "egg"},
            "position": {"x": 3, "y": 7}, "hp": 60, "resistances": {"earth": 15},
        }
        cmd_egg = engine.choose_battle_action(battle_state, "earth", {"earth": 30}, priority_monster_ids=prio)
        self.assertEqual(cmd_egg["type"], "battle.cast")
        self.assertEqual(cmd_egg["targetUnitId"], "enemy-egg")

    def test_run_single_cycle_inside_dungeon_skips_fountain_town_hub_and_keeps_earth(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            state = {
                "char": self._char(level=15, max_hp=300, hp=200, energy=800, map_id="RB-02"),
                "resets": 0, "travels": 0, "fountain": 0, "heals": 0,
            }
            state["char"]["gold"] = 300  # >210g would trigger proactive town hub outside dungeon!
            state["char"]["attributes"] = {"earth": 16, "vitality": 4, "air": 0, "fire": 0, "water": 0}

            bot.client.login = lambda prefer_browser=True: None
            bot.client.list_characters = lambda: [state["char"]]
            bot.client.get_character = lambda cid: dict(state["char"])
            bot.client.get_world = lambda cid: {"character": dict(state["char"]), "adventureEntities": []}
            bot.client.get_battle = lambda cid: None
            bot.client.reset_attributes = lambda cid: state.__setitem__("resets", state["resets"] + 1) or {}
            bot.client.travel_to_map = lambda *a, **k: state.__setitem__("travels", state["travels"] + 1) or (_ for _ in ()).throw(AssertionError("travel_to_map must not run inside dungeon"))
            bot._heal_at_fountain = lambda *a, **k: state.__setitem__("fountain", state["fountain"] + 1) or (_ for _ in ()).throw(AssertionError("_heal_at_fountain must not run inside dungeon"))

            def use_cons(cid, iid):
                c = dict(state["char"])
                c["hp"] = min(int(c["maxHp"]), int(c["hp"]) + 40)
                state["char"] = c
                state["heals"] += 1
                return c

            def engage(char, group, elem, attrs, **kw):
                self.assertEqual(elem, "earth")  # NOT Lv15 bracket "air"!
                c = dict(state["char"]); c["currentMapId"] = "RB-03"
                state["char"] = c
                return {"phase": "COMPLETED", "winner": "player"}

            bot.client.use_consumable = use_cons
            bot._engage_encounter_group = engage
            res = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(res["status"], "ok")
            self.assertEqual(state["resets"], 0)
            self.assertEqual(state["travels"], 0)
            self.assertEqual(state["fountain"], 0)
            self.assertGreaterEqual(state["heals"], 2)  # 200 -> 240 -> 280 (>= 92% of 300)
            self.assertEqual(bot.state.data.get("dungeon_rooms_cleared"), 1)

    def test_rootglass_expedition_accept_respec_earth_and_npc_interact_on_enter(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            qp = [["first_rootglass_key", "complete", [1]], ["rootglass_expedition", "available", [0, 0, 0, 0, 0]]]
            inv = self._equip() + self._meals(14) + [
                {"id": "k1", "definitionId": "rootglass_initiate_key", "quantity": 1, "equipped": False}
            ]
            char = self._char(level=15, inv=inv, map_id="MW-06", quest_progress=qp)
            plan = bot._plan_dungeon_action(char)
            self.assertIsNotNone(plan)
            self.assertEqual(plan.kind, "accept_quest")
            self.assertEqual(plan.quest_id, "rootglass_expedition")
            self.assertEqual(plan.entity_id, "rootglass_warden")

            # Verify _execute_dungeon_enter respecs Air -> Earth, interacts with NPC, and verifies RB-01 landing
            char_air = dict(char, attributes={"air": 16, "vitality": 4, "earth": 0, "fire": 0, "water": 0})
            calls = {"reset": 0, "set_attrs": None, "interacted": None, "entered": None}
            bot.client.reset_attributes = lambda cid: calls.__setitem__("reset", calls["reset"] + 1) or {}

            def set_attrs(cid, a):
                calls["set_attrs"] = dict(a)
                return dict(char_air, attributes=dict(a))

            bot.client.set_attributes = set_attrs
            bot.client.approach_and_interact = lambda cid, eid, pos, **kw: calls.__setitem__("interacted", eid) or {}
            bot.client.enter_dungeon = lambda cid, did: calls.__setitem__("entered", did) or {}
            bot.client.get_character = lambda cid: dict(char_air, currentMapId="RB-01")
            enter_plan = ActionPlan(
                kind="dungeon_enter", target_map_id="MW-06",
                entity_id="rootglass_warden", entity_pos={"x": 13, "y": 13}, reason="test",
            )
            out = bot._execute_dungeon_enter(char_air, enter_plan, "air", char_air["attributes"])
            self.assertEqual(out["map_id"], "RB-01")
            self.assertEqual(calls["reset"], 1)
            self.assertGreater(calls["set_attrs"]["earth"], 0)
            self.assertEqual(calls["set_attrs"]["air"], 0)
            self.assertEqual(calls["interacted"], "rootglass_warden")
            self.assertEqual(calls["entered"], "rootglass")

    def test_repeat_farm_no_key_skips_price_api_session_timer_and_per_char_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            qp_done = [["first_rootglass_key", "complete", [1]], ["rootglass_expedition", "complete", [1, 1, 1, 1, 1]]]
            price_calls = {"n": 0}

            def fake_prices(cid, def_id):
                price_calls["n"] += 1
                return {"lowest": 100, "week": 100, "volume": 5}

            bot.client.market_prices = fake_prices
            # 0 keys -> must return None without hitting market_prices API
            ch_no_key = self._char(level=16, quest_progress=qp_done)
            self.assertIsNone(bot._plan_dungeon_action(ch_no_key))
            self.assertEqual(price_calls["n"], 0)

            # With key, but market_prices fails (None) -> fail-closed key_price_unavailable
            inv_key = self._equip() + self._meals(14) + [
                {"id": "rk1", "definitionId": "rootglass_burrow_key", "quantity": 1, "equipped": False}
            ]
            ch_key = self._char(level=16, inv=inv_key, quest_progress=qp_done)
            bot.client.market_prices = lambda cid, d: (_ for _ in ()).throw(RuntimeError("net err"))
            ok_err, reason_err, _ = bot._dungeon_gate(ch_key, "rootglass", self.rg, session_remaining_s=3600)
            self.assertFalse(ok_err)
            self.assertEqual(reason_err, "key_price_unavailable")

            # Real _session_remaining_seconds reflects elapsed session duration from scheduler.state
            from bot.bot import DawnGlassBot as _Bot
            bot._session_remaining_seconds = _Bot._session_remaining_seconds.__get__(bot, _Bot)  # type: ignore[method-assign]
            bot.scheduler.state.session_started_at = time.time() - 1800.0
            bot.scheduler.state.session_target_duration_s = 2100.0  # only 300s (5 min) left
            rem = bot._session_remaining_seconds()
            self.assertLess(rem, 400.0)
            ok_t, why_t = dungeon_rules.dungeon_can_enter(
                self.rg, ch_key, EconomyPolicy(), first_story=True, session_remaining_s=rem
            )
            self.assertFalse(ok_t)
            self.assertEqual(why_t, "session_time_too_short")

            # Per-character state isolation for dungeon cooldowns & runs_completed
            bot._activate_character("char-main")
            bot.state.update(dungeon_cooldown_until={"rootglass": 9999999999}, dungeon_runs_completed=3)
            bot._save_active_char_state()
            bot._activate_character("char-alt")
            self.assertEqual(bot.state.data.get("dungeon_cooldown_until"), {})
            self.assertEqual(bot.state.data.get("dungeon_runs_completed"), 0)
            bot._activate_character("char-main")
            self.assertEqual(bot.state.data.get("dungeon_cooldown_until"), {"rootglass": 9999999999})
            self.assertEqual(bot.state.data.get("dungeon_runs_completed"), 3)


class TestBattleOwnershipAndLossBlacklist(unittest.TestCase):
    """Regression tests for BATTLE_UNIT_OWNERSHIP (co-op/stale battles) and overland loss blacklist."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load(BotConfig().game_data_path)
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def _make_bot(self, tmp: Path) -> DawnGlassBot:
        sec_path = tmp / "secrets.json"
        sec_path.write_text(
            json.dumps({
                "email": "test@example.com",
                "password": "dummy",
                "wallet_address": "0x000000000000000000000000000000000000dEaD",
                "registration_status": "wallet_registered",
            }),
            encoding="utf-8",
        )
        os.chmod(sec_path, 0o600)
        cfg = BotConfig(
            state_dir=tmp / "state",
            logs_dir=tmp / "logs",
            secrets_path=sec_path,
            session_path=tmp / "session.json",
            schedule=ScheduleConfig(
                active_start_hour=0,
                active_end_hour=24,
                action_delay_min_s=0.0,
                action_delay_max_s=0.0,
                micro_pause_prob=0.0,
                skip_tick_prob=0.0,
                random_side_action_prob=0.0,
            ),
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: None  # type: ignore[method-assign]
        return bot

    def _read_events(self, bot: DawnGlassBot) -> list[dict[str, Any]]:
        if not bot.logger.log_path.exists():
            return []
        return [
            json.loads(line)
            for line in bot.logger.log_path.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]

    def test_coop_battle_picks_own_unit_waits_for_ally_and_never_controls_other_player(self) -> None:
        from bot.strategy import resolve_own_player_unit

        our_id = "11111111-1111-4111-8111-111111111111"
        other_id = "8d612fd0-c3a2-4ca1-895a-ee0fbd215ca5"
        other_uid = f"player:{other_id}"
        our_uid = f"player:{our_id}"

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot._activate_character(our_id)

            # Another player appears FIRST in `units`, mirroring the 14:10 UTC incident
            state_b: dict[str, Any] = {
                "battleId": "b-coop-1",
                "phase": "ACTIVE",
                "round": 1,
                "activeUnitId": other_uid,
                "barriers": [],
                "units": {
                    other_uid: {
                        "id": other_uid,
                        "ownerCharacterId": other_id,
                        "team": "player",
                        "alive": True,
                        "ap": 6,
                        "mp": 3,
                        "position": {"x": -1, "y": 2},
                        "walkedThisTurn": 0,
                        "knownSpellIds": ["farstrider_thorn_volley"],
                        "cooldowns": {},
                        "castsThisTurn": {},
                        "castsOnTarget": {},
                    },
                    our_uid: {
                        "id": our_uid,
                        "ownerCharacterId": our_id,
                        "team": "player",
                        "alive": True,
                        "ap": 6,
                        "mp": 3,
                        "position": {"x": 2, "y": 5},
                        "walkedThisTurn": 0,
                        "knownSpellIds": ["farstrider_thorn_volley", "farstrider_fleet_arrow"],
                        "cooldowns": {},
                        "castsThisTurn": {},
                        "castsOnTarget": {},
                    },
                    "mossmite": {
                        "id": "mossmite",
                        "team": "enemy",
                        "alive": True,
                        "hp": 40,
                        "position": {"x": 5, "y": 5},
                        "resistances": {"earth": 0, "air": 0},
                    },
                },
            }

            own = resolve_own_player_unit(state_b, char_id=our_id)
            self.assertIsNotNone(own)
            assert own is not None
            self.assertEqual(own["id"], our_uid)

            cmd_check = self.engine.choose_battle_action(
                state_b, primary_element="earth", player_attrs={"earth": 25}, char_id=our_id
            )
            self.assertEqual(cmd_check.get("unitId"), our_uid)

            sent_cmds: list[dict[str, Any]] = []
            polls = {"n": 0}

            def fake_get_battle(cid: str) -> dict[str, Any]:
                polls["n"] += 1
                # After 1 poll while waiting for ally player, turn advances to OUR unit
                if polls["n"] >= 1:
                    state_b["activeUnitId"] = our_uid
                return dict(state_b)

            def fake_cmd(cid: str, cmd: dict[str, Any]) -> dict[str, Any]:
                sent_cmds.append(dict(cmd))
                if cmd.get("unitId") and cmd["unitId"] != our_uid:
                    raise ApiHttpError(
                        403,
                        "POST",
                        f"/v1/battles/{cid}/commands",
                        '{"error":{"code":"BATTLE_UNIT_OWNERSHIP","message":"You may only control your own unit."}}',
                        code="BATTLE_UNIT_OWNERSHIP",
                    )
                state_b["phase"] = "COMPLETED"
                state_b["winner"] = "player"
                return dict(state_b)

            bot.client.get_battle = fake_get_battle  # type: ignore[method-assign]
            bot.client.battle_command = fake_cmd  # type: ignore[method-assign]

            res = bot._run_battle_to_completion(our_id, "earth", {"earth": 25}, initial_battle=dict(state_b))
            self.assertEqual(res.get("phase"), "COMPLETED")
            self.assertEqual(res.get("winner"), "player")
            self.assertGreaterEqual(polls["n"], 1)
            self.assertEqual(len(sent_cmds), 1)
            self.assertEqual(sent_cmds[0].get("unitId"), our_uid)
            events = self._read_events(bot)
            self.assertFalse(any(e.get("event") == "battle_cmd_rejected" for e in events))

    def test_foreign_stale_battle_snapshot_aborts_without_command_spam_or_resume_loop(self) -> None:
        our_id = "11111111-1111-4111-8111-111111111111"
        other_id = "8d612fd0-c3a2-4ca1-895a-ee0fbd215ca5"
        other_uid = f"player:{other_id}"

        foreign_battle = {
            "battleId": "b-stale-foreign",
            "phase": "ACTIVE",
            "round": 2,
            "activeUnitId": other_uid,
            "units": {
                other_uid: {
                    "id": other_uid,
                    "ownerCharacterId": other_id,
                    "team": "player",
                    "alive": True,
                    "ap": 6,
                    "mp": 3,
                    "position": {"x": -1, "y": 2},
                },
                "mossmite": {
                    "id": "mossmite",
                    "team": "enemy",
                    "alive": True,
                    "hp": 40,
                    "position": {"x": 3, "y": 2},
                },
            },
        }

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot._activate_character(our_id)
            cmd_calls: list[dict[str, Any]] = []
            refresh_calls = {"n": 0}

            def fake_get_battle(cid: str) -> dict[str, Any]:
                refresh_calls["n"] += 1
                return dict(foreign_battle)

            bot.client.get_battle = fake_get_battle  # type: ignore[method-assign]
            bot.client.battle_command = lambda cid, cmd: cmd_calls.append(dict(cmd)) or dict(foreign_battle)  # type: ignore[method-assign]

            res = bot._run_battle_to_completion(our_id, "earth", {"earth": 25}, initial_battle=dict(foreign_battle))
            # Zero commands sent, single refresh, no fake battle_completed winner=null
            self.assertEqual(cmd_calls, [])
            self.assertEqual(refresh_calls["n"], 1)
            self.assertEqual(res.get("status"), "ownership_mismatch")
            self.assertIsNone(res.get("winner"))
            events = self._read_events(bot)
            self.assertEqual(sum(1 for e in events if e.get("event") == "battle_ownership_mismatch"), 1)
            self.assertEqual(sum(1 for e in events if e.get("event") == "battle_aborted"), 1)
            self.assertFalse(any(e.get("event") == "battle_completed" for e in events))

            # Subsequent run_single_cycle must NOT loop resuming_active_battle or call get_world
            world_calls = {"n": 0}
            char_obj = {
                "id": our_id,
                "name": "HeroMain",
                "level": 9,
                "hp": 150,
                "maxHp": 153,
                "energy": 900,
                "gold": 120,
                "currentMapId": "MW-05",
                "position": {"x": 12, "y": 6},
                "attributes": {"earth": 45},
                "inventory": [],
                "questProgress": [],
            }
            bot.client.login = lambda prefer_browser=True: None  # type: ignore[method-assign]
            bot.client.list_characters = lambda: [char_obj]  # type: ignore[method-assign]
            bot.client.get_character = lambda cid: dict(char_obj)  # type: ignore[method-assign]
            bot.client.get_world = lambda cid: world_calls.__setitem__("n", world_calls["n"] + 1) or {"character": char_obj}  # type: ignore[method-assign]

            cyc1 = bot.run_single_cycle(allow_idle_skip=False)
            cyc2 = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(cyc1.get("action"), "stale_battle_guard")
            self.assertEqual(cyc2.get("action"), "stale_battle_guard")
            self.assertEqual(world_calls["n"], 0)
            self.assertEqual(cmd_calls, [])
            events2 = self._read_events(bot)
            self.assertFalse(any(e.get("event") == "resuming_active_battle" for e in events2))

    def test_server_403_ownership_error_aborts_immediately_without_5x_spam(self) -> None:
        our_id = "11111111-1111-4111-8111-111111111111"
        our_uid = f"player:{our_id}"
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot._activate_character(our_id)
            state_b = {
                "battleId": "b-403-edge",
                "phase": "ACTIVE",
                "round": 1,
                "activeUnitId": our_uid,
                "barriers": [],
                "units": {
                    our_uid: {
                        "id": our_uid,
                        "team": "player",
                        "alive": True,
                        "ap": 6,
                        "mp": 3,
                        "position": {"x": 2, "y": 5},
                        "walkedThisTurn": 0,
                        "knownSpellIds": ["farstrider_fleet_arrow"],
                        "cooldowns": {},
                        "castsThisTurn": {},
                        "castsOnTarget": {},
                    },
                    "e1": {
                        "id": "e1",
                        "team": "enemy",
                        "alive": True,
                        "hp": 40,
                        "position": {"x": 5, "y": 5},
                    },
                },
            }
            sent: list[dict[str, Any]] = []

            def reject_403(cid: str, cmd: dict[str, Any]) -> dict[str, Any]:
                sent.append(dict(cmd))
                raise ApiHttpError(
                    403,
                    "POST",
                    f"/v1/battles/{cid}/commands",
                    '{"error":{"code":"BATTLE_UNIT_OWNERSHIP","message":"You may only control your own unit."}}',
                    code="BATTLE_UNIT_OWNERSHIP",
                )

            bot.client.battle_command = reject_403  # type: ignore[method-assign]
            bot.client.get_battle = lambda cid: dict(state_b)  # type: ignore[method-assign]

            res = bot._run_battle_to_completion(our_id, "earth", {"earth": 25}, initial_battle=dict(state_b))
            self.assertEqual(res.get("status"), "ownership_mismatch")
            # Max 2 attempts total (never 5x command spam + forced end_turn)
            self.assertLessEqual(len(sent), 2)
            self.assertFalse(any(c.get("type") == "battle.end_turn" for c in sent))

    def test_max_safe_group_size_and_overland_loss_blacklist_avoids_repeat_wickroot_3pack(self) -> None:
        from bot.strategy import encounter_group_signature

        # Level-based caps: Lv<=3 -> 1, Lv4..10 -> 2 (never 3!), Lv11+ -> 3
        self.assertEqual(self.engine.max_safe_group_size(3), 1)
        self.assertEqual(self.engine.max_safe_group_size(7), 2)
        self.assertEqual(self.engine.max_safe_group_size(9), 2)
        self.assertEqual(self.engine.max_safe_group_size(10), 2)
        self.assertEqual(self.engine.max_safe_group_size(11), 3)
        # Tightening after consecutive losses
        self.assertEqual(self.engine.max_safe_group_size(12, consecutive_losses=1), 2)
        self.assertEqual(self.engine.max_safe_group_size(12, consecutive_losses=2), 1)
        self.assertEqual(self.engine.max_safe_group_size(9, consecutive_losses=2), 1)

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "11111111-1111-4111-8111-111111111111"
            bot._activate_character(cid)

            group_3w = {
                "id": "roaming-wickroot-mw-05-2",
                "mapId": "MW-05",
                "encounterType": "wickroot",
                "enemyEncounterTypes": ["wickroot", "wickroot", "wickroot"],
                "size": 3,
                "position": {"x": 12, "y": 6},
                "respawnAt": 0,
            }
            group_2w_same_id_loss = {
                "id": "roaming-wickroot-mw-05-2",
                "mapId": "MW-05",
                "encounterType": "wickroot",
                "enemyEncounterTypes": ["wickroot", "wickroot"],
                "size": 2,
                "position": {"x": 12, "y": 6},
                "respawnAt": 0,
            }
            group_2w_other_slot_same_sig = {
                "id": "roaming-wickroot-mw-05-9",
                "mapId": "MW-05",
                "encounterType": "wickroot",
                "enemyEncounterTypes": ["wickroot", "wickroot"],
                "size": 2,
                "position": {"x": 11, "y": 6},
                "respawnAt": 0,
            }
            group_1w_safe = {
                "id": "roaming-wickroot-mw-05-1",
                "mapId": "MW-05",
                "encounterType": "wickroot",
                "enemyEncounterTypes": ["wickroot"],
                "size": 1,
                "position": {"x": 14, "y": 6},
                "respawnAt": 0,
            }

            # Simulate losing an overland battle to a 2-wickroot group on MW-05
            # (Isolate legacy id+sig blacklist test from V4.1 family-wide blacklist & entry-gate tightening)
            bot.config.combat.blacklist_roaming_family_on_loss = False
            char_mw05 = {
                "id": cid,
                "level": 9,
                "hp": 270,
                "maxHp": 280,
                "energy": 850,
                "currentMapId": "MW-05",
                "position": {"x": 12, "y": 5},
                "attributes": {"earth": 45},
                "adventureQuest": {
                    "encounterGroups": [group_3w, group_2w_same_id_loss, group_2w_other_slot_same_sig, group_1w_safe],
                },
            }
            bot.client._record_movement_cooldown = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.client.wait_movement_ready = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.client.get_latest_encounter_group = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.client.approach_and_interact = lambda *a, **kw: {"character": char_mw05}  # type: ignore[method-assign]
            bot.client.start_battle = lambda *a, **kw: {"phase": "COMPLETED", "winner": "enemy"}  # type: ignore[method-assign]

            res_loss = bot._engage_encounter_group(char_mw05, group_2w_same_id_loss, "earth", {"earth": 45})
            self.assertEqual(res_loss.get("winner"), "enemy")

            # Blacklist persisted with both id: and sig: keys
            bl_keys = bot._active_lost_encounter_keys()
            expected_sig = encounter_group_signature(group_2w_same_id_loss, map_id="MW-05")
            self.assertIn("id:roaming-wickroot-mw-05-2", bl_keys)
            self.assertIn(f"sig:{expected_sig}", bl_keys)
            events = self._read_events(bot)
            self.assertTrue(any(e.get("event") == "encounter_lost_blacklisted" for e in events))

            # Both same-id and same-signature groups are skipped; smaller solo wickroot is chosen for bent_lantern!
            skipped: list[dict[str, Any]] = []
            picked = self.engine.choose_safe_encounter_group(
                char_mw05,
                target_monster_id="wickroot",
                now_ms=1000,
                blacklisted_keys=bl_keys,
                consecutive_losses=1,
                skipped_blacklisted_out=skipped,
            )
            self.assertIsNotNone(picked)
            assert picked is not None
            self.assertEqual(picked["id"], "roaming-wickroot-mw-05-1")
            skipped_ids = {g["id"] for g in skipped}
            self.assertIn("roaming-wickroot-mw-05-2", skipped_ids)
            self.assertIn("roaming-wickroot-mw-05-9", skipped_ids)

            # Execute action plan emits encounter_skipped_blacklisted and fights the smaller safe group
            bot.client.get_latest_map_encounters = lambda *a, **kw: []  # type: ignore[method-assign]
            bot.client.start_battle = lambda *a, **kw: {"phase": "COMPLETED", "winner": "player"}  # type: ignore[method-assign]
            bot.client.get_character = lambda *a, **kw: dict(char_mw05)  # type: ignore[method-assign]
            plan = ActionPlan(kind="quest_kill", target_map_id="MW-05", quest_id="bent_lantern", monster_id="wickroot", reason="test")
            out = bot._execute_action_plan(char_mw05, plan, "earth", {"earth": 45})
            self.assertEqual(out.get("encounter_id"), "roaming-wickroot-mw-05-1")
            self.assertEqual(out.get("battle_winner"), "player")
            events_after = self._read_events(bot)
            self.assertTrue(any(e.get("event") == "encounter_skipped_blacklisted" for e in events_after))
            # Winning resets consecutive_losses, but does NOT clear the 3h lost_encounters_until blacklist
            self.assertEqual(int(bot.state.data.get("consecutive_losses", 0)), 0)
            self.assertIn("id:roaming-wickroot-mw-05-2", bot._active_lost_encounter_keys())

    def test_consecutive_losses_guard_does_not_blind_reset_or_clear_blacklist_and_resets_conditionally(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "11111111-1111-4111-8111-111111111111"
            bot._activate_character(cid)
            now = int(time.time())
            bot.state.update(
                consecutive_losses=2,
                last_loss_at=now,
                lost_encounters_until={"id:roaming-wickroot-mw-05-2": now + 10800},
                loss_guard_handled_at=0,
            )
            bot._save_active_char_state()

            char_low = {
                "id": cid,
                "name": "HeroMain",
                "level": 9,
                "hp": 31,
                "maxHp": 153,
                "energy": 850,
                "gold": 125,
                "currentMapId": "LW-H0",
                "position": {"x": 10, "y": 10},
                "attributes": {"earth": 45},
                "inventory": [],
                "questProgress": [],
            }
            char_healed = {**char_low, "hp": 148}
            heal_calls = {"n": 0}

            def fake_heal(ch: dict[str, Any], max_wait_s: float = 45.0) -> dict[str, Any]:
                heal_calls["n"] += 1
                return dict(char_healed)

            bot.client.login = lambda prefer_browser=True: None  # type: ignore[method-assign]
            bot.client.list_characters = lambda: [char_low]  # type: ignore[method-assign]
            bot.client.get_character = lambda c: dict(char_low if heal_calls["n"] == 0 else char_healed)  # type: ignore[method-assign]
            bot.client.get_battle = lambda c: (_ for _ in ()).throw(ApiHttpError(404, "GET", f"/v1/battles/{c}", "not found"))  # type: ignore[method-assign]
            bot._heal_at_fountain = fake_heal  # type: ignore[method-assign]
            bot._maybe_town_hub = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.client.get_world = lambda c: {"character": dict(char_healed), "adventureEntities": []}  # type: ignore[method-assign]
            bot._execute_action_plan = lambda *a, **kw: {"action": "hunt", "status": "waiting_respawn", "battle_fought": False}  # type: ignore[method-assign]

            # Cycle 1: triggers consecutive_losses_guard + Fountain heal, keeps consecutive_losses=2 & blacklist intact!
            r1 = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(r1.get("action"), "fountain_after_losses")
            self.assertEqual(heal_calls["n"], 1)
            self.assertEqual(int(bot.state.data.get("consecutive_losses", 0)), 2)
            self.assertIn("id:roaming-wickroot-mw-05-2", bot._active_lost_encounter_keys())

            # Cycle 2 (already healed, healthy HP): does NOT repeat Fountain loop, proceeds cautiously!
            r2 = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(heal_calls["n"], 1)
            self.assertEqual(r2.get("status"), "ok")
            self.assertEqual(int(bot.state.data.get("consecutive_losses", 0)), 2)
            self.assertIn("id:roaming-wickroot-mw-05-2", bot._active_lost_encounter_keys())

            # Cycle 3 (after loss_reset_cooldown_s elapsed): decays consecutive_losses -> 0, blacklist STILL intact!
            bot.state.update(last_loss_at=now - int(bot.config.combat.loss_reset_cooldown_s) - 60)
            r3 = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(r3.get("status"), "ok")
            self.assertEqual(int(bot.state.data.get("consecutive_losses", 0)), 0)
            self.assertIn("id:roaming-wickroot-mw-05-2", bot._active_lost_encounter_keys())

    def test_per_char_blacklist_isolation_and_dungeon_room_not_blacklisted(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            now = int(time.time())

            # Per-character blacklist isolation
            bot._activate_character("char-A")
            bot.state.update(
                lost_encounters_until={"id:roaming-wickroot-mw-05-2": now + 7200},
                last_loss_at=now,
                loss_guard_handled_at=now,
            )
            bot._save_active_char_state()

            bot._activate_character("char-B")
            self.assertEqual(bot.state.data.get("lost_encounters_until"), {})
            self.assertEqual(int(bot.state.data.get("last_loss_at") or 0), 0)

            bot._activate_character("char-A")
            self.assertIn("id:roaming-wickroot-mw-05-2", bot._active_lost_encounter_keys())

            # Phase 1F dungeon room defeat must NOT pollute overland lost_encounters_until
            bot._activate_character("char-B")
            dungeon_char = {
                "id": "char-B",
                "level": 16,
                "hp": 260,
                "maxHp": 260,
                "energy": 800,
                "currentMapId": "RB-01",
                "position": {"x": 12, "y": 8},
                "attributes": {"earth": 70},
            }
            dungeon_group = {
                "id": "rootglass-room-1",
                "mapId": "RB-01",
                "encounterType": "rootglass_stalker",
                "enemyEncounterTypes": ["rootglass_stalker", "wickroot"],
                "size": 2,
                "position": {"x": 12, "y": 9},
            }
            bot.client._record_movement_cooldown = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.client.wait_movement_ready = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.client.get_latest_encounter_group = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.client.approach_and_interact = lambda *a, **kw: {"character": dungeon_char}  # type: ignore[method-assign]
            bot.client.start_battle = lambda *a, **kw: {"phase": "COMPLETED", "winner": "enemy"}  # type: ignore[method-assign]

            res_dg = bot._engage_encounter_group(dungeon_char, dungeon_group, "earth", {"earth": 70}, is_dungeon=True)
            self.assertEqual(res_dg.get("winner"), "enemy")
            self.assertEqual(bot.state.data.get("lost_encounters_until"), {})
            events = self._read_events(bot)
            self.assertFalse(any(e.get("event") == "encounter_lost_blacklisted" for e in events))

    def test_logger_normalizes_numeric_level_to_info_string(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            rec = bot.logger.emit("legacy_numeric_level_test", level=3, foo="bar")  # type: ignore[arg-type]
            self.assertEqual(rec["level"], "INFO")
            self.assertEqual(rec["char_level"], 3)
            self.assertEqual(rec["foo"], "bar")


class TestBlacklistAwareFallbackPlanning(unittest.TestCase):
    """Offline regression tests for blacklist-aware planning, quest defer, fallback chain & idle throttling."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def _make_bot(self, td: Path) -> DawnGlassBot:
        secrets = td / "account.json"
        secrets.write_text(json.dumps({
            "email": "test@example.com",
            "password": "secret",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "k",
        }))
        os.chmod(secrets, 0o600)
        cfg = BotConfig(
            auth_mode="wallet",
            secrets_path=secrets,
            wallet_key_path=td / "wallet.json",
            session_path=td / "session.json",
            logs_dir=td / "logs",
            state_dir=td / "state",
            chrome_profile_dir=td / "chrome",
            schedule=ScheduleConfig(
                active_start_hour=0,
                active_end_hour=24,
                action_delay_min_s=0.0,
                action_delay_max_s=0.0,
                micro_pause_prob=0.0,
                random_side_action_prob=0.0,
                skip_tick_prob=0.0,
            ),
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0  # type: ignore[method-assign]
        return bot

    @staticmethod
    def _read_events(bot: DawnGlassBot) -> list[dict[str, Any]]:
        p = bot.config.logs_dir / "bot_events.jsonl"
        if not p.exists():
            return []
        return [json.loads(line) for line in p.read_text(encoding="utf-8").splitlines() if line.strip()]

    @staticmethod
    def _mw05_bent_lantern_char(
        *,
        cid: str = "11111111-1111-4111-8111-111111111111",
        cur_map: str = "MW-05",
        groups: list[dict[str, Any]],
        extra_quests: Optional[list[Any]] = None,
        inventory: Optional[list[dict[str, Any]]] = None,
    ) -> dict[str, Any]:
        qp = [["bent_lantern", "active", [1, 0]]]
        if extra_quests:
            qp.extend(extra_quests)
        return {
            "id": cid,
            "name": "HeroMain",
            "classId": "farstrider",
            "level": 9,
            "xp": 61,
            "hp": 153,
            "maxHp": 153,
            "derivedStats": {"maxHp": 153},
            "energy": 939,
            "gold": 125,
            "currentMapId": cur_map,
            "position": {"x": 12, "y": 12},
            "attributes": {"earth": 36, "vitality": 9, "fire": 0, "air": 0, "water": 0},
            "characterPoints": 0,
            "spellPoints": 0,
            "spellRanks": {"farstrider_thorn_volley": 2},
            "knownSpellIds": ["farstrider_thorn_volley", "farstrider_briar_pin", "farstrider_fleet_arrow"],
            "professions": [
                {"id": "woodworker", "level": 1, "xp": 0},
                {"id": "miner", "level": 1, "xp": 0},
                {"id": "hunter_fisher", "level": 1, "xp": 0},
                {"id": "forgecrafter", "level": 1, "xp": 0},
            ],
            "inventory": list(inventory or []),
            "trackedQuestId": "bent_lantern",
            "questProgress": qp,
            "adventureQuest": {"encounterGroups": list(groups)},
        }

    def test_blacklisted_quest_target_falls_back_to_other_active_quest_or_safe_hunt(self) -> None:
        """Real-log bug: bent_lantern (MW-05 wickroot) blocked by id+sig blacklist -> switches to other quest or safe hunt."""
        groups_blocked = [
            {
                "id": "roaming-wickroot-mw-05-1",
                "mapId": "MW-05",
                "encounterType": "wickroot",
                "enemyEncounterTypes": ["wickroot"],
                "size": 1,
                "position": {"x": 10, "y": 10},
                "respawnAt": 0,
            },
            {
                "id": "roaming-wickroot-mw-05-2",
                "mapId": "MW-05",
                "encounterType": "wickroot",
                "enemyEncounterTypes": ["wickroot", "glasswing_prism", "wickroot"],
                "size": 3,
                "position": {"x": 14, "y": 12},
                "respawnAt": 0,
            },
            {
                "id": "rare-old_wickroot-mw-05",
                "mapId": "MW-05",
                "encounterType": "old_wickroot",
                "enemyEncounterTypes": ["old_wickroot"],
                "size": 1,
                "position": {"x": 15, "y": 14},
                "respawnAt": 0,
            },
        ]
        bl_keys = {
            "id:roaming-wickroot-mw-05-1",
            "sig:MW-05|wickroot",
            "id:rare-old_wickroot-mw-05",
            "sig:MW-05|old_wickroot",
        }

        # Case A: Another active quest (harvest/craft/visit) is available -> planner MUST pick it instead of bent_lantern
        char_with_other_q = self._mw05_bent_lantern_char(
            groups=groups_blocked,
            extra_quests=[["forge_rivets", "active", [0]]],
        )
        blocked_out: list[dict[str, Any]] = []
        p_other = self.engine.plan_next_action(
            char_with_other_q,
            {"adventureEntities": []},
            primary_element="earth",
            blacklisted_keys=bl_keys,
            consecutive_losses=1,
            now_ms=1000,
            blocked_quests_out=blocked_out,
        )
        self.assertEqual(p_other.kind, "quest_harvest")
        self.assertEqual(p_other.quest_id, "forge_rivets")
        self.assertEqual(p_other.resource_id, "iron_ore")
        self.assertTrue(any(b["quest_id"] == "bent_lantern" for b in blocked_out))

        # Case B: No other active quest -> planner MUST fall back to safe hunt on another map (NOT quest_kill bent_lantern!)
        char_only_bent = self._mw05_bent_lantern_char(groups=groups_blocked)
        blocked_out_b: list[dict[str, Any]] = []
        p_hunt = self.engine.plan_next_action(
            char_only_bent,
            {"adventureEntities": []},
            primary_element="earth",
            blacklisted_keys=bl_keys,
            consecutive_losses=1,
            now_ms=1000,
            blocked_quests_out=blocked_out_b,
        )
        self.assertEqual(p_hunt.kind, "hunt")
        self.assertIsNone(p_hunt.quest_id)
        self.assertNotEqual(p_hunt.target_map_id, "MW-05")
        self.assertIn(p_hunt.monster_id, ("glasswing", "glasswing_needle", "glasswing_nibbler"))
        self.assertTrue(any(b["quest_id"] == "bent_lantern" for b in blocked_out_b))

        # Case C: Exact 28/12 live state (size-3 wickroot + blacklisted rare-old_wickroot on MW-05) -> never loops quest_kill
        groups_real_28dec = [groups_blocked[1], groups_blocked[2]]
        bl_real = {"id:rare-old_wickroot-mw-05", "sig:MW-05|old_wickroot"}
        char_real = self._mw05_bent_lantern_char(groups=groups_real_28dec)
        p_real = self.engine.plan_next_action(
            char_real,
            {"adventureEntities": []},
            primary_element="earth",
            blacklisted_keys=bl_real,
            consecutive_losses=1,
            now_ms=1000,
        )
        self.assertEqual(p_real.kind, "hunt")
        self.assertNotEqual(p_real.target_map_id, "MW-05")

    def test_other_non_blacklisted_safe_encounter_for_same_target_is_still_used(self) -> None:
        """If MW-05 has another non-blacklisted safe wickroot encounter, bent_lantern MUST still be selected and fought."""
        groups_mixed = [
            {
                "id": "roaming-wickroot-mw-05-2",
                "mapId": "MW-05",
                "encounterType": "wickroot",
                "enemyEncounterTypes": ["wickroot", "wickroot"],
                "size": 2,
                "position": {"x": 14, "y": 12},
                "respawnAt": 0,
            },
            {
                "id": "roaming-wickroot-mw-05-safe",
                "mapId": "MW-05",
                "encounterType": "wickroot",
                "enemyEncounterTypes": ["wickroot"],
                "size": 1,
                "position": {"x": 11, "y": 11},
                "respawnAt": 0,
            },
        ]
        bl_keys = {"id:roaming-wickroot-mw-05-2", "sig:MW-05|wickroot,wickroot"}
        char = self._mw05_bent_lantern_char(groups=groups_mixed)

        # Even if bent_lantern was previously in blocked_quest_ids, a live safe target unblocks it!
        unblocked: list[str] = []
        plan = self.engine.plan_next_action(
            char,
            {"adventureEntities": []},
            primary_element="earth",
            blacklisted_keys=bl_keys,
            blocked_quest_ids={"bent_lantern"},
            now_ms=1000,
            unblocked_quests_out=unblocked,
        )
        self.assertEqual(plan.kind, "quest_kill")
        self.assertEqual(plan.quest_id, "bent_lantern")
        self.assertEqual(plan.target_map_id, "MW-05")
        self.assertEqual(plan.monster_id, "wickroot")
        self.assertIn("bent_lantern", unblocked)

        picked = self.engine.choose_safe_encounter_group(
            char,
            target_monster_id="wickroot",
            now_ms=1000,
            blacklisted_keys=bl_keys,
            require_target_match=True,
        )
        self.assertIsNotNone(picked)
        assert picked is not None
        self.assertEqual(picked["id"], "roaming-wickroot-mw-05-safe")

    def test_blacklist_expiry_self_recovers_quest_without_permanent_skip(self) -> None:
        """Once lost_encounters_until expires, quest_blocked_until clears automatically and quest is retried."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "11111111-1111-4111-8111-111111111111"
            bot._activate_character(cid)
            now = int(time.time())

            solo_wickroot = {
                "id": "roaming-wickroot-mw-05-1",
                "mapId": "MW-05",
                "encounterType": "wickroot",
                "enemyEncounterTypes": ["wickroot"],
                "size": 1,
                "position": {"x": 11, "y": 11},
                "respawnAt": 0,
            }
            char = self._mw05_bent_lantern_char(groups=[solo_wickroot])

            # Step 1: Active blacklist blocks bent_lantern -> falls back to safe hunt and persists quest_blocked_until
            bot.state.update(
                lost_encounters_until={
                    "id:roaming-wickroot-mw-05-1": now + 3600,
                    "sig:MW-05|wickroot": now + 3600,
                }
            )
            bot._save_active_char_state()

            bl_active = bot._active_lost_encounter_keys(now=now)
            blocked_out: list[dict[str, Any]] = []
            p1 = bot.strategy.plan_next_action(
                char,
                {"adventureEntities": []},
                primary_element="earth",
                blacklisted_keys=bl_active,
                blocked_quests_out=blocked_out,
            )
            self.assertEqual(p1.kind, "hunt")
            self.assertTrue(any(b["quest_id"] == "bent_lantern" for b in blocked_out))
            bot._mark_quest_blocked(cid, "bent_lantern", "MW-05", "wickroot", "blacklisted", blacklisted_keys=bl_active, now=now)
            self.assertIn("bent_lantern", bot._active_blocked_quests(now=now, blacklisted_keys=bl_active))

            # Step 2: Blacklist expires (even before quest_blocked_until TTL!) -> auto-clears and selects bent_lantern again
            bot.state.update(
                lost_encounters_until={
                    "id:roaming-wickroot-mw-05-1": now - 10,
                    "sig:MW-05|wickroot": now - 10,
                }
            )
            bot._save_active_char_state()
            bl_expired = bot._active_lost_encounter_keys(now=now)
            self.assertEqual(bl_expired, set())
            active_bq = bot._active_blocked_quests(now=now, blacklisted_keys=bl_expired)
            self.assertNotIn("bent_lantern", active_bq)

            p2 = bot.strategy.plan_next_action(
                char,
                {"adventureEntities": []},
                primary_element="earth",
                blacklisted_keys=bl_expired,
                blocked_quest_ids=set(active_bq.keys()),
            )
            self.assertEqual(p2.kind, "quest_kill")
            self.assertEqual(p2.quest_id, "bent_lantern")
            self.assertEqual(p2.target_map_id, "MW-05")
            # Quest remained active throughout (never abandoned)
            self.assertEqual(char["questProgress"][0][1], "active")

    def test_no_feasible_quest_fallback_gather_idle_and_log_throttling(self) -> None:
        """When all quests & hunts are blocked: falls back to gather if available, else clean throttled idle without loop spam."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "11111111-1111-4111-8111-111111111111"
            bot._activate_character(cid)
            now = int(time.time())

            groups_blocked = [
                {
                    "id": "rare-old_wickroot-mw-05",
                    "mapId": "MW-05",
                    "encounterType": "old_wickroot",
                    "enemyEncounterTypes": ["old_wickroot"],
                    "size": 1,
                    "position": {"x": 15, "y": 14},
                    "respawnAt": 0,
                },
                {
                    "id": "roaming-wickroot-mw-05-2",
                    "mapId": "MW-05",
                    "encounterType": "wickroot",
                    "enemyEncounterTypes": ["wickroot", "wickroot", "wickroot"],
                    "size": 3,
                    "position": {"x": 14, "y": 12},
                    "respawnAt": 0,
                },
            ]
            char = self._mw05_bent_lantern_char(groups=groups_blocked)
            all_maps = set(self.catalog.maps.keys())
            bl_keys = {"id:rare-old_wickroot-mw-05", "sig:MW-05|old_wickroot"}

            # 1) All hunts blocked, live resource on MW-05 -> fallback to safe gather!
            world_with_node = {
                "character": dict(char),
                "adventureEntities": [
                    {
                        "id": "mw-05-moss_fibre-1",
                        "kind": "resource",
                        "name": "Moss Fibre",
                        "x": 10,
                        "y": 4,
                        "available": True,
                    }
                ],
            }
            p_gather = self.engine.plan_next_action(
                char,
                world_with_node,
                primary_element="earth",
                blacklisted_keys=bl_keys,
                blocked_maps=all_maps,
                now_ms=1000,
            )
            self.assertEqual(p_gather.kind, "gather")
            self.assertEqual(p_gather.resource_id, "moss_fibre")
            self.assertEqual(p_gather.target_map_id, "MW-05")

            # 2) All quests, hunts, and gather unavailable -> run_single_cycle returns clean idle & throttles logs!
            bot.state.update(
                lost_encounters_until={
                    "id:rare-old_wickroot-mw-05": now + 3600,
                    "sig:MW-05|old_wickroot": now + 3600,
                }
            )
            bot._save_active_char_state()
            bot.client.login = lambda prefer_browser=True: None  # type: ignore[method-assign]
            bot.client.list_characters = lambda: [dict(char)]  # type: ignore[method-assign]
            bot.client.get_character = lambda c: dict(char)  # type: ignore[method-assign]
            bot.client.get_battle = lambda c: (_ for _ in ()).throw(ApiHttpError(404, "GET", f"/v1/battles/{c}", "none"))  # type: ignore[method-assign]
            bot.client.get_world = lambda c: {"character": dict(char), "adventureEntities": []}  # type: ignore[method-assign]
            bot.client.get_latest_map_encounters = lambda *a, **kw: []  # type: ignore[method-assign]
            bot._maybe_town_hub = lambda *a, **kw: None  # type: ignore[method-assign]
            # Simulate all hunting spots blocked so planner reaches idle
            bot.strategy.choose_hunting_spot = lambda *a, **kw: None  # type: ignore[method-assign]

            r1 = bot.run_single_cycle(allow_idle_skip=False)
            r2 = bot.run_single_cycle(allow_idle_skip=False)
            r3 = bot.run_single_cycle(allow_idle_skip=False)

            self.assertEqual(r1["status"], "idle")
            self.assertEqual(r1["action"], "idle_no_safe_action")
            self.assertFalse(r1["throttled"])
            self.assertEqual(r2["status"], "idle")
            self.assertTrue(r2["throttled"])
            self.assertEqual(r3["status"], "idle")
            self.assertTrue(r3["throttled"])

            events = self._read_events(bot)
            idle_events = [e for e in events if e.get("event") == "idle_no_safe_action"]
            qb_events = [e for e in events if e.get("event") == "quest_blocked_no_safe_encounter"]
            no_safe_events = [e for e in events if e.get("event") == "no_safe_encounter_available"]
            cycle_plan_events = [e for e in events if e.get("event") == "cycle_plan"]

            # Logged ONCE (throttled across 3 consecutive cycles), ZERO no_safe_encounter_available / cycle_plan spam!
            self.assertEqual(len(idle_events), 1)
            self.assertEqual(len(qb_events), 1)
            self.assertEqual(len(no_safe_events), 0)
            self.assertEqual(len(cycle_plan_events), 0)

    def test_in_cycle_fallback_after_uninspected_map_no_safe_encounter(self) -> None:
        """When arriving at an uninspected quest map with only blacklisted/unsafe groups, bot marks blocked & falls back cleanly."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "11111111-1111-4111-8111-111111111111"
            bot._activate_character(cid)
            now = int(time.time())
            bot.state.update(
                lost_encounters_until={
                    "id:rare-old_wickroot-mw-05": now + 3600,
                    "sig:MW-05|old_wickroot": now + 3600,
                }
            )
            bot._save_active_char_state()

            # Start on LW-H0 without MW-05 encounters loaded yet
            char_lwh0 = self._mw05_bent_lantern_char(cur_map="LW-H0", groups=[])
            char_mw05 = self._mw05_bent_lantern_char(
                cur_map="MW-05",
                groups=[
                    {
                        "id": "rare-old_wickroot-mw-05",
                        "mapId": "MW-05",
                        "encounterType": "old_wickroot",
                        "enemyEncounterTypes": ["old_wickroot"],
                        "size": 1,
                        "position": {"x": 15, "y": 14},
                        "respawnAt": 0,
                    },
                    {
                        "id": "roaming-wickroot-mw-05-2",
                        "mapId": "MW-05",
                        "encounterType": "wickroot",
                        "enemyEncounterTypes": ["wickroot", "glasswing_prism", "wickroot"],
                        "size": 3,
                        "position": {"x": 14, "y": 12},
                        "respawnAt": 0,
                    },
                ],
            )
            char_mw08 = self._mw05_bent_lantern_char(
                cur_map="MW-08",
                groups=[
                    {
                        "id": "roaming-glasswing-mw-08-1",
                        "mapId": "MW-08",
                        "encounterType": "glasswing",
                        "enemyEncounterTypes": ["glasswing"],
                        "size": 1,
                        "position": {"x": 10, "y": 10},
                        "respawnAt": 0,
                    }
                ],
            )
            cur = {"char": dict(char_lwh0)}
            executed_plans: list[tuple[str, Optional[str], str]] = []

            def fake_execute(ch: dict[str, Any], plan: ActionPlan, *a: Any, **kw: Any) -> dict[str, Any]:
                executed_plans.append((plan.kind, plan.quest_id, plan.target_map_id))
                if plan.target_map_id == "MW-05":
                    cur["char"] = dict(char_mw05)
                    return {"action": plan.kind, "status": "waiting_respawn", "block_reason": "blacklisted", "battle_fought": False}
                cur["char"] = dict(char_mw08)
                return {
                    "action": plan.kind,
                    "quest_id": plan.quest_id,
                    "encounter_id": "roaming-glasswing-mw-08-1",
                    "monster_id": "glasswing",
                    "battle_fought": True,
                    "battle_winner": "player",
                }

            bot.client.login = lambda prefer_browser=True: None  # type: ignore[method-assign]
            bot.client.list_characters = lambda: [dict(cur["char"])]  # type: ignore[method-assign]
            bot.client.get_character = lambda c: dict(cur["char"])  # type: ignore[method-assign]
            bot.client.get_battle = lambda c: (_ for _ in ()).throw(ApiHttpError(404, "GET", f"/v1/battles/{c}", "none"))  # type: ignore[method-assign]
            bot.client.get_world = lambda c: {"character": dict(cur["char"]), "adventureEntities": []}  # type: ignore[method-assign]
            bot.client.get_latest_map_encounters = lambda *a, **kw: []  # type: ignore[method-assign]
            bot._maybe_town_hub = lambda *a, **kw: None  # type: ignore[method-assign]
            bot._optimize_inventory_and_gold = lambda *a, **kw: None  # type: ignore[method-assign]
            bot._claim_ready_achievements = lambda *a, **kw: []  # type: ignore[method-assign]
            bot._execute_action_plan = fake_execute  # type: ignore[method-assign]

            # Cycle 1: tries MW-05 once -> sees waiting_respawn -> marks bent_lantern blocked & immediately falls back to hunt!
            res1 = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(res1["status"], "ok")
            self.assertEqual(res1["plan_kind"], "hunt")
            self.assertTrue(res1["outcome"]["battle_fought"])
            self.assertEqual(executed_plans[0], ("quest_kill", "bent_lantern", "MW-05"))
            self.assertEqual(executed_plans[1][0], "hunt")
            self.assertNotEqual(executed_plans[1][2], "MW-05")
            self.assertIn("bent_lantern", bot.state.data.get("quest_blocked_until", {}))

            # Cycle 2: does NOT touch MW-05 / bent_lantern again while blocked!
            res2 = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(res2["status"], "ok")
            self.assertEqual(res2["plan_kind"], "hunt")
            self.assertNotEqual(executed_plans[-1][2], "MW-05")

            events = self._read_events(bot)
            self.assertEqual(len([e for e in events if e.get("event") == "quest_blocked_no_safe_encounter"]), 1)
            self.assertTrue(any(e.get("event") == "fallback_plan_selected" for e in events))

    def test_per_char_quest_block_isolation_legacy_state_and_dungeon_unaffected(self) -> None:
        """Per-char block state is isolated between main & alt, legacy state loads safely, and dungeon planning is unaffected."""
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            # Legacy bot_state.json missing new keys must load with safe {} defaults
            legacy_state_dir = td_path / "state"
            legacy_state_dir.mkdir(parents=True, exist_ok=True)
            (legacy_state_dir / "bot_state.json").write_text(json.dumps({
                "active_character_id": "main-char",
                "battles_won": 10,
            }))

            bot = self._make_bot(td_path)
            self.assertEqual(bot.state.data.get("quest_blocked_until"), {})
            self.assertEqual(bot.state.data.get("quest_blocked_reason"), {})
            self.assertEqual(bot.state.data.get("blocked_hunt_targets_until"), {})

            now = int(time.time())
            # Alt blocks bent_lantern + MW-05
            bot._activate_character("alt-char")
            bot.state.update(
                lost_encounters_until={"id:roaming-wickroot-mw-05-1": now + 3600, "sig:MW-05|wickroot": now + 3600}
            )
            bot._mark_quest_blocked("alt-char", "bent_lantern", "MW-05", "wickroot", "blacklisted", now=now)
            bot._mark_hunt_target_blocked("MW-05", "wickroot", now=now)
            self.assertIn("bent_lantern", bot._active_blocked_quests(now=now))
            self.assertIn(("MW-05", "wickroot"), bot._active_blocked_hunt_targets(now=now))

            # Main character must be 100% unaffected by alt's blacklist & quest block!
            bot._activate_character("main-char")
            self.assertEqual(bot._active_lost_encounter_keys(now=now), set())
            self.assertEqual(bot._active_blocked_quests(now=now), {})
            self.assertEqual(bot._active_blocked_hunt_targets(now=now), set())

            # Switching back to alt restores its isolated block state
            bot._activate_character("alt-char")
            self.assertIn("bent_lantern", bot._active_blocked_quests(now=now))
            self.assertIn(("MW-05", "wickroot"), bot._active_blocked_hunt_targets(now=now))

            # Dungeon room planning inside RB-01 is completely unaffected by overland quest_blocked_until / lost_encounters_until
            dg_char = {
                "id": "alt-char",
                "name": "AltOne",
                "level": 16,
                "hp": 260,
                "maxHp": 260,
                "derivedStats": {"maxHp": 260},
                "energy": 800,
                "currentMapId": "RB-01",
                "position": {"x": 12, "y": 12},
                "inventory": [{"id": "m1", "definitionId": "silverfin_chowder", "quantity": 10, "equipped": False}],
                "questProgress": [["bent_lantern", "active", [1, 0]]],
            }
            dg_plan = bot._plan_dungeon_action(dg_char, {"character": dg_char, "adventureEntities": []})
            self.assertIsNotNone(dg_plan)
            assert dg_plan is not None
            self.assertEqual(dg_plan.kind, "dungeon_room")
            self.assertEqual(dg_plan.target_map_id, "RB-01")


class TestOvernightMinuteSchedule0210To0710(unittest.TestCase):
    """Comprehensive offline tests for 02:10-07:10 VN rest / 07:10-02:10 overnight active window."""

    def _ts(self, y: int, m: int, d: int, hh: int, mm: int, ss: int = 0) -> float:
        tz = ZoneInfo("Asia/Ho_Chi_Minh")
        return datetime.datetime(y, m, d, hh, mm, ss, tzinfo=tz).timestamp()

    def _make_bot_with_schedule(self, td_path: Path, sched: Optional[ScheduleConfig] = None) -> DawnGlassBot:
        sec = td_path / "creds.json"
        sec.write_text(json.dumps({"email": "sched@test.local", "password": "pw"}))
        os.chmod(sec, 0o600)
        cfg = BotConfig(
            secrets_path=sec,
            session_path=td_path / "session.json",
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=sched or ScheduleConfig(),
        )
        return DawnGlassBot(cfg)

    def test_default_schedule_config_and_minute_boundaries_across_dates_and_years(self) -> None:
        cfg = ScheduleConfig()
        self.assertEqual(cfg.timezone, "Asia/Ho_Chi_Minh")
        self.assertEqual((cfg.active_start_hour, cfg.active_start_minute), (7, 10))
        self.assertEqual((cfg.active_end_hour, cfg.active_end_minute), (2, 10))
        self.assertTrue(cfg.is_overnight())
        self.assertFalse(cfg.is_full_day())
        self.assertEqual(cfg.active_window_str(), "07:10-02:10")
        self.assertEqual(cfg.rest_window_str(), "02:10-07:10")
        self.assertEqual((cfg.min_session_minutes, cfg.max_session_minutes), (20.0, 40.0))
        self.assertEqual((cfg.min_break_minutes, cfg.max_break_minutes), (5.0, 15.0))

        with tempfile.TemporaryDirectory() as td:
            sched = HumanScheduler(cfg, state_path=Path(td) / "sched.json", rng=random.Random(11))
            # Check exact minute boundaries across multiple dates/years (including year-end & leap day)
            for y, m, d in [(2026, 12, 29), (2026, 12, 31), (2027, 1, 1), (2028, 2, 29)]:
                self.assertTrue(sched.is_within_active_hours(self._ts(y, m, d, 0, 0, 0)))
                self.assertTrue(sched.is_within_active_hours(self._ts(y, m, d, 1, 59, 59)))
                self.assertTrue(sched.is_within_active_hours(self._ts(y, m, d, 2, 9, 0)))
                self.assertTrue(sched.is_within_active_hours(self._ts(y, m, d, 2, 9, 59)))
                self.assertFalse(sched.is_within_active_hours(self._ts(y, m, d, 2, 10, 0)))
                self.assertFalse(sched.is_within_active_hours(self._ts(y, m, d, 2, 11, 0)))
                self.assertFalse(sched.is_within_active_hours(self._ts(y, m, d, 4, 30, 0)))
                self.assertFalse(sched.is_within_active_hours(self._ts(y, m, d, 7, 9, 0)))
                self.assertFalse(sched.is_within_active_hours(self._ts(y, m, d, 7, 9, 59)))
                self.assertTrue(sched.is_within_active_hours(self._ts(y, m, d, 7, 10, 0)))
                self.assertTrue(sched.is_within_active_hours(self._ts(y, m, d, 7, 11, 0)))
                self.assertTrue(sched.is_within_active_hours(self._ts(y, m, d, 23, 59, 59)))

            ok_rest, reason_rest = sched.can_play(now_ts=self._ts(2026, 12, 29, 2, 10, 0))
            self.assertFalse(ok_rest)
            self.assertIn("outside_active_hours", reason_rest)
            self.assertIn("07:10-02:10", reason_rest)
            self.assertIn("02:10-07:10", reason_rest)

    def test_active_window_and_session_remaining_seconds_overnight(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot_with_schedule(Path(td), ScheduleConfig())
            sched = bot.scheduler

            # 00:30 -> 100 min (6000s) until 02:10
            t_0030 = self._ts(2026, 12, 29, 0, 30, 0)
            self.assertAlmostEqual(sched.active_window_remaining_seconds(t_0030), 100 * 60.0, delta=0.5)
            # 01:05 -> 65 min (3900s) until 02:10
            t_0105 = self._ts(2026, 12, 29, 1, 5, 0)
            self.assertAlmostEqual(sched.active_window_remaining_seconds(t_0105), 65 * 60.0, delta=0.5)
            # 02:10 -> 0s (rest)
            t_0210 = self._ts(2026, 12, 29, 2, 10, 0)
            self.assertEqual(sched.active_window_remaining_seconds(t_0210), 0.0)
            self.assertEqual(bot._session_remaining_seconds(now_ts=t_0210), 0.0)
            # 07:05 -> 0s (still in 02:10-07:10 rest window!)
            t_0705 = self._ts(2026, 12, 29, 7, 5, 0)
            self.assertEqual(sched.active_window_remaining_seconds(t_0705), 0.0)
            self.assertEqual(bot._session_remaining_seconds(now_ts=t_0705), 0.0)
            # 07:10 -> 19 hours (1140 min) until 02:10 next day
            t_0710 = self._ts(2026, 12, 29, 7, 10, 0)
            self.assertAlmostEqual(sched.active_window_remaining_seconds(t_0710), 19 * 3600.0, delta=0.5)
            # Year rollover: 2026-12-31 23:30 -> 160 min (9600s) until 2027-01-01 02:10
            t_nye = self._ts(2026, 12, 31, 23, 30, 0)
            self.assertAlmostEqual(sched.active_window_remaining_seconds(t_nye), 160 * 60.0, delta=0.5)

            # _session_remaining_seconds clamps active session target to 02:10 (never exceeds active end)
            t_0145 = self._ts(2026, 12, 29, 1, 45, 0)
            t_0200 = self._ts(2026, 12, 29, 2, 0, 0)
            sched.state.session_started_at = t_0145
            sched.state.session_target_duration_s = 35 * 60.0  # would end at 02:20 without clamp
            rem_0200 = bot._session_remaining_seconds(now_ts=t_0200)
            self.assertAlmostEqual(rem_0200, 10 * 60.0, delta=0.5)

            # At 00:30 with 30m session just started -> bounded by session target (1800s < 6000s)
            sched.state.session_started_at = t_0030
            sched.state.session_target_duration_s = 30 * 60.0
            self.assertAlmostEqual(bot._session_remaining_seconds(now_ts=t_0030), 30 * 60.0, delta=0.5)

    def test_session_0150_clamped_no_new_session_0205_and_resume_0710(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sp = Path(td) / "sched.json"
            # Seed chosen so uniform(20, 40) > 20m -> verifies clamping to 02:10
            sched = HumanScheduler(ScheduleConfig(), state_path=sp, rng=random.Random(1))

            # 01:50:00 -> exactly 20 min left == min_session_minutes -> allowed, clamped to 02:10
            t_0150 = self._ts(2026, 12, 29, 1, 50, 0)
            ok_0150, reason_0150 = sched.can_play(now_ts=t_0150)
            self.assertTrue(ok_0150, f"Expected session start at 01:50, got: {reason_0150}")
            self.assertAlmostEqual(sched.state.session_target_duration_s, 20 * 60.0, delta=0.5)
            self.assertLessEqual(
                sched.state.session_started_at + sched.state.session_target_duration_s,
                self._ts(2026, 12, 29, 2, 10, 0) + 0.5,
            )

            # 02:05:00 while session from 01:50 is ALREADY active -> continues cleanly
            t_0205 = self._ts(2026, 12, 29, 2, 5, 0)
            ok_cont, reason_cont = sched.can_play(now_ts=t_0205)
            self.assertTrue(ok_cont)
            self.assertEqual(reason_cont, "active_session")

            # 02:10:00 -> stops cleanly with outside_active_hours and clears active session state
            t_0210 = self._ts(2026, 12, 29, 2, 10, 0)
            ok_0210, reason_0210 = sched.can_play(now_ts=t_0210)
            self.assertFalse(ok_0210)
            self.assertIn("outside_active_hours", reason_0210)
            self.assertEqual(sched.state.session_started_at, 0.0)
            self.assertEqual(sched.state.session_target_duration_s, 0.0)

            # Fresh scheduler at 02:05:00 (no active session, only 5m left < 20m min_session) -> must NOT start
            sched_fresh = HumanScheduler(ScheduleConfig(), state_path=Path(td) / "sched2.json", rng=random.Random(2))
            ok_0205_new, reason_0205_new = sched_fresh.can_play(now_ts=t_0205)
            self.assertFalse(ok_0205_new)
            self.assertIn("insufficient_active_window", reason_0205_new)
            self.assertEqual(sched_fresh.state.session_started_at, 0.0)

            # 07:10:00 -> starts fresh 20-40 min session normally!
            t_0710 = self._ts(2026, 12, 29, 7, 10, 0)
            ok_0710, reason_0710 = sched.can_play(now_ts=t_0710)
            self.assertTrue(ok_0710, f"Expected session resume at 07:10, got: {reason_0710}")
            self.assertEqual(reason_0710, "active_session")
            self.assertTrue(20 * 60.0 <= sched.state.session_target_duration_s <= 40 * 60.0)

    def test_no_sleep_side_action_or_new_battle_past_0210(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot_with_schedule(Path(td), ScheduleConfig())
            sched = bot.scheduler

            # Delay clamping near 02:10
            t_020957 = self._ts(2026, 12, 29, 2, 9, 57)
            t_021000 = self._ts(2026, 12, 29, 2, 10, 0)
            self.assertAlmostEqual(sched.clamp_delay_to_active_window(9.0, now_ts=t_020957), 3.0, delta=0.1)
            self.assertEqual(sched.clamp_delay_to_active_window(9.0, now_ts=t_021000), 0.0)

            # sleep_human at 02:10 must NOT sleep
            slept = sched.sleep_human(multiplier=1.0, now_ts=t_021000)
            self.assertEqual(slept, 0.0)

            # Random side-action suppressed near 02:10 & during rest even if prob=1.0
            sched.config.random_side_action_prob = 1.0
            self.assertFalse(sched.should_do_random_side_action(now_ts=self._ts(2026, 12, 29, 2, 9, 55)))
            self.assertFalse(sched.should_do_random_side_action(now_ts=t_021000))
            self.assertTrue(sched.should_do_random_side_action(now_ts=self._ts(2026, 12, 29, 1, 30, 0)))

            # Mid-cycle guard: if active window closes before starting a new battle, do NOT engage
            bot.scheduler.is_within_active_hours = lambda now_ts=None: False  # type: ignore[method-assign]
            engage_calls = []
            bot._engage_encounter_group = lambda *a, **kw: engage_calls.append(a) or {}  # type: ignore[method-assign]
            bot.client.get_world = lambda cid: {"character": {}, "adventureEntities": []}  # type: ignore[method-assign]
            ch = {
                "id": "char-1",
                "name": "HeroMain",
                "level": 9,
                "hp": 160,
                "maxHp": 160,
                "energy": 800,
                "currentMapId": "MW-01",
                "position": {"x": 5, "y": 5},
                "availableEncounters": [{
                    "id": "enc-1",
                    "encounterType": "reed_slime",
                    "level": 1,
                    "size": 1,
                    "enemyEncounterTypes": ["reed_slime"],
                }],
            }
            plan = ActionPlan(kind="hunt", target_map_id="MW-01", monster_id="reed_slime", reason="test")
            out = bot._execute_action_plan(ch, plan, "air", {"agility": 20})
            self.assertEqual(out.get("status"), "paused_outside_active_hours")
            self.assertFalse(out.get("battle_fought"))
            self.assertEqual(len(engage_calls), 0)

    def test_legacy_state_break_past_0210_and_env_compat(self) -> None:
        from bot.config import parse_hhmm

        # Legacy scheduler_state.json matching production schema from 2026-12-28 22:41
        with tempfile.TemporaryDirectory() as td:
            sp = Path(td) / "scheduler_state.json"
            sp.write_text(json.dumps({
                "session_started_at": self._ts(2026, 12, 28, 22, 41, 17),
                "session_target_duration_s": 1349.0,
                "break_until": self._ts(2026, 12, 28, 22, 22, 20),
                "total_sessions_today": 8,
                "last_active_date": "2026-12-28",
                "last_action_at": self._ts(2026, 12, 28, 22, 41, 17),
            }))
            sched = HumanScheduler(ScheduleConfig(), state_path=sp, rng=random.Random(3))
            t_0020 = self._ts(2026, 12, 29, 0, 20, 0)
            ok, reason = sched.can_play(now_ts=t_0020)
            self.assertTrue(ok, f"Legacy state should recover cleanly at 00:20, got: {reason}")
            self.assertEqual(sched.state.last_active_date, "2026-12-29")
            self.assertEqual(sched.state.total_sessions_today, 1)

            # Break extending past 02:10 (e.g. break_until = 02:14) must block at 02:06 & 02:10, recover at 07:10
            sched.state.session_started_at = 0.0
            sched.state.session_target_duration_s = 0.0
            sched.state.break_until = self._ts(2026, 12, 29, 2, 14, 0)
            sched.save_state()

            ok_0206, r_0206 = sched.can_play(now_ts=self._ts(2026, 12, 29, 2, 6, 0))
            self.assertFalse(ok_0206)
            self.assertIn("on_human_break", r_0206)

            ok_0210, r_0210 = sched.can_play(now_ts=self._ts(2026, 12, 29, 2, 10, 0))
            self.assertFalse(ok_0210)
            self.assertIn("outside_active_hours", r_0210)

            ok_0710, r_0710 = sched.can_play(now_ts=self._ts(2026, 12, 29, 7, 10, 0))
            self.assertTrue(ok_0710, f"Expected auto-recovery at 07:10, got: {r_0710}")

        # Backward compatibility for hour-only ScheduleConfig constructors & parse_hhmm
        old_day = ScheduleConfig(active_start_hour=8, active_end_hour=23)
        self.assertEqual((old_day.active_start_hour, old_day.active_start_minute), (8, 0))
        self.assertEqual((old_day.active_end_hour, old_day.active_end_minute), (23, 0))
        all_day = ScheduleConfig(active_start_hour=0, active_end_hour=24)
        self.assertTrue(all_day.is_full_day())
        self.assertEqual(parse_hhmm("07:10"), (7, 10))
        self.assertEqual(parse_hhmm("02:10"), (2, 10))
        self.assertEqual(parse_hhmm("24:00"), (24, 0))
        with self.assertRaises(ValueError):
            parse_hhmm("25:00")
        with self.assertRaises(ValueError):
            parse_hhmm("07:60")

        # BotConfig.from_env() supports HH:MM and hour/minute env vars
        saved_env = {k: os.environ.get(k) for k in (
            "DAWNGLASS_ACTIVE_START", "DAWNGLASS_ACTIVE_END",
            "DAWNGLASS_ACTIVE_START_HOUR", "DAWNGLASS_ACTIVE_START_MINUTE",
            "DAWNGLASS_ACTIVE_END_HOUR", "DAWNGLASS_ACTIVE_END_MINUTE",
        )}
        try:
            for k in saved_env:
                os.environ.pop(k, None)
            os.environ["DAWNGLASS_ACTIVE_START"] = "07:10"
            os.environ["DAWNGLASS_ACTIVE_END"] = "02:10"
            cfg_hhmm = BotConfig.from_env()
            self.assertEqual(cfg_hhmm.schedule.active_window_str(), "07:10-02:10")

            os.environ.pop("DAWNGLASS_ACTIVE_START")
            os.environ.pop("DAWNGLASS_ACTIVE_END")
            os.environ["DAWNGLASS_ACTIVE_START_HOUR"] = "8"
            os.environ["DAWNGLASS_ACTIVE_END_HOUR"] = "23"
            cfg_legacy = BotConfig.from_env()
            self.assertEqual(cfg_legacy.schedule.active_window_str(), "08:00-23:00")
        finally:
            for k, v in saved_env.items():
                if v is None:
                    os.environ.pop(k, None)
                else:
                    os.environ[k] = v

    def test_timer_oncalendar_ticks_never_fall_in_rest_window(self) -> None:
        # Verify the timer schedule 07..23:10,40 + 00..01:10,40 with RandomizedDelaySec=420 (7m)
        # never triggers in 02:10-07:09 VN even at maximum jitter, and always stays inside active hours.
        sched = HumanScheduler(ScheduleConfig(), rng=random.Random(9))
        max_jitter_min = 420 // 60  # 7 minutes
        hours_part1 = list(range(7, 24))
        hours_part2 = list(range(0, 2))
        minutes = [10, 40]
        ticks = [(h, m) for h in (hours_part1 + hours_part2) for m in minutes]
        self.assertEqual(len(ticks), 38)  # 19 active hours * 2 ticks/hr
        self.assertIn((7, 10), ticks)
        self.assertIn((1, 40), ticks)
        for h, m in ticks:
            for jitter in (0, max_jitter_min):
                total_m = h * 60 + m + jitter
                jh, jm = divmod(total_m, 60)
                ts = self._ts(2026, 12, 29, jh, jm, 0)
                self.assertTrue(
                    sched.is_within_active_hours(ts),
                    f"Timer tick {h:02d}:{m:02d} + {jitter}m jitter ({jh:02d}:{jm:02d}) fell into rest window!",
                )
                # Every tick + max jitter still leaves >= 20m before 02:10 so sessions can start cleanly
                self.assertGreaterEqual(
                    sched.active_window_remaining_seconds(ts),
                    20 * 60.0,
                    f"Tick {jh:02d}:{jm:02d} leaves <20m before 02:10",
                )

        # Verify actual user timer unit file matches expected OnCalendar & safety settings
        timer_path = Path.home() / ".config" / "systemd" / "user" / "dawnglass-bot.timer"
        if timer_path.exists():
            txt = timer_path.read_text(encoding="utf-8")
            self.assertIn("OnCalendar=*-*-* 07..23:10,40:00", txt)
            self.assertIn("OnCalendar=*-*-* 00..01:10,40:00", txt)
            # V3.3: RandomizedDelaySec <= 420 (180s = 3m jitter) & Persistent=true for fast active-window reboot recovery
            delay_lines = [ln.strip() for ln in txt.splitlines() if ln.strip().startswith("RandomizedDelaySec=")]
            self.assertEqual(len(delay_lines), 1)
            self.assertLessEqual(int(delay_lines[0].split("=", 1)[1]), 420)
            self.assertIn("Persistent=true", txt)
            self.assertIn("Unit=dawnglass-bot.service", txt)
            self.assertNotIn("08..22", txt)

        # Verify run_bot.sh neutralizes legacy 8/23 env pair from dawnglass-bot.service
        run_sh = Path("/home/user/.hermes/cache/scratch/dawn-glass/bot/run_bot.sh")
        if run_sh.exists():
            sh_txt = run_sh.read_text(encoding="utf-8")
            self.assertIn("unset DAWNGLASS_ACTIVE_START_HOUR", sh_txt)
            self.assertIn("unset DAWNGLASS_ACTIVE_END_HOUR", sh_txt)


class TestClaimPathAndGracefulSessionFix(unittest.TestCase):
    """Offline tests for BFS NPC approach, MW-06 river reroute, cooldown fallback, and graceful session exit."""

    def _make_bot(self, tmp_dir: Path, sched_cfg: Optional[ScheduleConfig] = None) -> DawnGlassBot:
        tmp_dir.mkdir(parents=True, exist_ok=True)
        sec_path = tmp_dir / "account.json"
        sec_path.write_text(json.dumps({
            "email": "test@example.com",
            "password": "test-password",
            "registration_status": "wallet_registered",
            "wallet_address": "0x1111111111111111111111111111111111111111",
        }))
        os.chmod(sec_path, 0o600)
        sc = sched_cfg or ScheduleConfig(
            active_start_hour=0,
            active_end_hour=24,
            action_delay_min_s=0.0,
            action_delay_max_s=0.0,
            micro_pause_prob=0.0,
            random_side_action_prob=0.0,
            skip_tick_prob=0.0,
        )
        cfg = BotConfig(
            secrets_path=sec_path,
            session_path=tmp_dir / "session.json",
            state_dir=tmp_dir / "state",
            logs_dir=tmp_dir / "logs",
            schedule=sc,
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0, now_ts=None: 0.0  # type: ignore[method-assign]
        bot.client.wait_movement_ready = lambda char_id, extra_jitter_s=0.0: 0.0  # type: ignore[method-assign]
        return bot

    @staticmethod
    def _mw06_return_char(pos: dict[str, int], *, map_id: str = "MW-06") -> dict[str, Any]:
        return {
            "id": "char-mw06",
            "name": "HeroMain",
            "classId": "farstrider",
            "level": 9,
            "xp": 798,
            "gold": 159,
            "hp": 155,
            "maxHp": 155,
            "derivedStats": {"maxHp": 155},
            "energy": 1000,
            "currentMapId": map_id,
            "position": dict(pos),
            "attributes": {"earth": 40, "fire": 0, "air": 0, "water": 0, "vitality": 0},
            "characterPoints": 0,
            "spellPoints": 0,
            "spellRanks": {},
            "knownSpellIds": ["farstrider_briar_pin"],
            "inventory": [],
            "bagUpgrades": 0,
            "questProgress": [["bent_lantern", "return", [1, 2]]],
            "adventureQuest": {"encounterGroups": []},
        }

    def test_npc_blocked_cell_uses_bfs_reachable_adjacent_and_claims(self) -> None:
        """NPC standing on blocked/wall-flanked tile -> BFS picks reachable adjacent cell, never moves onto blocked tile."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "char-mw06"
            bot._activate_character(cid)
            # NPC at (13, 13); block (13,13), (13,12), (12,13), and put a vertical wall at x=13 blocking easy north/west
            # Only (14, 13) and (13, 14) are free, and from (15, 13), (14, 13) is nearest BFS cell.
            char = self._mw06_return_char({"x": 15, "y": 13})
            # Inject extra blocked cells around (13, 13) via map_walkability for this test instance
            orig_blocked = set(bot.catalog.map_walkability["MW-06"]["blocked"])
            bot.catalog.map_walkability["MW-06"]["blocked"] = orig_blocked | {(13, 13), (13, 12), (12, 13)}

            moves: list[tuple[int, int]] = []
            interacts: list[str] = []
            claimed: list[str] = []

            def fake_move(c_id, x, y):
                moves.append((x, y))
                char["position"] = {"x": x, "y": y}
                return {"character": dict(char)}

            def fake_interact(c_id, eid):
                interacts.append(eid)
                return {"character": dict(char)}

            def fake_quest(c_id, action, qid):
                claimed.append(f"{action}:{qid}")
                updated = dict(char)
                updated["questProgress"] = [["bent_lantern", "complete", [1, 2]]]
                updated["gold"] = 259
                updated["xp"] = 2798
                return updated

            bot.client.world_move = fake_move  # type: ignore[method-assign]
            bot.client.world_interact = fake_interact  # type: ignore[method-assign]
            bot.client.quest_action = fake_quest  # type: ignore[method-assign]

            plan = ActionPlan(
                kind="claim_quest",
                target_map_id="MW-06",
                quest_id="bent_lantern",
                entity_id="rootglass_warden",
                entity_pos={"x": 13, "y": 13},
                adjacent=True,
                reason="Turn in bent_lantern",
            )
            world = {
                "character": dict(char),
                "adventureEntities": [
                    {"id": "rootglass_warden", "kind": "npc", "x": 13, "y": 13, "available": True}
                ],
            }
            out = bot._execute_action_plan(char, plan, "earth", {"earth": 40}, world=world)
            self.assertEqual(out["action"], "claim_quest")
            self.assertNotIn("status", out)
            # Must move straight to reachable free adjacent (14, 13) and NEVER attempt blocked tiles
            self.assertEqual(moves, [(14, 13)])
            self.assertEqual(interacts, ["rootglass_warden"])
            self.assertEqual(claimed, ["claim:bent_lantern"])

    def test_mw06_disconnected_river_peninsula_reroutes_and_claims(self) -> None:
        """Starting stuck on MW-06 (0,20) river bank -> detects BFS disconnection, reroutes via MW-18->MW-06(23,12), claims."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "char-mw06"
            bot._activate_character(cid)

            # Verify global route from LW-H0 to MW-06 avoids the dead-end MW-17 -> MW-06 (0,20) entrance
            path_from_hub = bot.catalog.shortest_map_path("LW-H0", "MW-06")
            self.assertNotIn("MW-17", path_from_hub)
            self.assertEqual(path_from_hub[-2:], ["MW-18", "MW-06"])

            # Verify from MW-06 (0,20) to rootglass_warden (13,13), BFS finds 0 direct cells and 6-hop reroute
            cands_from_bank = bot.catalog.choose_reachable_cells(
                "MW-06", {"x": 13, "y": 13}, current_pos={"x": 0, "y": 20}, adjacent=True
            )
            self.assertEqual(cands_from_bank, [])
            reroute = bot.catalog.shortest_map_route(
                "MW-06", "MW-06", start_pos={"x": 0, "y": 20}, goal_pos={"x": 13, "y": 13}, adjacent=True
            )
            self.assertIsNotNone(reroute)
            assert reroute is not None
            self.assertEqual([h["to_map"] for h in reroute], ["MW-17", "MW-02", "MW-03", "MW-05", "MW-18", "MW-06"])

            # Simulate full _execute_action_plan from MW-06 (0,20)
            char = self._mw06_return_char({"x": 0, "y": 20})
            traveled_hops: list[tuple[str, str]] = []
            moves: list[tuple[str, int, int]] = []
            interacts: list[tuple[str, str]] = []
            claimed: list[str] = []

            def fake_travel(c_id, cur_m, tgt_m, catalog, current_pos=None, on_hop=None, goal_pos=None, goal_adjacent=False):
                route = catalog.shortest_map_route(cur_m, tgt_m, start_pos=current_pos, goal_pos=goal_pos, adjacent=goal_adjacent)
                self.assertTrue(route)
                for h in route:
                    traveled_hops.append((h["from_map"], h["to_map"]))
                    char["currentMapId"] = h["to_map"]
                    char["position"] = dict(h["dest_pos"])
                    if on_hop:
                        on_hop({"character": dict(char)})
                return {"character": dict(char), "hops": len(route)}

            bot.client.travel_to_map = fake_travel  # type: ignore[method-assign]
            bot.client.get_world = lambda c_id: {  # type: ignore[method-assign]
                "character": dict(char),
                "adventureEntities": [
                    {"id": "rootglass_warden", "kind": "npc", "x": 13, "y": 13, "available": True}
                ],
            }
            bot.client.world_move = lambda c_id, x, y: (  # type: ignore[method-assign]
                moves.append((char["currentMapId"], x, y))
                or char.__setitem__("position", {"x": x, "y": y})
                or {"character": dict(char)}
            )
            bot.client.world_interact = lambda c_id, eid: (  # type: ignore[method-assign]
                interacts.append((char["currentMapId"], eid)) or {"character": dict(char)}
            )
            bot.client.quest_action = lambda c_id, act, qid: (  # type: ignore[method-assign]
                claimed.append(f"{act}:{qid}")
                or dict(char, questProgress=[["bent_lantern", "complete", [1, 2]]], gold=259)
            )

            plan = ActionPlan(
                kind="claim_quest",
                target_map_id="MW-06",
                quest_id="bent_lantern",
                entity_id="rootglass_warden",
                entity_pos={"x": 13, "y": 13},
                adjacent=True,
                reason="Turn in bent_lantern",
            )
            out = bot._execute_action_plan(char, plan, "earth", {"earth": 40}, world=bot.client.get_world(cid))
            self.assertEqual(out["action"], "claim_quest")
            self.assertNotIn("status", out)
            self.assertEqual([dst for _, dst in traveled_hops], ["MW-17", "MW-02", "MW-03", "MW-05", "MW-18", "MW-06"])
            self.assertEqual(len(moves), 1)
            self.assertEqual(moves[0][0], "MW-06")
            self.assertEqual(abs(moves[0][1] - 13) + abs(moves[0][2] - 13), 1)
            self.assertEqual(interacts, [("MW-06", "rootglass_warden")])
            self.assertEqual(claimed, ["claim:bent_lantern"])

    def test_no_path_first_candidate_recovers_via_other_neighbor_and_refresh_without_spam(self) -> None:
        """Server returns 'No path reaches that cell.' on first candidate -> tries other adjacent cell / refreshes & claims."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "char-mw06"
            bot._activate_character(cid)
            char = self._mw06_return_char({"x": 15, "y": 13})

            # Case A: server rejects first adjacent (14,13) with No path, succeeds on second adjacent (13,12)
            attempted: list[tuple[int, int]] = []
            claimed: list[str] = []

            def flaky_move(c_id, x, y):
                attempted.append((x, y))
                if (x, y) == (14, 13):
                    raise ColyseusCommandError("No path reaches that cell.")
                char["position"] = {"x": x, "y": y}
                return {"character": dict(char)}

            bot.client.world_move = flaky_move  # type: ignore[method-assign]
            bot.client.world_interact = lambda c_id, eid: {"character": dict(char)}  # type: ignore[method-assign]
            bot.client.quest_action = lambda c_id, act, qid: (  # type: ignore[method-assign]
                claimed.append(f"{act}:{qid}")
                or dict(char, questProgress=[["bent_lantern", "complete", [1, 2]]])
            )

            plan = ActionPlan(
                kind="claim_quest",
                target_map_id="MW-06",
                quest_id="bent_lantern",
                entity_id="rootglass_warden",
                entity_pos={"x": 13, "y": 13},
                adjacent=True,
                reason="Turn in bent_lantern",
            )
            out = bot._execute_action_plan(
                char, plan, "earth", {"earth": 40},
                world={"character": dict(char), "adventureEntities": [{"id": "rootglass_warden", "kind": "npc", "x": 13, "y": 13}]},
            )
            self.assertEqual(out["action"], "claim_quest")
            self.assertNotIn("status", out)
            self.assertEqual(attempted[0], (14, 13))
            self.assertEqual(len(attempted), 2)
            self.assertNotEqual(attempted[0], attempted[1])  # Never spams same cell
            self.assertEqual(claimed, ["claim:bent_lantern"])

            # Case B: first approach fails completely (dynamic obstacle), refresh world reveals updated live NPC pos -> succeeds
            char2 = self._mw06_return_char({"x": 15, "y": 13})
            refresh_calls = {"n": 0}
            move_calls_b: list[tuple[int, int]] = []
            claimed.clear()

            def dynamic_move(c_id, x, y):
                move_calls_b.append((x, y))
                if refresh_calls["n"] == 0:
                    raise ColyseusCommandError("No path reaches that cell.")
                char2["position"] = {"x": x, "y": y}
                return {"character": dict(char2)}

            def refresh_world(c_id):
                refresh_calls["n"] += 1
                # NPC live position moved to (15, 11) where (15, 12) is reachable
                return {
                    "character": dict(char2),
                    "adventureEntities": [{"id": "rootglass_warden", "kind": "npc", "x": 15, "y": 11}],
                }

            bot.client.world_move = dynamic_move  # type: ignore[method-assign]
            bot.client.get_world = refresh_world  # type: ignore[method-assign]
            ok_b, _, _, err_b = bot._approach_entity_resilient(
                char2,
                "rootglass_warden",
                {"x": 13, "y": 13},
                adjacent=True,
                world={"character": dict(char2), "adventureEntities": [{"id": "rootglass_warden", "kind": "npc", "x": 13, "y": 13}]},
                retry_backoff_s=0.0,
            )
            self.assertTrue(ok_b, f"Expected recovery after world refresh, got err={err_b}")
            self.assertEqual(refresh_calls["n"], 1)
            self.assertEqual(move_calls_b[-1], (15, 12))
            self.assertLessEqual(len(move_calls_b), 5)

    def test_all_adjacent_unreachable_defers_quest_on_cooldown_fallbacks_and_retries_after_expiry(self) -> None:
        """All NPC adjacent tiles unreachable -> per-char cooldown (no abandon), fallback plan, retries & succeeds after cooldown."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "char-mw06"
            bot._activate_character(cid)
            char = self._mw06_return_char({"x": 15, "y": 13})
            # Add a safe roaming encounter on MW-06 so fallback can pick hunt cleanly
            char["adventureQuest"]["encounterGroups"] = [{
                "id": "roaming-glasswing_prism-mw-06-safe",
                "mapId": "MW-06",
                "encounterType": "glasswing_prism",
                "enemyEncounterTypes": ["glasswing_prism"],
                "size": 1,
                "position": {"x": 16, "y": 14},
                "respawnAt": 0,
            }]
            # Completely enclose NPC (13,13) with blocked walls on all 4 sides
            orig_blocked = set(bot.catalog.map_walkability["MW-06"]["blocked"])
            bot.catalog.map_walkability["MW-06"]["blocked"] = orig_blocked | {
                (13, 13), (13, 12), (14, 13), (13, 14), (12, 13),
            }

            moves: list[tuple[int, int]] = []
            claimed: list[str] = []
            hunts_executed: list[str] = []

            bot.client.login = lambda prefer_browser=True: None  # type: ignore[method-assign]
            bot.client.list_characters = lambda: [dict(char)]  # type: ignore[method-assign]
            bot.client.get_character = lambda c_id: dict(char)  # type: ignore[method-assign]
            bot.client.get_battle = lambda c_id: (_ for _ in ()).throw(ApiHttpError(404, "GET", "/v1/battles", "none"))  # type: ignore[method-assign]
            bot.client.get_world = lambda c_id: {  # type: ignore[method-assign]
                "character": dict(char),
                "adventureEntities": [{"id": "rootglass_warden", "kind": "npc", "x": 13, "y": 13, "available": True}],
            }
            bot.client.world_move = lambda c_id, x, y: (  # type: ignore[method-assign]
                moves.append((x, y)) or char.__setitem__("position", {"x": x, "y": y}) or {"character": dict(char)}
            )
            bot.client.world_interact = lambda c_id, eid: {"character": dict(char)}  # type: ignore[method-assign]
            bot.client.quest_action = lambda c_id, act, qid: (  # type: ignore[method-assign]
                claimed.append(f"{act}:{qid}")
                or char.__setitem__("questProgress", [["bent_lantern", "complete", [1, 2]]])
                or dict(char)
            )
            bot._maybe_town_hub = lambda ch, elem: None  # type: ignore[method-assign]
            bot._optimize_inventory_and_gold = lambda ch, elem: None  # type: ignore[method-assign]
            bot._claim_ready_achievements = lambda c_id, ch: []  # type: ignore[method-assign]

            orig_exec = bot._execute_action_plan

            def wrapped_exec(ch, plan, elem, attrs, *, world=None):
                if plan.kind in ("hunt", "gather"):
                    hunts_executed.append(plan.kind)
                    return {"action": plan.kind, "battle_fought": False}
                return orig_exec(ch, plan, elem, attrs, world=world)

            bot._execute_action_plan = wrapped_exec  # type: ignore[method-assign]

            # Cycle 1: claim_quest detects 0 reachable cells -> NEVER calls world_move -> defers bent_lantern -> falls back!
            res1 = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(res1["status"], "ok")
            self.assertEqual(moves, [])  # Never spammed world.move to blocked cells
            self.assertEqual(claimed, [])
            self.assertIn(res1["plan_kind"], ("hunt", "gather"))
            self.assertTrue(hunts_executed)
            # Quest still in "return" (NOT abandoned) and deferred in per-char state
            self.assertEqual(char["questProgress"][0][1], "return")
            self.assertIn("bent_lantern", bot._active_blocked_quests())
            self.assertEqual(bot.state.data["quest_blocked_reason"].get("bent_lantern"), "npc_unreachable")

            # Cycle 2 (still within cooldown): planner skips bent_lantern directly without even trying claim_quest
            hunts_executed.clear()
            res2 = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(res2["status"], "ok")
            self.assertIn(res2["plan_kind"], ("hunt", "gather"))

            # Expire cooldown AND restore normal MW-06 walkability -> Cycle 3 retries claim_quest and succeeds!
            bot.state.update(quest_blocked_until={"bent_lantern": int(time.time()) - 5})
            bot._save_active_char_state()
            bot.catalog.map_walkability["MW-06"]["blocked"] = orig_blocked
            res3 = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(res3["status"], "ok")
            self.assertEqual(res3["plan_kind"], "claim_quest")
            self.assertEqual(claimed, ["claim:bent_lantern"])
            self.assertEqual(moves, [(14, 13)])
            self.assertNotIn("bent_lantern", bot._active_blocked_quests())

    def test_session_graceful_end_on_path_errors_and_active_window_break_clamp(self) -> None:
        """Repeated 'No path'/transient errors or unexpected errors emit session_ended + break_until and exit 0 (never exit 1)."""
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            # 1) Repeated ColyseusCommandError('No path reaches that cell.') hits threshold -> graceful end, exit 0, break recorded
            bot = self._make_bot(td_path / "case1", ScheduleConfig(
                active_start_hour=7, active_start_minute=10,
                active_end_hour=2, active_end_minute=10,
                min_break_minutes=5.0, max_break_minutes=15.0,
            ))
            tz = ZoneInfo("Asia/Ho_Chi_Minh")
            t_0050 = datetime.datetime(2026, 12, 29, 0, 50, 0, tzinfo=tz).timestamp()

            # Simulate active session at 00:50 VN (plenty of time before 02:10)
            ok_start, _ = bot.scheduler.can_play(now_ts=t_0050)
            self.assertTrue(ok_start)
            self.assertGreater(bot.scheduler.state.session_started_at, 0.0)

            orig_can_play = bot.scheduler.can_play
            orig_end_break = bot.scheduler.end_session_with_break
            bot.scheduler.can_play = lambda now_ts=None, mutate=True: orig_can_play(now_ts=t_0050, mutate=mutate)  # type: ignore[method-assign]
            bot.scheduler.end_session_with_break = lambda **kw: orig_end_break(now_ts=t_0050, **kw)  # type: ignore[method-assign]
            bot.scheduler.clamp_delay_to_active_window = lambda d, now_ts=None: 0.0  # type: ignore[method-assign]

            calls = {"n": 0}

            def always_no_path(*, allow_idle_skip=True):
                calls["n"] += 1
                raise ColyseusCommandError("No path reaches that cell.")

            bot.run_single_cycle = always_no_path  # type: ignore[method-assign]
            with mock.patch("time.sleep", return_value=None):
                rc, payload = bot.run_session_loop(allow_idle_skip=False, max_transient_errors=3)

            self.assertEqual(rc, 0)
            self.assertEqual(calls["n"], 3)
            self.assertEqual(payload["status"], "session_ended")
            self.assertEqual(payload["reason"], "transient_error_threshold")
            self.assertEqual(bot.scheduler.state.session_started_at, 0.0)
            self.assertEqual(bot.scheduler.state.session_target_duration_s, 0.0)
            self.assertTrue(t_0050 + 300.0 <= bot.scheduler.state.break_until <= t_0050 + 900.0)
            # Persisted to scheduler_state.json and emitted session_ended to bot_events.jsonl
            sched_disk = json.loads((td_path / "case1" / "state" / "scheduler_state.json").read_text())
            self.assertEqual(sched_disk["session_started_at"], 0.0)
            self.assertAlmostEqual(sched_disk["break_until"], bot.scheduler.state.break_until, delta=0.5)
            events = [json.loads(line) for line in (td_path / "case1" / "logs" / "bot_events.jsonl").read_text().splitlines() if line.strip()]
            ended_evs = [e for e in events if e.get("event") == "session_ended"]
            self.assertEqual(len(ended_evs), 1)
            self.assertEqual(ended_evs[0]["reason"], "transient_error_threshold")
            self.assertGreater(ended_evs[0]["break_until"], t_0050)

            # 2) Break clamping near 02:10 VN: at 02:07 VN, break_until MUST NOT exceed 02:10 VN!
            t_0207 = datetime.datetime(2026, 12, 29, 2, 7, 0, tzinfo=tz).timestamp()
            t_0210 = datetime.datetime(2026, 12, 29, 2, 10, 0, tzinfo=tz).timestamp()
            t_0215 = datetime.datetime(2026, 12, 29, 2, 15, 0, tzinfo=tz).timestamp()
            sched2 = HumanScheduler(
                ScheduleConfig(active_start_hour=7, active_start_minute=10, active_end_hour=2, active_end_minute=10),
                state_path=td_path / "sched_clamp.json",
                rng=random.Random(7),
            )
            sched2.state.session_started_at = t_0207 - 600
            sched2.state.session_target_duration_s = 1200
            brk_0207 = sched2.end_session_with_break(now_ts=t_0207)
            self.assertEqual(sched2.state.session_started_at, 0.0)
            self.assertLessEqual(brk_0207["break_until"], t_0210 + 0.5)
            self.assertAlmostEqual(brk_0207["break_seconds"], 180, delta=1)

            # Outside active window (02:15 VN) -> clears session & break_until = 0.0 cleanly
            brk_0215 = sched2.end_session_with_break(now_ts=t_0215)
            self.assertTrue(brk_0215["outside_active_hours"])
            self.assertEqual(sched2.state.break_until, 0.0)

            # 3) Unexpected runtime exception inside session -> logs cycle_error + session_ended + break_until + exit 0
            bot3 = self._make_bot(td_path / "case3", ScheduleConfig(
                active_start_hour=7, active_start_minute=10, active_end_hour=2, active_end_minute=10,
            ))
            orig_cp3 = bot3.scheduler.can_play
            orig_eb3 = bot3.scheduler.end_session_with_break
            bot3.scheduler.can_play = lambda now_ts=None, mutate=True: orig_cp3(now_ts=t_0050, mutate=mutate)  # type: ignore[method-assign]
            bot3.scheduler.end_session_with_break = lambda **kw: orig_eb3(now_ts=t_0050, **kw)  # type: ignore[method-assign]
            bot3.run_single_cycle = lambda allow_idle_skip=True: (_ for _ in ()).throw(RuntimeError("unexpected glitch"))  # type: ignore[method-assign]
            rc3, payload3 = bot3.run_session_loop(allow_idle_skip=False)
            self.assertEqual(rc3, 0)
            self.assertEqual(payload3["status"], "session_ended")
            self.assertEqual(payload3["reason"], "unexpected_session_error")
            self.assertGreater(bot3.scheduler.state.break_until, t_0050)
            self.assertEqual(bot3.scheduler.state.session_started_at, 0.0)

            # 4) Fatal auth/blocker exception still propagates (preserves existing exit 2 blocker flow)
            bot4 = self._make_bot(td_path / "case4")
            bot4.run_single_cycle = lambda allow_idle_skip=True: (_ for _ in ()).throw(WalletTurnstileRegistrationBlocker("turnstile"))  # type: ignore[method-assign]
            with self.assertRaises(WalletTurnstileRegistrationBlocker):
                bot4.run_session_loop(allow_idle_skip=False)


class TestSessionContinuityAndDashboardSync(unittest.TestCase):
    """Offline tests for continuous --day-loop (session<->break), 02:10 rest stop, lock isolation, and dashboard sync."""

    def _ts(self, y: int, m: int, d: int, hh: int, mm: int, ss: int = 0) -> float:
        tz = ZoneInfo("Asia/Ho_Chi_Minh")
        return datetime.datetime(y, m, d, hh, mm, ss, tzinfo=tz).timestamp()

    def _make_day_bot(
        self,
        tmp_dir: Path,
        *,
        clock_ref: list[float],
        sched_cfg: Optional[ScheduleConfig] = None,
        seed: int = 42,
    ) -> DawnGlassBot:
        tmp_dir.mkdir(parents=True, exist_ok=True)
        sec_path = tmp_dir / "account.json"
        sec_path.write_text(json.dumps({
            "email": "cont@test.local",
            "password": "pw",
            "registration_status": "wallet_registered",
            "wallet_address": "0x1111111111111111111111111111111111111111",
        }))
        os.chmod(sec_path, 0o600)
        sc = sched_cfg or ScheduleConfig(
            active_start_hour=7,
            active_start_minute=10,
            active_end_hour=2,
            active_end_minute=10,
            min_session_minutes=20.0,
            max_session_minutes=40.0,
            min_break_minutes=5.0,
            max_break_minutes=15.0,
            action_delay_min_s=0.0,
            action_delay_max_s=0.0,
            micro_pause_prob=0.0,
            random_side_action_prob=0.0,
            skip_tick_prob=0.0,
        )
        cfg = BotConfig(
            secrets_path=sec_path,
            session_path=tmp_dir / "session.json",
            state_dir=tmp_dir / "state",
            logs_dir=tmp_dir / "logs",
            schedule=sc,
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler = HumanScheduler(
            sc,
            state_path=cfg.state_dir / "scheduler_state.json",
            rng=random.Random(seed),
            clock=lambda: clock_ref[0],
        )
        bot.client.close = lambda: None  # type: ignore[method-assign]
        return bot

    def test_day_loop_multi_cycle_exact_break_handoff_and_20_40m_5_15m_bounds(self) -> None:
        """Hết break_until -> session kế bắt đầu đúng mốc (không chờ timer 30m); 3 chu kỳ liên tiếp đúng 20-40m / 5-15m."""
        with tempfile.TemporaryDirectory() as td:
            clock_ref = [self._ts(2026, 12, 29, 10, 0, 0)]
            bot = self._make_day_bot(Path(td), clock_ref=clock_ref, seed=101)

            session_starts: list[float] = []
            session_targets: list[float] = []
            recorded_breaks: list[tuple[float, float]] = []

            def fake_cycle(*, allow_idle_skip=True):
                # Record start timestamp & target duration on first cycle of each session
                st = bot.scheduler.state
                if not session_starts or abs(st.session_started_at - session_starts[-1]) > 0.5:
                    session_starts.append(st.session_started_at)
                    session_targets.append(st.session_target_duration_s)
                # Advance virtual clock by 60s per cycle
                clock_ref[0] += 60.0
                return {"status": "ok", "plan_kind": "hunt"}

            def fake_sleep(dt_s: float) -> None:
                clock_ref[0] += max(0.0, float(dt_s))

            bot.run_single_cycle = fake_cycle  # type: ignore[method-assign]
            rc, payload = bot.run_day_loop(
                allow_idle_skip=False,
                max_sessions=3,
                break_poll_chunk_s=30.0,
                clock=lambda: clock_ref[0],
                sleeper=fake_sleep,
            )
            self.assertEqual(rc, 0)
            self.assertEqual(payload["status"], "day_loop_ended")
            self.assertEqual(payload["reason"], "max_sessions_reached")
            self.assertEqual(payload["sessions"], 3)
            self.assertEqual(len(session_starts), 3)

            # Verify every session duration is in [20m, 40m]
            for dur_s in session_targets:
                self.assertGreaterEqual(dur_s, 20 * 60.0 - 0.1)
                self.assertLessEqual(dur_s, 40 * 60.0 + 0.1)

            # Verify break_wait_started / break_wait_finished events and exact handoff at break_until
            events = [
                json.loads(line)
                for line in (Path(td) / "logs" / "bot_events.jsonl").read_text().splitlines()
                if line.strip()
            ]
            wait_starts = [e for e in events if e.get("event") == "break_wait_started"]
            wait_ends = [e for e in events if e.get("event") == "break_wait_finished"]
            self.assertEqual(len(wait_starts), 2)
            self.assertEqual(len(wait_ends), 2)

            for idx, (ws, we) in enumerate(zip(wait_starts, wait_ends)):
                brk_until = float(ws["break_until"])
                actual_at = float(we["actual_at"])
                # Break wait wakes at exact break_until (zero extra 30-min timer lag)
                self.assertAlmostEqual(actual_at, brk_until, delta=0.5)
                # Next session starts right at break_until!
                self.assertAlmostEqual(session_starts[idx + 1], brk_until, delta=0.5)
                # Actual break length from previous session end is within [5m, 15m]
                prev_end = session_starts[idx] + session_targets[idx]
                brk_dur = brk_until - prev_end
                recorded_breaks.append((prev_end, brk_until))
                self.assertGreaterEqual(brk_dur, 5 * 60.0 - 0.5)
                self.assertLessEqual(brk_dur, 15 * 60.0 + 0.5)

            self.assertEqual(len(recorded_breaks), 2)

    def test_day_loop_overnight_stops_at_0210_clears_state_and_resumes_at_0710(self) -> None:
        """Runs across midnight 23:20 -> 02:10, stops cleanly with exit 0 + cleared state, rejects 02:10-07:09, resumes 07:10."""
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            clock_ref = [self._ts(2026, 12, 28, 23, 20, 0)]
            bot = self._make_day_bot(td_path, clock_ref=clock_ref, seed=7)
            t_midnight = self._ts(2026, 12, 29, 0, 0, 0)
            t_0210 = self._ts(2026, 12, 29, 2, 10, 0)

            seen_session_starts: list[float] = []

            def fake_cycle(*, allow_idle_skip=True):
                st = bot.scheduler.state
                if not seen_session_starts or abs(st.session_started_at - seen_session_starts[-1]) > 0.5:
                    seen_session_starts.append(st.session_started_at)
                # Advance 60s per cycle (clamped so we don't jump far past 02:10)
                clock_ref[0] += 60.0
                return {"status": "ok", "plan_kind": "hunt"}

            def fake_sleep(dt_s: float) -> None:
                clock_ref[0] += max(0.0, float(dt_s))

            bot.run_single_cycle = fake_cycle  # type: ignore[method-assign]
            rc, payload = bot.run_day_loop(
                allow_idle_skip=False,
                break_poll_chunk_s=30.0,
                clock=lambda: clock_ref[0],
                sleeper=fake_sleep,
            )
            self.assertEqual(rc, 0)
            self.assertEqual(payload["status"], "day_loop_ended")
            # Ran multiple sessions spanning across midnight (both Dec 28 and Dec 29)
            self.assertGreaterEqual(payload["sessions"], 3)
            self.assertTrue(any(ts < t_midnight for ts in seen_session_starts))
            self.assertTrue(any(ts >= t_midnight for ts in seen_session_starts))
            # Never started a session at/after 02:10 or with <20m left before 02:10
            for ts in seen_session_starts:
                self.assertLessEqual(ts, t_0210 - 20 * 60.0 + 1.0)
            # Clean state on disk (session & break cleared to 0.0)
            sched_disk = json.loads((td_path / "state" / "scheduler_state.json").read_text())
            self.assertEqual(sched_disk["session_started_at"], 0.0)
            self.assertEqual(sched_disk["session_target_duration_s"], 0.0)
            self.assertEqual(sched_disk["break_until"], 0.0)

            # During rest window (02:10, 04:30, 07:09:59): immediately exits 0 with 0 sessions
            for hh, mm, ss in [(2, 10, 0), (4, 30, 0), (7, 9, 59)]:
                clock_ref[0] = self._ts(2026, 12, 29, hh, mm, ss)
                rc_r, pay_r = bot.run_day_loop(
                    allow_idle_skip=False,
                    max_sessions=1,
                    clock=lambda: clock_ref[0],
                    sleeper=fake_sleep,
                )
                self.assertEqual(rc_r, 0)
                self.assertEqual(pay_r["sessions"], 0)
                self.assertIn("outside_active_hours", pay_r["reason"])

            # At 07:10:00: resumes cleanly and runs a fresh session!
            clock_ref[0] = self._ts(2026, 12, 29, 7, 10, 0)
            rc_m, pay_m = bot.run_day_loop(
                allow_idle_skip=False,
                max_sessions=1,
                clock=lambda: clock_ref[0],
                sleeper=fake_sleep,
            )
            self.assertEqual(rc_m, 0)
            self.assertEqual(pay_m["sessions"], 1)
            self.assertEqual(pay_m["reason"], "max_sessions_reached")

    def test_day_loop_crash_recovery_from_break_and_corrupt_state_resilience(self) -> None:
        """Process killed during break resumes from persisted break_until; corrupt scheduler_state.json recovers safely."""
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            t_1420 = self._ts(2026, 12, 29, 14, 20, 0)
            t_1423 = self._ts(2026, 12, 29, 14, 23, 0)
            t_1428 = self._ts(2026, 12, 29, 14, 28, 0)

            # Persist a mid-break state as if process died at 14:20 with break_until=14:28
            st_dir = td_path / "case_resume" / "state"
            st_dir.mkdir(parents=True, exist_ok=True)
            (st_dir / "scheduler_state.json").write_text(json.dumps({
                "session_started_at": 0.0,
                "session_target_duration_s": 0.0,
                "break_until": t_1428,
                "total_sessions_today": 4,
                "last_active_date": "2026-12-29",
                "last_action_at": t_1420,
            }))

            clock_ref = [t_1423]
            bot = self._make_day_bot(td_path / "case_resume", clock_ref=clock_ref, seed=19)
            started_at: list[float] = []

            def fake_cycle(*, allow_idle_skip=True):
                if not started_at:
                    started_at.append(clock_ref[0])
                clock_ref[0] += 120.0
                return {"status": "ok", "plan_kind": "hunt"}

            bot.run_single_cycle = fake_cycle  # type: ignore[method-assign]
            rc, payload = bot.run_day_loop(
                allow_idle_skip=False,
                max_sessions=1,
                break_poll_chunk_s=15.0,
                clock=lambda: clock_ref[0],
                sleeper=lambda dt_s: clock_ref.__setitem__(0, clock_ref[0] + max(0.0, dt_s)),
            )
            self.assertEqual(rc, 0)
            self.assertEqual(payload["sessions"], 1)
            self.assertEqual(len(started_at), 1)
            # Started right at 14:28 (honored the 5m remaining break after revival at 14:23!)
            self.assertAlmostEqual(started_at[0], t_1428, delta=0.5)

            # Test SIGTERM / stop_event during break preserves break_until for next watchdog revival
            stop_ev = threading.Event()
            clock_ref2 = [t_1423]
            (td_path / "case_stop" / "state").mkdir(parents=True, exist_ok=True)
            (td_path / "case_stop" / "state" / "scheduler_state.json").write_text(json.dumps({
                "session_started_at": 0.0,
                "session_target_duration_s": 0.0,
                "break_until": t_1428,
                "total_sessions_today": 2,
                "last_active_date": "2026-12-29",
                "last_action_at": t_1420,
            }))
            bot_stop = self._make_day_bot(td_path / "case_stop", clock_ref=clock_ref2, seed=21)

            def sleeper_trigger_stop(dt_s: float) -> None:
                clock_ref2[0] += dt_s
                stop_ev.set()

            rc_s, pay_s = bot_stop.run_day_loop(
                allow_idle_skip=False,
                break_poll_chunk_s=10.0,
                stop_event=stop_ev,
                clock=lambda: clock_ref2[0],
                sleeper=sleeper_trigger_stop,
            )
            self.assertEqual(rc_s, 0)
            self.assertEqual(pay_s["reason"], "stop_requested")
            # break_until preserved so revival still honors it
            self.assertAlmostEqual(bot_stop.scheduler.state.break_until, t_1428, delta=0.5)

            # Corrupt state recovery cases
            corrupt_samples = [
                "{not valid json!!!",
                json.dumps(["not", "a", "dict"]),
                json.dumps({
                    "session_started_at": t_1423 + 864000,
                    "session_target_duration_s": 9999999,
                    "break_until": t_1423 + 864000,
                    "total_sessions_today": -5,
                    "last_active_date": "2026-12-29",
                }),
                json.dumps({
                    "session_started_at": -100,
                    "session_target_duration_s": "nan",
                    "break_until": "inf",
                }),
            ]
            for idx, raw in enumerate(corrupt_samples):
                sp = td_path / f"corrupt_{idx}.json"
                sp.write_text(raw)
                sched = HumanScheduler(ScheduleConfig(), state_path=sp, rng=random.Random(idx + 1))
                ok, reason = sched.can_play(now_ts=t_1423)
                self.assertTrue(ok, f"Corrupt sample {idx} failed to recover: {reason}")
                self.assertEqual(reason, "active_session")
                self.assertGreater(sched.state.session_started_at, 0.0)
                self.assertEqual(sched.state.break_until, 0.0)

    def test_process_lock_blocks_parallel_process_and_units_configured_for_day_loop(self) -> None:
        """Two OS processes cannot run concurrently; duplicate start skips cleanly without corrupting active session."""
        import subprocess
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            lock_path = td_path / "state" / "bot.lock"
            lock_path.parent.mkdir(parents=True, exist_ok=True)
            ready_file = td_path / "locked.flag"

            # Spawn a child process that holds flock on lock_path until terminated
            holder_code = (
                "import fcntl, os, pathlib, sys, time\n"
                "lp = pathlib.Path(sys.argv[1])\n"
                "rf = pathlib.Path(sys.argv[2])\n"
                "fd = os.open(str(lp), os.O_CREAT | os.O_RDWR, 0o600)\n"
                "fp = os.fdopen(fd, 'r+')\n"
                "fcntl.flock(fp.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)\n"
                "fp.seek(0); fp.truncate(); fp.write(f'{os.getpid()}\\n'); fp.flush()\n"
                "rf.write_text('ready')\n"
                "time.sleep(15)\n"
            )
            proc = subprocess.Popen(
                [sys.executable, "-c", holder_code, str(lock_path), str(ready_file)],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            try:
                deadline = time.monotonic() + 5.0
                while not ready_file.exists() and time.monotonic() < deadline:
                    time.sleep(0.05)
                self.assertTrue(ready_file.exists(), "Lock holder child did not acquire lock in time")

                # Competing ProcessLock in this process must immediately fail non-blocking acquire
                competing = ProcessLock(lock_path)
                self.assertFalse(competing.acquire())

                # Verify CLI main(['--day-loop']) exits 0 cleanly without clobbering scheduler_state or raising error
                sched_file = td_path / "state" / "scheduler_state.json"
                sentinel = {"session_started_at": 1798480000.0, "session_target_duration_s": 1800.0, "break_until": 0.0}
                sched_file.write_text(json.dumps(sentinel))

                sec = td_path / "account.json"
                sec.write_text(json.dumps({"email": "x@test.local", "password": "pw"}))
                os.chmod(sec, 0o600)
                fake_cfg = BotConfig(
                    secrets_path=sec,
                    session_path=td_path / "session.json",
                    state_dir=td_path / "state",
                    logs_dir=td_path / "logs",
                )
                from bot import bot as bot_mod
                with mock.patch.object(BotConfig, "from_env", return_value=fake_cfg):
                    rc = bot_mod.main(["--day-loop"])
                self.assertEqual(rc, 0)
                # Sentinel scheduler_state untouched
                self.assertEqual(json.loads(sched_file.read_text()), sentinel)
                # Logged lock_busy as INFO (no ERROR spam)
                ev_lines = [json.loads(l) for l in (td_path / "logs" / "bot_events.jsonl").read_text().splitlines() if l.strip()]
                self.assertTrue(any(e.get("event") == "lock_busy" and e.get("level") == "INFO" for e in ev_lines))
                self.assertFalse(any(e.get("level") == "ERROR" for e in ev_lines))
            finally:
                proc.terminate()
                try:
                    proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait(timeout=3)

            # Once holder terminates, kernel auto-releases flock and new acquire succeeds immediately!
            lock_after = ProcessLock(lock_path)
            self.assertTrue(lock_after.acquire())
            lock_after.release()

        # Verify actual user systemd service & timer unit configuration
        svc_path = Path.home() / ".config" / "systemd" / "user" / "dawnglass-bot.service"
        if svc_path.exists():
            svc_txt = svc_path.read_text(encoding="utf-8")
            self.assertIn("Type=simple", svc_txt)
            self.assertIn("--day-loop", svc_txt)
            self.assertIn("DAWNGLASS_ACTIVE_START=07:10", svc_txt)
            self.assertIn("DAWNGLASS_ACTIVE_END=02:10", svc_txt)
            self.assertIn("SuccessExitStatus=0 2", svc_txt)
            self.assertIn("KillSignal=SIGTERM", svc_txt)
            self.assertNotIn("DAWNGLASS_ACTIVE_START_HOUR=8", svc_txt)
            self.assertNotIn("DAWNGLASS_ACTIVE_END_HOUR=23", svc_txt)

    def test_dashboard_board_view_phase_sync_and_backward_compatibility(self) -> None:
        """Dashboard compute_timer_phase & board_payload sync Lần chạy kế == Break đến in break phase and keep legacy keys."""
        import importlib.util
        from unittest import mock

        bv_path = Path.home() / ".hermes" / "harness" / "board_view.py"
        if not bv_path.exists():
            self.skipTest("board_view.py not present")
        spec = importlib.util.spec_from_file_location("board_view_test_mod", str(bv_path))
        assert spec is not None and spec.loader is not None
        bv = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(bv)

        # 1) Phase BREAK (in 07:10-02:10 VN, service active, break_until > now) -> next_session_at == break_until!
        t_now_active = self._ts(2026, 12, 29, 13, 20, 0)
        t_break = t_now_active + 480.0
        t_timer = t_now_active + 1320.0  # timer tick is 22m away, break is 8m away
        p_break = bv.compute_timer_phase(
            t_now_active,
            {"service": {"ActiveState": "active"}, "next_run": t_timer},
            {"session_started_at": 0.0, "session_target_duration_s": 0.0, "break_until": t_break},
            bot_pid_alive=True,
        )
        self.assertEqual(p_break["phase"], "break")
        self.assertEqual(p_break["next_session_at"], t_break)
        self.assertEqual(p_break["next_session_source"], "break_until")
        self.assertIn("break", p_break["next_session_label"].lower())

        # Also works if service is inactive in systemd but manual bot.lock process is alive
        p_break_manual = bv.compute_timer_phase(
            t_now_active,
            {"service": {"ActiveState": "inactive"}, "next_run": t_timer},
            {"session_started_at": 0.0, "session_target_duration_s": 0.0, "break_until": t_break},
            bot_pid_alive=True,
        )
        self.assertEqual(p_break_manual["phase"], "break")
        self.assertEqual(p_break_manual["next_session_at"], t_break)

        # 2) Phase SESSION (active window, service active, session running)
        p_sess = bv.compute_timer_phase(
            t_now_active,
            {"service": {"ActiveState": "active"}, "next_run": None},
            {"session_started_at": t_now_active - 300.0, "session_target_duration_s": 1800.0, "break_until": 0.0},
            bot_pid_alive=True,
        )
        self.assertEqual(p_sess["phase"], "session")
        self.assertIsNone(p_sess["next_session_at"])
        self.assertEqual(p_sess["next_session_source"], "active_session")
        self.assertAlmostEqual(p_sess["expected_session_end_at"], t_now_active + 1500.0, delta=0.5)

        # 3) Phase REST (outside 07:10-02:10 VN, e.g. 03:30 VN, service inactive)
        t_rest = self._ts(2026, 12, 29, 3, 30, 0)
        t_0713 = self._ts(2026, 12, 29, 7, 13, 0)
        p_rest = bv.compute_timer_phase(
            t_rest,
            {"service": {"ActiveState": "inactive"}, "next_run": t_0713},
            {"session_started_at": 0.0, "session_target_duration_s": 0.0, "break_until": 0.0},
            bot_pid_alive=False,
        )
        self.assertEqual(p_rest["phase"], "rest")
        self.assertFalse(p_rest["in_active_window"])
        self.assertEqual(p_rest["next_session_at"], t_0713)
        self.assertEqual(p_rest["next_session_source"], "rest_window")
        self.assertIn("02:10", p_rest["next_session_label"])
        self.assertIn("07:10", p_rest["next_session_label"])

        # 4) Phase IDLE (in active window, service inactive -> falls back to watchdog timer tick)
        p_idle = bv.compute_timer_phase(
            t_now_active,
            {"service": {"ActiveState": "inactive"}, "next_run": t_timer},
            {"session_started_at": 0.0, "session_target_duration_s": 0.0, "break_until": t_break},
            bot_pid_alive=False,
        )
        self.assertEqual(p_idle["phase"], "idle")
        self.assertEqual(p_idle["next_session_at"], t_timer)
        self.assertEqual(p_idle["next_session_source"], "systemd_timer")

        # 5) Active session finishing right past 02:10 -> active_session_closing
        t_021020 = self._ts(2026, 12, 29, 2, 10, 20)
        p_closing = bv.compute_timer_phase(
            t_021020,
            {"service": {"ActiveState": "active"}, "next_run": None},
            {"session_started_at": t_021020 - 1200.0, "session_target_duration_s": 1200.0, "break_until": 0.0},
            bot_pid_alive=True,
        )
        self.assertEqual(p_closing["phase"], "session")
        self.assertEqual(p_closing["next_session_source"], "active_session_closing")

        # 6) Full board_payload() backward compatibility with mocked state dir
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            st_dir = td_path / "state"
            st_dir.mkdir(parents=True, exist_ok=True)
            (st_dir / "characters").mkdir(parents=True, exist_ok=True)
            logs_path = td_path / "bot_events.jsonl"
            logs_path.write_text(
                json.dumps({"ts": "2026-12-29T06:19:00+00:00", "level": "INFO", "event": "break_wait_started", "break_seconds": 480, "sessions_completed": 2}) + "\n"
            )
            (st_dir / "bot_state.json").write_text(json.dumps({
                "active_character_id": "char-12345678",
                "active_character_name": "HeroMain",
                "last_level": 10,
                "last_gold": 500,
                "last_hp": 160,
                "last_max_hp": 160,
                "last_energy": 900,
                "last_map_id": "MW-06",
            }))
            (st_dir / "account_state.json").write_text(json.dumps({
                "main_character_id": "char-12345678",
                "alt_character_ids": [],
                "daily_sessions_by_char": {"2026-12-29": {"char-12345678": 2}},
            }))
            (st_dir / "scheduler_state.json").write_text(json.dumps({
                "session_started_at": 0.0,
                "session_target_duration_s": 0.0,
                "break_until": t_break,
                "total_sessions_today": 2,
                "last_active_date": "2026-12-29",
                "last_action_at": t_now_active - 5.0,
            }))
            (st_dir / "market_state.json").write_text(json.dumps({}))

            mock_sysd = {
                "timer": {"ActiveState": "active", "SubState": "waiting"},
                "service": {"ActiveState": "active", "SubState": "running", "Result": "success", "ExecMainStatus": "0"},
                "next_run": t_timer,
                "last_trigger": t_now_active - 3600.0,
            }
            with (
                mock.patch.object(bv, "STATE", st_dir),
                mock.patch.object(bv, "LOGS", logs_path),
                mock.patch.object(bv, "_systemd_info", return_value=mock_sysd),
                mock.patch.object(bv, "_bot_lock_process_alive", return_value=(True, 12345)),
                mock.patch.object(bv.time, "time", return_value=t_now_active),
            ):
                bv._LOG_CACHE["sig"] = None
                payload = bv.board_payload()

            # Backward-compatible top-level keys
            for k in (
                "now", "bot", "blacklist", "last_plan", "battle", "quests",
                "quest_events", "timer", "market", "health", "actions", "alerts", "event_count_total",
            ):
                self.assertIn(k, payload)
            # Backward-compatible timer keys
            for k in ("timer", "service", "next_run", "last_trigger", "scheduler", "sessions_today", "sessions_by_char", "alt_count", "main_id"):
                self.assertIn(k, payload["timer"])
            # New synchronized fields
            self.assertEqual(payload["phase"], "break")
            self.assertEqual(payload["next_session_at"], t_break)
            self.assertEqual(payload["next_session_source"], "break_until")
            self.assertEqual(payload["timer"]["phase"], "break")
            self.assertEqual(payload["timer"]["next_session_at"], t_break)
            self.assertEqual(payload["timer"]["scheduler"]["break_until"], t_break)
            # Legacy next_run still preserved as raw systemd timer tick
            self.assertEqual(payload["timer"]["next_run"], t_timer)


class TestLastErrorCleanupAndDashboardStatus(unittest.TestCase):
    """Offline tests for stale last_error cleanup, per-char isolation, and dashboard status."""

    def _make_bot(self, td: Path) -> DawnGlassBot:
        sec = td / "account.json"
        sec.write_text(
            json.dumps({
                "email": "test@example.com",
                "password": "TestPassword123!",
                "registration_status": "wallet_registered",
                "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A",
            }),
            encoding="utf-8",
        )
        os.chmod(sec, 0o600)
        cfg = BotConfig(
            secrets_path=sec,
            session_path=td / "session.json",
            state_dir=td / "state",
            logs_dir=td / "logs",
            chrome_profile_dir=td / "chrome",
        )
        cfg.schedule.active_start_hour = 0
        cfg.schedule.active_start_minute = 0
        cfg.schedule.active_end_hour = 24
        cfg.schedule.active_end_minute = 0
        cfg.schedule.idle_skip_probability = 0.0
        cfg.schedule.random_side_action_probability = 0.0
        cfg.schedule.min_action_delay_s = 0.0
        cfg.schedule.max_action_delay_s = 0.0
        cfg.schedule.min_combat_delay_s = 0.0
        cfg.schedule.max_combat_delay_s = 0.0
        cfg.combat.opportunistic_gather_enabled = False
        cfg.economy.town_hub_batch_enabled = False
        cfg.economy.auto_market_sell = False
        cfg.economy.auto_craft_enabled = False
        return DawnGlassBot(cfg)

    def test_state_store_normalizes_stale_last_error_on_load_and_persists_legacy_safe(self) -> None:
        """Old state with last_error + consecutive_errors=0 auto-clears & persists on load without crashing."""
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            # 1) Legacy bot_state.json missing last_error_at / last_error_cleared_at
            st_path = td_path / "bot_state.json"
            legacy_payload = {
                "active_character_id": "char-main-1",
                "active_character_name": "HeroMain",
                "last_level": 12,
                "quests_completed": 16,
                "consecutive_errors": 0,
                "last_error": "No path reaches that cell.",
                "last_error_screenshot": "/tmp/old.png",
                "updated_at": "2026-12-28T19:10:26+00:00",
            }
            st_path.write_text(json.dumps(legacy_payload), encoding="utf-8")

            store = StateStore(st_path)
            self.assertEqual(store.data["consecutive_errors"], 0)
            self.assertIsNone(store.data["last_error"])
            self.assertIsNone(store.data["last_error_screenshot"])
            self.assertIsNone(store.data["last_error_at"])
            self.assertIsNotNone(store.data["last_error_cleared_at"])
            self.assertEqual(store.data["last_level"], 12)
            self.assertEqual(store.data["quests_completed"], 16)
            self.assertEqual(store.data["updated_at"], "2026-12-28T19:10:26+00:00")

            # Must be persisted to disk cleanly
            persisted = json.loads(st_path.read_text(encoding="utf-8"))
            self.assertIsNone(persisted["last_error"])
            self.assertIsNone(persisted["last_error_screenshot"])
            self.assertEqual(persisted["consecutive_errors"], 0)
            self.assertIsNotNone(persisted["last_error_cleared_at"])
            self.assertEqual(persisted["quests_completed"], 16)

            # 2) Active error (consecutive_errors > 0) MUST NOT be cleared on load
            act_path = td_path / "active_err.json"
            act_path.write_text(
                json.dumps({
                    "consecutive_errors": 2,
                    "last_error": "HTTP 503 Service Unavailable",
                    "last_error_at": "2026-12-28T19:00:00+00:00",
                }),
                encoding="utf-8",
            )
            act_store = StateStore(act_path)
            self.assertEqual(act_store.data["consecutive_errors"], 2)
            self.assertEqual(act_store.data["last_error"], "HTTP 503 Service Unavailable")
            self.assertEqual(act_store.data["last_error_at"], "2026-12-28T19:00:00+00:00")

            # 3) Custom minimal store without error keys is untouched
            acc_path = td_path / "account_state.json"
            acc_path.write_text(json.dumps({"main_character_id": "char-main-1"}), encoding="utf-8")
            acc_store = StateStore(acc_path, defaults={"main_character_id": None})
            self.assertNotIn("last_error", acc_store.data)
            self.assertEqual(acc_store.data["main_character_id"], "char-main-1")

    def test_cycle_success_clears_last_error_new_error_sets_it_and_per_char_isolation(self) -> None:
        """Successful cycle clears last_error; new error sets it + timestamp; per-char states remain isolated."""
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            chars_dir = td_path / "state" / "characters"
            chars_dir.mkdir(parents=True, exist_ok=True)
            # Pre-seed char-B with stale last_error + consecutive_errors=0
            char_b_path = chars_dir / "char-B.json"
            char_b_path.write_text(
                json.dumps({
                    "consecutive_errors": 0,
                    "last_error": "Stale error on char B",
                    "last_level": 4,
                    "updated_at": "2026-12-28T18:00:00+00:00",
                }),
                encoding="utf-8",
            )

            bot = self._make_bot(td_path)
            char_a = {
                "id": "char-A",
                "name": "Alpha",
                "level": 12,
                "xp": 100,
                "gold": 250,
                "hp": 177,
                "maxHp": 177,
                "energy": 1000,
                "currentMapId": "AH-14",
                "position": {"x": 5, "y": 5},
                "attributes": {"vitality": 10},
                "inventory": [],
                "quests": [],
                "characterPoints": 0,
                "spellPoints": 0,
                "knownSpellIds": [],
                "spellRanks": {},
            }
            world_snap = {
                "character": dict(char_a),
                "adventureEntities": [],
                "encounters": [],
            }

            bot.client.login = lambda prefer_browser=True: None
            bot.client.list_characters = lambda: [char_a]
            bot.client.get_character = lambda cid: dict(char_a)
            bot.client.get_world = lambda cid: dict(world_snap)
            bot.client.get_battle = lambda cid: None
            bot.client.get_achievements = lambda cid: []
            bot.client.get_recipes = lambda cid: []
            bot._claim_ready_achievements = lambda cid, fc: []
            bot._optimize_inventory_and_gold = lambda fc, pe: None
            bot._maybe_town_hub = lambda fc, pe: None
            bot.strategy.plan_attribute_allocation = lambda *a, **kw: (False, None)
            bot.strategy.plan_next_action = lambda *a, **kw: ActionPlan(
                kind="hunt",
                target_map_id="AH-14",
                monster_id="mossling",
                reason="test_cycle",
            )
            bot._execute_action_plan = lambda *a, **kw: {"status": "ok", "battle_fought": True}

            # Activate char-A and record an active error
            bot._activate_character("char-A", char_a)
            bot.state.update(consecutive_errors=2, last_error="No path reaches that cell.")
            bot._save_active_char_state()
            self.assertEqual(bot.state.data["consecutive_errors"], 2)
            self.assertEqual(bot.state.data["last_error"], "No path reaches that cell.")
            self.assertIsNotNone(bot.state.data["last_error_at"])
            self.assertIsNone(bot.state.data["last_error_cleared_at"])

            # Run a successful cycle -> clears last_error and consecutive_errors in both bot_state and char-A
            res = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(res["status"], "ok")
            self.assertEqual(bot.state.data["consecutive_errors"], 0)
            self.assertIsNone(bot.state.data["last_error"])
            self.assertIsNone(bot.state.data["last_error_at"])
            self.assertIsNotNone(bot.state.data["last_error_cleared_at"])

            persisted_bot = json.loads((td_path / "state" / "bot_state.json").read_text(encoding="utf-8"))
            persisted_a = json.loads((chars_dir / "char-A.json").read_text(encoding="utf-8"))
            self.assertEqual(persisted_bot["consecutive_errors"], 0)
            self.assertIsNone(persisted_bot["last_error"])
            self.assertIsNotNone(persisted_bot["last_error_cleared_at"])
            self.assertEqual(persisted_a["consecutive_errors"], 0)
            self.assertIsNone(persisted_a["last_error"])
            self.assertIsNotNone(persisted_a["last_error_cleared_at"])

            # New error sets last_error + consecutive_errors + last_error_at again
            bot.state.update(consecutive_errors=1, last_error="Transient timeout on char A")
            bot._save_active_char_state()
            self.assertEqual(bot.state.data["consecutive_errors"], 1)
            self.assertEqual(bot.state.data["last_error"], "Transient timeout on char A")
            self.assertIsNotNone(bot.state.data["last_error_at"])
            self.assertIsNone(bot.state.data["last_error_cleared_at"])

            # Switching to char-B auto-normalizes char-B's stale error without losing char-A's active error
            bot._activate_character("char-B", {"id": "char-B", "name": "Beta"})
            self.assertEqual(bot.state.data["consecutive_errors"], 0)
            self.assertIsNone(bot.state.data["last_error"])
            self.assertIsNotNone(bot.state.data["last_error_cleared_at"])

            persisted_b = json.loads(char_b_path.read_text(encoding="utf-8"))
            self.assertEqual(persisted_b["consecutive_errors"], 0)
            self.assertIsNone(persisted_b["last_error"])
            self.assertIsNotNone(persisted_b["last_error_cleared_at"])

            persisted_a_after = json.loads((chars_dir / "char-A.json").read_text(encoding="utf-8"))
            self.assertEqual(persisted_a_after["consecutive_errors"], 1)
            self.assertEqual(persisted_a_after["last_error"], "Transient timeout on char A")

    def test_dashboard_classify_last_error_and_board_payload_backward_compat(self) -> None:
        """Dashboard marks stale last_error (consecutive_errors=0) non-active, active when err>0, keeps legacy keys."""
        import importlib.util
        from unittest import mock

        bv_path = Path.home() / ".hermes" / "harness" / "board_view.py"
        if not bv_path.exists():
            self.skipTest("board_view.py not present")
        spec = importlib.util.spec_from_file_location("board_view_err_test_mod", str(bv_path))
        assert spec is not None and spec.loader is not None
        bv = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(bv)

        ok_svc = {"ActiveState": "inactive", "SubState": "dead", "Result": "success", "ExecMainStatus": "0"}
        fail_svc = {"ActiveState": "failed", "SubState": "failed", "Result": "exit-code", "ExecMainStatus": "1"}

        # 1) Stale last_error with consecutive_errors=0 -> NOT active, marked stale
        c_stale = bv.classify_last_error(
            0,
            "No path reaches that cell.",
            service_info=ok_svc,
            last_error_event={"ts": 1000.0, "detail": "No path reaches that cell."},
            bot_updated_at=5000.0,
            last_ok_event_ts=5000.0,
        )
        self.assertEqual(c_stale["last_error"], "No path reaches that cell.")
        self.assertFalse(c_stale["last_error_active"])
        self.assertTrue(c_stale["last_error_stale"])
        self.assertEqual(c_stale["last_error_status"], "stale")
        self.assertEqual(c_stale["last_error_at"], 1000.0)
        self.assertTrue(c_stale["recent_error_resolved"])

        # 2) Active error with consecutive_errors > 0 -> active
        c_act = bv.classify_last_error(
            2,
            "HTTP 503",
            last_error_at="2026-12-28T19:05:00+00:00",
            service_info=ok_svc,
        )
        self.assertTrue(c_act["last_error_active"])
        self.assertFalse(c_act["last_error_stale"])
        self.assertEqual(c_act["last_error_status"], "active")
        self.assertIsNotNone(c_act["last_error_at"])

        # 3) Failed systemd service -> active even if consecutive_errors=0
        c_svc = bv.classify_last_error(
            0,
            "Crash error",
            service_info=fail_svc,
        )
        self.assertTrue(c_svc["last_error_active"])
        self.assertFalse(c_svc["last_error_stale"])
        self.assertTrue(c_svc["service_failed"])

        # 4) Cleared error -> none
        c_none = bv.classify_last_error(
            0,
            None,
            last_error_cleared_at="2026-12-28T19:10:00+00:00",
            service_info=ok_svc,
            last_error_event={"ts": 1000.0, "detail": "Old"},
            last_ok_event_ts=5000.0,
        )
        self.assertIsNone(c_none["last_error"])
        self.assertFalse(c_none["last_error_active"])
        self.assertFalse(c_none["last_error_stale"])
        self.assertEqual(c_none["last_error_status"], "none")
        self.assertIsNotNone(c_none["last_error_cleared_at"])

        # 5) Full board_payload() with stale state vs active error state
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            st_dir = td_path / "state"
            (st_dir / "characters").mkdir(parents=True, exist_ok=True)
            logs_path = td_path / "bot_events.jsonl"
            t_err = datetime.datetime(2026, 12, 28, 17, 52, 26, tzinfo=datetime.timezone.utc)
            t_ok = datetime.datetime(2026, 12, 28, 19, 10, 26, tzinfo=datetime.timezone.utc)
            t_now = t_ok.timestamp() + 180.0

            logs_path.write_text(
                "\n".join([
                    json.dumps({"ts": t_err.isoformat(), "level": "ERROR", "event": "cycle_error", "error": "No path reaches that cell."}),
                    json.dumps({"ts": t_ok.isoformat(), "level": "INFO", "event": "day_loop_ended", "reason": "outside_active_hours"}),
                ]) + "\n",
                encoding="utf-8",
            )
            (st_dir / "account_state.json").write_text(json.dumps({"main_character_id": "char-12345678"}), encoding="utf-8")
            (st_dir / "scheduler_state.json").write_text(json.dumps({}), encoding="utf-8")
            (st_dir / "market_state.json").write_text(json.dumps({}), encoding="utf-8")

            mock_sysd = {
                "timer": {"ActiveState": "active", "SubState": "waiting"},
                "service": dict(ok_svc),
                "next_run": t_now + 18000.0,
                "last_trigger": t_now - 3600.0,
            }

            # 5a) Stale last_error (consecutive_errors == 0)
            (st_dir / "bot_state.json").write_text(
                json.dumps({
                    "active_character_id": "char-12345678",
                    "active_character_name": "HeroMain",
                    "consecutive_errors": 0,
                    "last_error": "No path reaches that cell.",
                    "updated_at": t_ok.isoformat(),
                }),
                encoding="utf-8",
            )
            with (
                mock.patch.object(bv, "STATE", st_dir),
                mock.patch.object(bv, "LOGS", logs_path),
                mock.patch.object(bv, "_systemd_info", return_value=mock_sysd),
                mock.patch.object(bv, "_bot_lock_process_alive", return_value=(False, None)),
                mock.patch.object(bv.time, "time", return_value=t_now),
            ):
                bv._LOG_CACHE["sig"] = None
                p_stale = bv.board_payload()

            # Legacy keys intact + new classification flags accurate
            self.assertEqual(p_stale["bot"]["consecutive_errors"], 0)
            self.assertEqual(p_stale["bot"]["last_error"], "No path reaches that cell.")
            self.assertFalse(p_stale["bot"]["last_error_active"])
            self.assertTrue(p_stale["bot"]["last_error_stale"])
            self.assertEqual(p_stale["bot"]["last_error_status"], "stale")
            self.assertTrue(p_stale["health"]["last_error_event_resolved"])
            self.assertFalse(any(a.get("level") == "bad" for a in p_stale["alerts"]))

            # 5b) Active error (consecutive_errors == 1)
            (st_dir / "bot_state.json").write_text(
                json.dumps({
                    "active_character_id": "char-12345678",
                    "active_character_name": "HeroMain",
                    "consecutive_errors": 1,
                    "last_error": "HTTP 503 Service Unavailable",
                    "last_error_at": t_ok.isoformat(),
                    "updated_at": t_ok.isoformat(),
                }),
                encoding="utf-8",
            )
            with (
                mock.patch.object(bv, "STATE", st_dir),
                mock.patch.object(bv, "LOGS", logs_path),
                mock.patch.object(bv, "_systemd_info", return_value=mock_sysd),
                mock.patch.object(bv, "_bot_lock_process_alive", return_value=(False, None)),
                mock.patch.object(bv.time, "time", return_value=t_now),
            ):
                bv._LOG_CACHE["sig"] = None
                p_act = bv.board_payload()

            self.assertEqual(p_act["bot"]["consecutive_errors"], 1)
            self.assertEqual(p_act["bot"]["last_error"], "HTTP 503 Service Unavailable")
            self.assertTrue(p_act["bot"]["last_error_active"])
            self.assertFalse(p_act["bot"]["last_error_stale"])
            self.assertEqual(p_act["bot"]["last_error_status"], "active")
            self.assertTrue(any(a.get("level") == "bad" for a in p_act["alerts"]))

            # 5c) UI template uses muted stale style & checks last_error_active
            self.assertIn(".errbox.stale", bv.PAGE)
            self.assertIn("b.last_error_active", bv.PAGE)


class TestTravelInteractRaceFix(unittest.TestCase):
    """Verify travel_to_map recovery when world.interact raises entity-not-on-map after a map-transition race."""

    def _make_bot(self, td: Path) -> DawnGlassBot:
        td.mkdir(parents=True, exist_ok=True)
        sec = td / "account.json"
        sec.write_text(json.dumps({
            "email": "travelrace@example.com",
            "password": "TestPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = BotConfig(
            secrets_path=sec,
            session_path=td / "session.json",
            state_dir=td / "state",
            logs_dir=td / "logs",
            schedule=ScheduleConfig(
                active_start_hour=0,
                active_end_hour=24,
                action_delay_min_s=0.0,
                action_delay_max_s=0.0,
                micro_pause_prob=0.0,
                random_side_action_prob=0.0,
                skip_tick_prob=0.0,
            ),
        )
        cfg.economy.market_enabled = False
        cfg.economy.craft_arbitrage_enabled = False
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        return bot

    @staticmethod
    def _make_char(cid: str, map_id: str, pos: dict[str, int], *, gold: int = 100) -> dict[str, Any]:
        return {
            "id": cid,
            "name": "HeroMain",
            "classId": "farstrider",
            "level": 9,
            "xp": 2798,
            "hp": 155,
            "maxHp": 155,
            "derivedStats": {"maxHp": 155},
            "energy": 1000,
            "gold": gold,
            "currentMapId": map_id,
            "position": dict(pos),
            "inventory": [],
            "quests": [],
            "questProgress": [],
            "professions": {"miner": {"level": 1}},
        }

    @staticmethod
    def _read_events(bot: DawnGlassBot) -> list[dict[str, Any]]:
        p = bot.config.logs_dir / "bot_events.jsonl"
        if not p.exists():
            return []
        return [json.loads(line) for line in p.read_text(encoding="utf-8").splitlines() if line.strip()]

    def test_travel_interact_not_on_map_race_recovers_and_town_hub_succeeds(self) -> None:
        """world_interact raises 'That memory is not present on this map.' while char already on hop_to -> recovers cleanly."""
        with tempfile.TemporaryDirectory() as td:
            # --- Part A: direct travel_to_map MW-18 -> MW-05 ---
            bot = self._make_bot(Path(td) / "direct")
            cid = "char-race-1"
            bot._activate_character(cid)
            route = bot.catalog.shortest_map_route("MW-18", "MW-05")
            self.assertIsNotNone(route)
            assert route is not None and len(route) == 1
            ex = route[0]["exit"]
            dest_pos = dict(route[0]["dest_pos"])
            start_pos = dict(bot.catalog.maps["MW-18"]["spawn"])

            state = {"char": self._make_char(cid, "MW-18", start_pos)}
            calls = {"move": 0, "interact": 0, "get_char": 0, "on_hop": []}

            def fake_move(c_id: str, x: int, y: int) -> dict[str, Any]:
                calls["move"] += 1
                state["char"]["position"] = {"x": x, "y": y}
                return {"character": dict(state["char"])}

            def fake_interact(c_id: str, eid: str) -> dict[str, Any]:
                calls["interact"] += 1
                # Server actually moved char to MW-05 before reconnect replay errored
                state["char"]["currentMapId"] = "MW-05"
                state["char"]["position"] = dict(dest_pos)
                raise ColyseusCommandError("That memory is not present on this map.")

            def fake_get_char(c_id: str) -> dict[str, Any]:
                calls["get_char"] += 1
                return dict(state["char"])

            bot.client.world_move = fake_move  # type: ignore[method-assign]
            bot.client.world_interact = fake_interact  # type: ignore[method-assign]
            bot.client.get_character = fake_get_char  # type: ignore[method-assign]

            def on_hop_cb(snap: dict[str, Any]) -> None:
                calls["on_hop"].append(snap)
                bot._persist_char_state(bot._hydrate_char(snap["character"]))

            snap = bot.client.travel_to_map(
                cid,
                "MW-18",
                "MW-05",
                bot.catalog,
                current_pos=start_pos,
                on_hop=on_hop_cb,
            )

            self.assertEqual(snap["hops"], 1)
            self.assertEqual(snap["character"]["currentMapId"], "MW-05")
            self.assertEqual(snap["character"]["position"], dest_pos)
            self.assertIn("openBattles", snap)
            self.assertIn("adventureEntities", snap)
            self.assertEqual(calls["interact"], 1)
            self.assertEqual(calls["get_char"], 1)
            self.assertEqual(len(calls["on_hop"]), 1)
            self.assertEqual(bot.state.data["last_map_id"], "MW-05")

            events = self._read_events(bot)
            traveled = [e for e in events if e.get("event") == "map_traveled"]
            self.assertEqual(len(traveled), 1)
            self.assertEqual(traveled[0]["from_map"], "MW-18")
            self.assertEqual(traveled[0]["to_map"], "MW-05")
            self.assertEqual(traveled[0]["exit_id"], ex["id"])
            self.assertTrue(traveled[0].get("recovered_from_race"))
            self.assertFalse(any(e.get("level") == "WARN" for e in events))

            # --- Part B: full _town_hub_routine MW-06 -> LW-H0 with race on MW-18->MW-05 ---
            bot2 = self._make_bot(Path(td) / "hub")
            bot2._activate_character(cid)
            mw06_spawn = dict(bot2.catalog.maps["MW-06"]["spawn"])
            hub_state = {"char": self._make_char(cid, "MW-06", mw06_spawn, gold=50)}
            hub_hops = bot2.catalog.shortest_map_route("MW-06", "LW-H0", start_pos=mw06_spawn)
            self.assertIsNotNone(hub_hops)
            assert hub_hops is not None
            hop_lookup = {(h["from_map"], h["exit"]["id"]): h for h in hub_hops}
            self.assertIn(("MW-18", "to-mw-05"), hop_lookup)

            def hub_move(c_id: str, x: int, y: int) -> dict[str, Any]:
                hub_state["char"]["position"] = {"x": x, "y": y}
                return {"character": dict(hub_state["char"])}

            def hub_interact(c_id: str, eid: str) -> dict[str, Any]:
                cur_m = hub_state["char"]["currentMapId"]
                h = hop_lookup[(cur_m, eid)]
                hub_state["char"]["currentMapId"] = h["to_map"]
                hub_state["char"]["position"] = dict(h["dest_pos"])
                if cur_m == "MW-18" and eid == "to-mw-05":
                    raise ColyseusCommandError("That memory is not present on this map.")
                return {"character": dict(hub_state["char"])}

            bot2.client.world_move = hub_move  # type: ignore[method-assign]
            bot2.client.world_interact = hub_interact  # type: ignore[method-assign]
            bot2.client.get_character = lambda c_id: dict(hub_state["char"])  # type: ignore[method-assign]

            res = bot2._town_hub_routine(dict(hub_state["char"]), "earth", proactive_trip=False)
            self.assertEqual(res["status"], "ok")
            self.assertEqual(hub_state["char"]["currentMapId"], "LW-H0")

            hub_events = self._read_events(bot2)
            self.assertFalse(any(e.get("event") == "town_hub_travel_failed" for e in hub_events))
            traveled_pairs = [
                (e["from_map"], e["to_map"])
                for e in hub_events
                if e.get("event") == "map_traveled"
            ]
            self.assertIn(("MW-18", "MW-05"), traveled_pairs)
            self.assertEqual(traveled_pairs[-1][1], "LW-H0")

    def test_travel_interact_not_on_map_still_on_hop_from_retries_bounded_and_raises(self) -> None:
        """Same error while get_character still reports hop_from -> bounded retry then raise without spam."""
        with tempfile.TemporaryDirectory() as td:
            # --- Case A: stays on MW-18 on all attempts -> 1 initial + 2 retries = 3 calls, then raises ---
            bot = self._make_bot(Path(td) / "exhaust")
            cid = "char-stuck-1"
            bot._activate_character(cid)
            start_pos = dict(bot.catalog.maps["MW-18"]["spawn"])
            state = {"char": self._make_char(cid, "MW-18", start_pos)}
            counts = {"move": 0, "interact": 0, "get_char": 0, "on_hop": 0}

            def fake_move(c_id: str, x: int, y: int) -> dict[str, Any]:
                counts["move"] += 1
                state["char"]["position"] = {"x": x, "y": y}
                return {"character": dict(state["char"])}

            def fake_interact(c_id: str, eid: str) -> dict[str, Any]:
                counts["interact"] += 1
                raise ColyseusCommandError("That memory is not present on this map.")

            def fake_get_char(c_id: str) -> dict[str, Any]:
                counts["get_char"] += 1
                return dict(state["char"])

            bot.client.world_move = fake_move  # type: ignore[method-assign]
            bot.client.world_interact = fake_interact  # type: ignore[method-assign]
            bot.client.get_character = fake_get_char  # type: ignore[method-assign]

            with self.assertRaises(ColyseusCommandError) as ctx:
                bot.client.travel_to_map(
                    cid,
                    "MW-18",
                    "MW-05",
                    bot.catalog,
                    current_pos=start_pos,
                    on_hop=lambda snap: counts.__setitem__("on_hop", counts["on_hop"] + 1),
                )
            self.assertIn("not present on this map", str(ctx.exception).lower())
            # 1 initial attempt + 2 bounded retries = 3 total interact calls; move only once since char stayed on exit cell
            self.assertEqual(counts["interact"], 3)
            self.assertEqual(counts["get_char"], 3)
            self.assertEqual(counts["move"], 1)
            self.assertEqual(counts["on_hop"], 0)

            events = self._read_events(bot)
            retries = [e for e in events if e.get("event") == "map_travel_interact_retry"]
            self.assertEqual(len(retries), 2)
            self.assertFalse(any(e.get("event") == "map_traveled" for e in events))

            # Verify _town_hub_routine still logs WARN town_hub_travel_failed & returns failed_travel
            hub_res = bot._town_hub_routine(dict(state["char"]), "earth", proactive_trip=False)
            self.assertEqual(hub_res["status"], "failed_travel")
            events_after = self._read_events(bot)
            self.assertTrue(
                any(e.get("event") == "town_hub_travel_failed" and e.get("level") == "WARN" for e in events_after)
            )

            # --- Case B: fails once on MW-18, succeeds on retry 1 ---
            bot2 = self._make_bot(Path(td) / "retry_ok")
            bot2._activate_character(cid)
            route = bot2.catalog.shortest_map_route("MW-18", "MW-05")
            assert route is not None
            dest_pos = dict(route[0]["dest_pos"])
            st2 = {"char": self._make_char(cid, "MW-18", start_pos), "interacts": 0}

            def move2(c_id: str, x: int, y: int) -> dict[str, Any]:
                st2["char"]["position"] = {"x": x, "y": y}
                return {"character": dict(st2["char"])}

            def interact2(c_id: str, eid: str) -> dict[str, Any]:
                st2["interacts"] += 1
                if st2["interacts"] == 1:
                    raise ColyseusCommandError("That memory is not present on this map.")
                st2["char"]["currentMapId"] = "MW-05"
                st2["char"]["position"] = dict(dest_pos)
                return {"character": dict(st2["char"])}

            bot2.client.world_move = move2  # type: ignore[method-assign]
            bot2.client.world_interact = interact2  # type: ignore[method-assign]
            bot2.client.get_character = lambda c_id: dict(st2["char"])  # type: ignore[method-assign]

            snap2 = bot2.client.travel_to_map(cid, "MW-18", "MW-05", bot2.catalog, current_pos=start_pos)
            self.assertEqual(snap2["character"]["currentMapId"], "MW-05")
            self.assertEqual(st2["interacts"], 2)

    def test_travel_multihop_hop2_race_recovers_and_continues_hop3_with_refreshed_position(self) -> None:
        """Multi-hop MW-18 -> MW-05 -> MW-03 -> MW-02: hop 1 OK, hop 2 race+arrived, hop 3 uses refreshed MW-03 pos."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "char-multi-1"
            bot._activate_character(cid)
            start_mw18 = dict(bot.catalog.maps["MW-18"]["spawn"])
            hops_3 = bot.catalog.shortest_map_route("MW-18", "MW-02", start_pos=start_mw18)
            self.assertIsNotNone(hops_3)
            assert hops_3 is not None
            self.assertEqual([h["to_map"] for h in hops_3], ["MW-05", "MW-03", "MW-02"])

            hop_lookup = {(h["from_map"], h["exit"]["id"]): h for h in hops_3}
            # Pick a distinct reachable tile on MW-03 (neighbor of dest_pos) to prove hop 3 uses refreshed server pos
            raw_dest = dict(hops_3[1]["dest_pos"])
            mw03_reach = bot.catalog.bfs_reachable_cells("MW-03", raw_dest)
            distinct_pos = next(
                ({"x": x, "y": y} for (x, y), d in mw03_reach.items() if d == 1),
                raw_dest,
            )
            state = {"char": self._make_char(cid, "MW-18", start_mw18)}
            seen_hop_maps: list[str] = []
            seen_hop_positions: list[dict[str, int]] = []

            orig_approach = bot.client.approach_and_interact
            recorded_approach_pos: list[tuple[str, Optional[dict[str, Any]]]] = []

            def spy_approach(c_id, eid, epos, **kw):
                recorded_approach_pos.append((eid, kw.get("current_pos")))
                return orig_approach(c_id, eid, epos, **kw)

            def fake_move(c_id: str, x: int, y: int) -> dict[str, Any]:
                state["char"]["position"] = {"x": x, "y": y}
                return {"character": dict(state["char"])}

            def fake_interact(c_id: str, eid: str) -> dict[str, Any]:
                cur_m = state["char"]["currentMapId"]
                h = hop_lookup[(cur_m, eid)]
                state["char"]["currentMapId"] = h["to_map"]
                # Inject race error specifically on hop 2 (MW-05 -> MW-03) with distinct live server position
                if cur_m == "MW-05" and h["to_map"] == "MW-03":
                    state["char"]["position"] = dict(distinct_pos)
                    raise ColyseusCommandError("That memory is not present on this map.")
                state["char"]["position"] = dict(h["dest_pos"])
                return {"character": dict(state["char"])}

            bot.client.approach_and_interact = spy_approach  # type: ignore[method-assign]
            bot.client.world_move = fake_move  # type: ignore[method-assign]
            bot.client.world_interact = fake_interact  # type: ignore[method-assign]
            bot.client.get_character = lambda c_id: dict(state["char"])  # type: ignore[method-assign]

            def on_hop_cb(snap: dict[str, Any]) -> None:
                seen_hop_maps.append(snap["character"]["currentMapId"])
                seen_hop_positions.append(dict(snap["character"]["position"]))
                bot._persist_char_state(bot._hydrate_char(snap["character"]))

            final_snap = bot.client.travel_to_map(
                cid,
                "MW-18",
                "MW-02",
                bot.catalog,
                current_pos=start_mw18,
                on_hop=on_hop_cb,
            )

            self.assertEqual(final_snap["hops"], 3)
            self.assertEqual(final_snap["character"]["currentMapId"], "MW-02")
            self.assertEqual(seen_hop_maps, ["MW-05", "MW-03", "MW-02"])
            self.assertEqual(seen_hop_positions[1], distinct_pos)
            # Hop 3 (MW-03 -> MW-02) MUST receive the refreshed MW-03 position from hop 2 recovery
            self.assertEqual(len(recorded_approach_pos), 3)
            self.assertEqual(recorded_approach_pos[2][1], distinct_pos)
            self.assertEqual(bot.state.data["last_map_id"], "MW-02")

            events = self._read_events(bot)
            traveled = [e for e in events if e.get("event") == "map_traveled"]
            self.assertEqual([(e["from_map"], e["to_map"], e["hops_done"]) for e in traveled], [
                ("MW-18", "MW-05", 1),
                ("MW-05", "MW-03", 2),
                ("MW-03", "MW-02", 3),
            ])
            self.assertTrue(traveled[1].get("recovered_from_race"))
            self.assertNotIn("recovered_from_race", traveled[0])
            self.assertNotIn("recovered_from_race", traveled[2])

    def test_travel_other_errors_unchanged_no_path_and_http_403_422(self) -> None:
        """No path reaches that cell., HTTP 403/422, unrelated map, and get_character errors behave safely."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "char-err-1"
            start_pos = dict(bot.catalog.maps["MW-18"]["spawn"])

            for label, exc_to_raise in [
                ("no_path", ColyseusCommandError("No path reaches that cell.")),
                ("http_403", ApiHttpError(403, "POST", "/v1/world", "Forbidden")),
                ("http_422", ApiHttpError(422, "POST", "/v1/world", "Unprocessable")),
                ("other_colyseus", ColyseusCommandError("Insufficient energy.")),
            ]:
                calls = {"interact": 0, "get_char": 0}
                bot.client.world_move = lambda c_id, x, y: {"character": self._make_char(cid, "MW-18", {"x": x, "y": y})}  # type: ignore[method-assign]

                def make_raiser(err):
                    def _raise(c_id, eid):
                        calls["interact"] += 1
                        raise err
                    return _raise

                bot.client.world_interact = make_raiser(exc_to_raise)  # type: ignore[method-assign]
                bot.client.get_character = lambda c_id: calls.__setitem__("get_char", calls["get_char"] + 1) or self._make_char(cid, "MW-05", {"x": 1, "y": 1})  # type: ignore[method-assign]

                with self.subTest(case=label):
                    with self.assertRaises(type(exc_to_raise)):
                        bot.client.travel_to_map(cid, "MW-18", "MW-05", bot.catalog, current_pos=start_pos)
                    self.assertEqual(calls["interact"], 1)
                    self.assertEqual(calls["get_char"], 0)

            # Unrelated map returned by get_character -> re-raises immediately without retry
            calls_other_map = {"interact": 0, "get_char": 0}
            bot.client.world_move = lambda c_id, x, y: {"character": self._make_char(cid, "MW-18", {"x": x, "y": y})}  # type: ignore[method-assign]
            bot.client.world_interact = lambda c_id, eid: (
                calls_other_map.__setitem__("interact", calls_other_map["interact"] + 1)
                or (_ for _ in ()).throw(ColyseusCommandError("That memory is not present on this map."))
            )  # type: ignore[method-assign]
            bot.client.get_character = lambda c_id: (
                calls_other_map.__setitem__("get_char", calls_other_map["get_char"] + 1)
                or self._make_char(cid, "LW-H0", {"x": 5, "y": 5})
            )  # type: ignore[method-assign]
            with self.assertRaises(ColyseusCommandError):
                bot.client.travel_to_map(cid, "MW-18", "MW-05", bot.catalog, current_pos=start_pos)
            self.assertEqual(calls_other_map["interact"], 1)
            self.assertEqual(calls_other_map["get_char"], 1)

            # get_character raises network error -> preserves original ColyseusCommandError
            bot.client.get_character = lambda c_id: (_ for _ in ()).throw(RuntimeError("HTTP 503"))  # type: ignore[method-assign]
            with self.assertRaises(ColyseusCommandError):
                bot.client.travel_to_map(cid, "MW-18", "MW-05", bot.catalog, current_pos=start_pos)

            # Minimal refreshed char missing position -> fallback dest_pos populated so on_hop succeeds
            on_hop_seen: list[dict[str, Any]] = []
            bot.client.get_character = lambda c_id: {"id": cid, "currentMapId": "MW-05"}  # type: ignore[method-assign]
            snap_min = bot.client.travel_to_map(
                cid,
                "MW-18",
                "MW-05",
                bot.catalog,
                current_pos=start_pos,
                on_hop=lambda s: on_hop_seen.append(s) or bot._persist_char_state(bot._hydrate_char(s["character"])),
            )
            self.assertEqual(snap_min["character"]["currentMapId"], "MW-05")
            self.assertIn("x", snap_min["character"]["position"])
            self.assertIn("y", snap_min["character"]["position"])
            self.assertEqual(len(on_hop_seen), 1)


class TestAltBattleAbortFix(unittest.TestCase):
    """Tests for alt AltOne LOS BFS fix, stall/turn_limit surrender guard, terminal abort & per-char blacklist."""

    def _make_bot(self, tmpdir: Path) -> DawnGlassBot:
        tmpdir.mkdir(parents=True, exist_ok=True)
        sec = tmpdir / "account.json"
        sec.write_text(
            json.dumps({
                "email": "alt_abort_test@example.com",
                "password": "TestPassword123!",
                "registration_status": "wallet_registered",
                "turnstile_site_key": "0x4AAA",
                "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A",
            }),
            encoding="utf-8",
        )
        os.chmod(sec, 0o600)
        cfg = BotConfig(
            state_dir=tmpdir / "state",
            logs_dir=tmpdir / "logs",
            secrets_path=sec,
            session_path=tmpdir / "session.json",
            schedule=ScheduleConfig(
                action_delay_min_s=0.0,
                action_delay_max_s=0.0,
            ),
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: None  # type: ignore[method-assign]
        return bot

    @staticmethod
    def _read_events(bot: DawnGlassBot) -> list[dict[str, Any]]:
        p = bot.config.logs_dir / "bot_events.jsonl"
        if not p.exists():
            return []
        return [json.loads(line) for line in p.read_text(encoding="utf-8").splitlines() if line.strip()]

    def test_mosswake_fallen_timber_bfs_breaks_los_oscillation_and_wins(self) -> None:
        """Exact AltOne live repro: fallen timber wall y=1,x=0..6 must round the corner via BFS, never ping-pong."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            alt_id = "22222222-2222-4222-8222-222222222222"
            puid = f"player:{alt_id}"
            battle = {
                "battleId": "b-mw07-timber",
                "arenaId": "mosswake-fallen-timber-v1",
                "originMapId": "MW-07",
                "encounterType": "capstalker",
                "enemyEncounterTypes": ["capstalker"],
                "phase": "ACTIVE",
                "round": 638,
                "activeUnitId": puid,
                "barriers": [],
                "challenge": {"id": "wanderer", "status": "failed"},
                "units": {
                    puid: {
                        "id": puid,
                        "ownerCharacterId": alt_id,
                        "team": "player",
                        "alive": True,
                        "hp": 143,
                        "maxHp": 143,
                        "ap": 6,
                        "mp": 3,
                        "position": {"x": 4, "y": 2},
                        "walkedThisTurn": 0,
                        "knownSpellIds": [
                            "farstrider_fleet_arrow",
                            "farstrider_briar_pin",
                            "farstrider_thorn_volley",
                        ],
                        "spellRanks": {"farstrider_briar_pin": 3, "farstrider_thorn_volley": 2},
                        "cooldowns": {},
                        "castsThisTurn": {},
                        "castsOnTarget": {},
                    },
                    "mossmite": {
                        "id": "mossmite",
                        "team": "enemy",
                        "alive": True,
                        "hp": 54,
                        "maxHp": 54,
                        "encounterType": "capstalker",
                        "position": {"x": 3, "y": 0},
                    },
                },
            }

            # Turn 1 from (4,2) vs E=(3,0): must move EAST toward (7,2)/(7,1) around the wall, NOT back to (1,2)!
            cmd1 = bot.strategy.choose_battle_action(
                battle, "earth", {"earth": 16, "power": 1}, char_id=alt_id
            )
            self.assertEqual(cmd1["type"], "battle.move")
            dest1 = cmd1["destination"]
            self.assertGreater(dest1["x"], 4, f"Expected move east around fallen timber, got {dest1}")
            self.assertNotEqual((dest1["x"], dest1["y"]), (1, 2))

            # Turn 2 from dest1 (e.g. (7,2)): moves into clear LOS (7,0), then Turn 2 casts damage spell!
            battle2 = json.loads(json.dumps(battle))
            battle2["units"][puid]["position"] = dict(dest1)
            cmd2 = bot.strategy.choose_battle_action(
                battle2, "earth", {"earth": 16, "power": 1}, char_id=alt_id
            )
            self.assertEqual(cmd2["type"], "battle.move")
            dest2 = cmd2["destination"]
            battle3 = json.loads(json.dumps(battle2))
            battle3["units"][puid]["position"] = dict(dest2)
            battle3["units"][puid]["mp"] = 1
            battle3["units"][puid]["walkedThisTurn"] = 2
            cmd3 = bot.strategy.choose_battle_action(
                battle3, "earth", {"earth": 16, "power": 1}, char_id=alt_id
            )
            self.assertEqual(cmd3["type"], "battle.cast")
            self.assertEqual(cmd3["targetUnitId"], "mossmite")

    def test_battle_aborted_turn_limit_terminal_blacklist_and_per_char_isolation(self) -> None:
        """battle_aborted(turn_limit) marks battle terminal, blacklists encounter per-char, and planner skips it."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.combat.battle_turn_limit = 12
            bot.config.combat.battle_stall_rounds = 50  # isolate turn_limit path
            alt_id = "22222222-2222-4222-8222-222222222222"
            main_id = "11111111-1111-4111-8111-111111111111"
            puid = f"player:{alt_id}"
            bot._activate_character(alt_id, {"id": alt_id, "name": "AltOne"})

            stalled_battle = {
                "battleId": "b-capstalker-abort-1",
                "originMapId": "MW-07",
                "encounterId": "roaming-capstalker-mw-07-2",
                "encounterType": "capstalker",
                "enemyEncounterTypes": ["capstalker"],
                "phase": "ACTIVE",
                "round": 1,
                "activeUnitId": puid,
                "barriers": [],
                "units": {
                    puid: {
                        "id": puid,
                        "ownerCharacterId": alt_id,
                        "team": "player",
                        "alive": True,
                        "hp": 143,
                        "ap": 6,
                        "mp": 0,
                        "position": {"x": 0, "y": 0},
                        "walkedThisTurn": 0,
                        "knownSpellIds": ["farstrider_fleet_arrow"],
                        "cooldowns": {},
                        "castsThisTurn": {},
                        "castsOnTarget": {},
                    },
                    "mossmite": {
                        "id": "mossmite",
                        "team": "enemy",
                        "alive": True,
                        "hp": 54,
                        "encounterType": "capstalker",
                        "position": {"x": 15, "y": 15},
                    },
                },
            }

            # Surrender rejected -> simulates server keeping battle ACTIVE after turn_limit abort
            def fake_cmd(cid: str, cmd: dict[str, Any]) -> dict[str, Any]:
                if cmd.get("type") == "battle.surrender":
                    raise RuntimeError("surrender_unavailable")
                stalled_battle["round"] += 1
                return json.loads(json.dumps(stalled_battle))

            bot.client.battle_command = fake_cmd  # type: ignore[method-assign]
            bot.client.get_battle = lambda cid: json.loads(json.dumps(stalled_battle))  # type: ignore[method-assign]

            grp_bad = {
                "id": "roaming-capstalker-mw-07-2",
                "mapId": "MW-07",
                "encounterType": "capstalker",
                "enemyEncounterTypes": ["capstalker"],
                "size": 1,
                "position": {"x": 8, "y": 8},
                "respawnAt": 0,
            }
            grp_other = {
                "id": "roaming-glasswing_nibbler-mw-07-1",
                "mapId": "MW-07",
                "encounterType": "glasswing_nibbler",
                "enemyEncounterTypes": ["glasswing_nibbler"],
                "size": 1,
                "position": {"x": 10, "y": 8},
                "respawnAt": 0,
            }
            alt_char = {
                "id": alt_id,
                "name": "AltOne",
                "level": 5,
                "hp": 143,
                "maxHp": 143,
                "energy": 950,
                "gold": 40,
                "currentMapId": "MW-07",
                "position": {"x": 8, "y": 7},
                "attributes": {"earth": 16},
                "inventory": [],
                "questProgress": [],
                "adventureQuest": {"encounterGroups": [grp_bad, grp_other]},
            }
            bot.client._record_movement_cooldown = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.client.wait_movement_ready = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.client.get_latest_encounter_group = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.client.approach_and_interact = lambda *a, **kw: {"character": alt_char}  # type: ignore[method-assign]
            bot.client.start_battle = lambda *a, **kw: json.loads(json.dumps(stalled_battle))  # type: ignore[method-assign]

            res = bot._engage_encounter_group(alt_char, grp_bad, "earth", {"earth": 16})
            self.assertTrue(res.get("aborted"))
            self.assertEqual(res.get("status"), "turn_limit")

            # Battle marked terminal & encounter blacklisted for alt
            self.assertTrue(bot._is_aborted_battle(alt_id, stalled_battle))
            bl_keys = bot._active_lost_encounter_keys()
            self.assertIn("id:roaming-capstalker-mw-07-2", bl_keys)
            self.assertIn("sig:MW-07|capstalker", bl_keys)

            # choose_safe_encounter_group MUST skip aborted capstalker and choose safe alternative
            picked = bot.strategy.choose_safe_encounter_group(
                alt_char,
                target_monster_id="capstalker",
                now_ms=1000,
                blacklisted_keys=bl_keys,
            )
            self.assertIsNotNone(picked)
            assert picked is not None
            self.assertEqual(picked["id"], "roaming-glasswing_nibbler-mw-07-1")

            # Per-char isolation: main HeroMain has NO aborted battle or encounter blacklist
            bot._activate_character(main_id, {"id": main_id, "name": "HeroMain"})
            self.assertEqual(bot.state.data.get("aborted_encounters_until"), {})
            self.assertEqual(bot.state.data.get("aborted_battles_until"), {})
            self.assertFalse(bot._is_aborted_battle(main_id, stalled_battle))
            self.assertEqual(bot._active_lost_encounter_keys(), set())

            # Switch back to alt: blacklist persists; normal win clears aborted key (not loss key)
            bot._activate_character(alt_id, {"id": alt_id, "name": "AltOne"})
            self.assertIn("id:roaming-capstalker-mw-07-2", bot._active_lost_encounter_keys())
            bot._clear_aborted_encounter_on_win(alt_id, "MW-07", grp_bad)
            self.assertNotIn("id:roaming-capstalker-mw-07-2", bot._active_lost_encounter_keys())
            self.assertNotIn("sig:MW-07|capstalker", bot._active_lost_encounter_keys())

    def test_aborted_blacklist_and_battle_ttl_expiry_recovers_normally(self) -> None:
        """Once TTL expires, aborted encounter blacklist and aborted battle skip clear automatically."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            alt_id = "22222222-2222-4222-8222-222222222222"
            bot._activate_character(alt_id, {"id": alt_id, "name": "AltOne"})

            now = 2_000_000_000
            grp = {
                "id": "roaming-capstalker-mw-07-2",
                "mapId": "MW-07",
                "encounterType": "capstalker",
                "enemyEncounterTypes": ["capstalker"],
                "size": 1,
                "position": {"x": 8, "y": 8},
                "respawnAt": 0,
            }
            battle = {"battleId": "b-exp-1", "phase": "ACTIVE", "units": {"mossmite": {"id": "mossmite"}}}
            bot.config.combat.aborted_encounter_cooldown_s = 3600
            bot.config.combat.aborted_battle_cooldown_s = 3600
            bot._record_overland_encounter_abort(alt_id, "MW-07", grp, battle=battle, reason="turn_limit", now=now)
            bot._record_aborted_battle(alt_id, battle, reason="turn_limit", now=now)

            # Active before TTL expiry
            self.assertTrue(bot._is_aborted_battle(alt_id, battle, now=now + 1800))
            bl_mid = bot._active_lost_encounter_keys(now=now + 1800)
            self.assertIn("id:roaming-capstalker-mw-07-2", bl_mid)

            # Cleared automatically after TTL expiry
            self.assertFalse(bot._is_aborted_battle(alt_id, battle, now=now + 3605))
            bl_after = bot._active_lost_encounter_keys(now=now + 3605)
            self.assertEqual(bl_after, set())

            alt_char = {
                "id": alt_id,
                "level": 5,
                "currentMapId": "MW-07",
                "position": {"x": 8, "y": 7},
                "adventureQuest": {"encounterGroups": [grp]},
            }
            picked = bot.strategy.choose_safe_encounter_group(
                alt_char, target_monster_id="capstalker", now_ms=1000, blacklisted_keys=bl_after
            )
            self.assertIsNotNone(picked)
            assert picked is not None
            self.assertEqual(picked["id"], "roaming-capstalker-mw-07-2")

    def test_stall_guard_triggers_surrender_before_turn_limit_and_does_not_cut_winning_battle(self) -> None:
        """Stalled battle surrenders safely at stall threshold; normal winning battle with HP drops is never cut."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.combat.battle_stall_rounds = 4
            bot.config.combat.battle_turn_limit = 120
            alt_id = "22222222-2222-4222-8222-222222222222"
            puid = f"player:{alt_id}"
            bot._activate_character(alt_id, {"id": alt_id, "name": "AltOne"})

            # Part A: Stalled battle (enemy HP never decreases) -> triggers battle.surrender at ~4 rounds!
            stalled_state = {
                "battleId": "b-stalled-1",
                "originMapId": "MW-07",
                "encounterType": "capstalker",
                "enemyEncounterTypes": ["capstalker"],
                "phase": "ACTIVE",
                "round": 1,
                "activeUnitId": puid,
                "barriers": [],
                "units": {
                    puid: {
                        "id": puid,
                        "ownerCharacterId": alt_id,
                        "team": "player",
                        "alive": True,
                        "hp": 143,
                        "ap": 6,
                        "mp": 0,
                        "position": {"x": 0, "y": 0},
                        "walkedThisTurn": 0,
                        "knownSpellIds": ["farstrider_fleet_arrow"],
                        "cooldowns": {},
                        "castsThisTurn": {},
                        "castsOnTarget": {},
                    },
                    "mossmite": {
                        "id": "mossmite",
                        "team": "enemy",
                        "alive": True,
                        "hp": 54,
                        "encounterType": "capstalker",
                        "position": {"x": 15, "y": 15},
                    },
                },
            }
            sent_stalled: list[dict[str, Any]] = []

            def cmd_stalled(cid: str, cmd: dict[str, Any]) -> dict[str, Any]:
                sent_stalled.append(dict(cmd))
                if cmd.get("type") == "battle.surrender":
                    stalled_state["phase"] = "COMPLETED"
                    stalled_state["winner"] = "enemy"
                else:
                    stalled_state["round"] += 1
                return json.loads(json.dumps(stalled_state))

            bot.client.battle_command = cmd_stalled  # type: ignore[method-assign]
            res_stalled = bot._run_battle_to_completion(alt_id, "earth", {"earth": 16}, initial_battle=dict(stalled_state))
            self.assertTrue(res_stalled.get("aborted"))
            self.assertEqual(res_stalled.get("status"), "stalled")
            self.assertTrue(res_stalled.get("surrendered"))
            self.assertEqual(res_stalled.get("phase"), "COMPLETED")
            self.assertLess(len(sent_stalled), 20)
            self.assertEqual(sent_stalled[-1]["type"], "battle.surrender")
            self.assertEqual(sent_stalled[-1]["unitId"], puid)

            # Part B: Long winning battle (10 rounds > stall_rounds=4, dealing steady damage) -> NOT cut!
            win_state = {
                "battleId": "b-winning-1",
                "originMapId": "MW-07",
                "encounterType": "capstalker",
                "enemyEncounterTypes": ["capstalker"],
                "phase": "ACTIVE",
                "round": 1,
                "activeUnitId": puid,
                "barriers": [],
                "units": {
                    puid: {
                        "id": puid,
                        "ownerCharacterId": alt_id,
                        "team": "player",
                        "alive": True,
                        "hp": 143,
                        "ap": 6,
                        "mp": 0,
                        "position": {"x": 2, "y": 2},
                        "walkedThisTurn": 0,
                        "knownSpellIds": ["farstrider_briar_pin"],
                        "cooldowns": {},
                        "castsThisTurn": {},
                        "castsOnTarget": {},
                    },
                    "mossmite": {
                        "id": "mossmite",
                        "team": "enemy",
                        "alive": True,
                        "hp": 100,
                        "encounterType": "capstalker",
                        "position": {"x": 5, "y": 2},
                    },
                },
            }
            sent_win: list[dict[str, Any]] = []

            def cmd_win(cid: str, cmd: dict[str, Any]) -> dict[str, Any]:
                sent_win.append(dict(cmd))
                if cmd.get("type") == "battle.cast":
                    win_state["units"]["mossmite"]["hp"] = max(0, win_state["units"]["mossmite"]["hp"] - 10)
                    win_state["round"] += 1
                    if win_state["units"]["mossmite"]["hp"] <= 0:
                        win_state["units"]["mossmite"]["alive"] = False
                        win_state["phase"] = "COMPLETED"
                        win_state["winner"] = "player"
                return json.loads(json.dumps(win_state))

            bot.client.battle_command = cmd_win  # type: ignore[method-assign]
            res_win = bot._run_battle_to_completion(alt_id, "earth", {"earth": 16}, initial_battle=dict(win_state))
            self.assertFalse(res_win.get("aborted"))
            self.assertEqual(res_win.get("phase"), "COMPLETED")
            self.assertEqual(res_win.get("winner"), "player")
            self.assertEqual(len(sent_win), 10)
            self.assertFalse(any(c.get("type") == "battle.surrender" for c in sent_win))

    def test_battle_unfinished_guard_break_wait_and_day_loop_next_session_picks_other_plan(self) -> None:
        """Session 1 aborts -> battle_unfinished_guard -> break -> Session 2 skips aborted battle & picks other plan."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.combat.battle_turn_limit = 10
            bot.config.combat.battle_stall_rounds = 4
            bot.config.schedule.min_session_minutes = 20
            bot.config.schedule.max_session_minutes = 30
            bot.config.schedule.min_break_minutes = 5
            bot.config.schedule.max_break_minutes = 10

            alt_id = "22222222-2222-4222-8222-222222222222"
            puid = f"player:{alt_id}"
            bot._activate_character(alt_id, {"id": alt_id, "name": "AltOne"})
            bot.state.update(
                last_battle_encounter_id="roaming-capstalker-mw-07-2",
                last_battle_map_id="MW-07",
            )
            bot._save_active_char_state()

            aborted_battle = {
                "battleId": "b-dayloop-abort-1",
                "originMapId": "MW-07",
                "encounterType": "capstalker",
                "enemyEncounterTypes": ["capstalker"],
                "phase": "ACTIVE",
                "round": 150,
                "activeUnitId": puid,
                "barriers": [],
                "units": {
                    puid: {
                        "id": puid,
                        "ownerCharacterId": alt_id,
                        "team": "player",
                        "alive": True,
                        "hp": 143,
                        "ap": 6,
                        "mp": 0,
                        "position": {"x": 0, "y": 0},
                        "walkedThisTurn": 0,
                        "knownSpellIds": ["farstrider_fleet_arrow"],
                        "cooldowns": {},
                        "castsThisTurn": {},
                        "castsOnTarget": {},
                    },
                    "mossmite": {
                        "id": "mossmite",
                        "team": "enemy",
                        "alive": True,
                        "hp": 54,
                        "encounterType": "capstalker",
                        "position": {"x": 15, "y": 15},
                    },
                },
            }

            grp_bad = {
                "id": "roaming-capstalker-mw-07-2",
                "mapId": "MW-07",
                "encounterType": "capstalker",
                "enemyEncounterTypes": ["capstalker"],
                "size": 1,
                "position": {"x": 8, "y": 8},
                "respawnAt": 0,
            }
            grp_safe = {
                "id": "roaming-glasswing_nibbler-mw-07-1",
                "mapId": "MW-07",
                "encounterType": "glasswing_nibbler",
                "enemyEncounterTypes": ["glasswing_nibbler"],
                "size": 1,
                "position": {"x": 10, "y": 8},
                "respawnAt": 0,
            }
            alt_char = {
                "id": alt_id,
                "name": "AltOne",
                "level": 5,
                "hp": 143,
                "maxHp": 143,
                "energy": 950,
                "gold": 40,
                "currentMapId": "MW-07",
                "position": {"x": 8, "y": 7},
                "attributes": {"earth": 16},
                "inventory": [],
                "questProgress": [],
                "adventureQuest": {"encounterGroups": [grp_bad, grp_safe]},
            }

            # Synthetic clock inside active window (10:00 VN on 2026-12-29)
            from zoneinfo import ZoneInfo
            from datetime import datetime
            clock_box = {"t": datetime(2026, 12, 29, 10, 0, 0, tzinfo=ZoneInfo("Asia/Ho_Chi_Minh")).timestamp()}
            bot.scheduler._now = lambda: clock_box["t"]  # type: ignore[method-assign]

            def fake_sleep(sec: float) -> None:
                clock_box["t"] += max(0.0, float(sec))

            def fake_battle_cmd(cid: str, cmd: dict[str, Any]) -> dict[str, Any]:
                if cmd.get("type") == "battle.surrender":
                    raise RuntimeError("surrender_blocked_for_test")
                aborted_battle["round"] += 1
                return json.loads(json.dumps(aborted_battle))

            executed_plans: list[ActionPlan] = []
            session_idx = {"n": 0}

            def fake_execute(char: dict[str, Any], plan: ActionPlan, pe: str, attrs: dict[str, int], **kw: Any) -> dict[str, Any]:
                executed_plans.append(plan)
                # Confirm capstalker is blacklisted and NOT picked on MW-07
                bl = bot._active_lost_encounter_keys()
                self.assertIn("id:roaming-capstalker-mw-07-2", bl)
                self.assertIn("sig:MW-07|capstalker", bl)
                # Advance clock past session target so session 2 ends cleanly
                clock_box["t"] += 2400.0
                return {"action": plan.kind, "battle_fought": False, "status": "ok"}

            bot.client.login = lambda prefer_browser=True: None  # type: ignore[method-assign]
            bot.client.login_with_wallet = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.client.close = lambda: None  # type: ignore[method-assign]
            bot.client.list_characters = lambda: [dict(alt_char)]  # type: ignore[method-assign]
            bot.client.get_character = lambda cid: dict(alt_char)  # type: ignore[method-assign]
            bot.client.get_battle = lambda cid: json.loads(json.dumps(aborted_battle))  # type: ignore[method-assign]
            bot.client.battle_command = fake_battle_cmd  # type: ignore[method-assign]
            bot.client.get_world = lambda cid: {"character": dict(alt_char), "adventureEntities": []}  # type: ignore[method-assign]
            bot._maybe_town_hub = lambda *a, **kw: None  # type: ignore[method-assign]
            bot._execute_action_plan = fake_execute  # type: ignore[method-assign]
            bot._select_session_character = lambda chars: (alt_char, False)  # type: ignore[method-assign]

            rc, summary = bot.run_day_loop(
                allow_idle_skip=False,
                max_sessions=2,
                break_poll_chunk_s=60.0,
                clock=lambda: clock_box["t"],
                sleeper=fake_sleep,
            )
            self.assertEqual(rc, 0)
            self.assertEqual(summary.get("sessions"), 2)
            hist = summary.get("history") or []
            self.assertEqual(len(hist), 2)
            # Session 1 ended via battle_unfinished_guard -> entered break
            self.assertIn("Resumed battle did not complete", str(hist[0].get("reason") or ""))
            # Session 2 did NOT repeat battle_unfinished_guard -> picked a real plan!
            self.assertNotIn("Resumed battle did not complete", str(hist[1].get("reason") or ""))
            self.assertGreaterEqual(len(executed_plans), 1)
            for p in executed_plans:
                self.assertFalse(
                    p.target_map_id == "MW-07" and p.monster_id == "capstalker",
                    f"Session 2 must not re-target aborted MW-07 capstalker, got {p}",
                )

            events = self._read_events(bot)
            self.assertEqual(
                sum(1 for e in events if e.get("event") == "session_ended" and e.get("reason") == "battle_unfinished_guard"),
                1,
            )
            self.assertEqual(sum(1 for e in events if e.get("event") == "resuming_active_battle"), 1)
            self.assertEqual(sum(1 for e in events if e.get("event") == "battle_aborted"), 1)
            self.assertGreaterEqual(sum(1 for e in events if e.get("event") == "break_wait_started"), 1)
            self.assertGreaterEqual(sum(1 for e in events if e.get("event") == "aborted_battle_skipped"), 1)


class TestMarketRecoveriesBagFullFix(unittest.TestCase):
    """Tests for bag-full recovery collection fix, safe Bank overflow deposit, guardrails, and WARN throttling."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.game_data_path = BotConfig().game_data_path
        cls.catalog = GameCatalog.load(cls.game_data_path)

    def _make_bot(self, tmpdir: Path) -> DawnGlassBot:
        tmpdir.mkdir(parents=True, exist_ok=True)
        sec = tmpdir / "secrets.json"
        sec.write_text(json.dumps({"email": "test@example.com", "password": "dummy"}), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = BotConfig(
            game_data_path=self.game_data_path,
            state_dir=tmpdir / "state",
            logs_dir=tmpdir / "logs",
            secrets_path=sec,
            session_path=tmpdir / "session.json",
            schedule=ScheduleConfig(
                active_start_hour=0, active_end_hour=24,
                action_delay_min_s=0.0, action_delay_max_s=0.0,
                micro_pause_prob=0.0,
            ),
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda: 0.0  # type: ignore[method-assign]
        return bot

    @staticmethod
    def _read_events(bot: DawnGlassBot) -> list[dict[str, Any]]:
        path = bot.config.logs_dir / "bot_events.jsonl"
        if not path.exists():
            return []
        return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]

    @staticmethod
    def _char(
        *,
        cid: str = "main-1",
        name: str = "HeroMain",
        level: int = 16,
        inv: Optional[list[dict[str, Any]]] = None,
        gold: int = 150,
        map_id: str = "LW-H0",
        pos: Optional[dict[str, int]] = None,
        quest_progress: Optional[list[Any]] = None,
    ) -> dict[str, Any]:
        return {
            "id": cid,
            "name": name,
            "classId": "farstrider",
            "level": level,
            "hp": 180,
            "maxHp": 189,
            "derivedStats": {"maxHp": 189},
            "energy": 600,
            "gold": gold,
            "bagUpgrades": 0,
            "currentMapId": map_id,
            "position": dict(pos or {"x": 12, "y": 13}),
            "attributes": {"earth": 40, "vitality": 20},
            "inventory": list(inv or []),
            "questProgress": list(quest_progress or []),
            "professions": [
                {"professionId": "hunter_fisher", "level": 2},
                {"professionId": "forgecrafter", "level": 2},
                {"professionId": "woodworker", "level": 2},
            ],
        }

    def test_bag_full_20_of_20_moves_safe_items_to_bank_collects_recoveries_and_lists(self) -> None:
        """20/20 bag + 11 recoveries + Bank room -> deposits safe resources (<=5), collects recoveries, no skip WARN."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.account_state.update(main_character_id="main-1", alt_character_ids=["alt-1"])
            # Realistic 20/20 Main inventory (protected equip + bound key + 17 resources)
            inv = [
                {"id": "eq-w", "definitionId": "rough_iron_sword", "slot": "weapon", "equipped": True, "quantity": 1},
                {"id": "prot-1", "definitionId": "bentwood_tool", "slot": "weapon", "rarity": "common", "equipped": False, "quantity": 1},
                {"id": "prot-2", "definitionId": "patient_lantern_charm", "slot": "amulet", "rarity": "uncommon", "equipped": False, "quantity": 1},
                {"id": "key-b", "definitionId": "rootglass_initiate_key", "bound": True, "equipped": False, "quantity": 1},
                {"id": "r-plank", "definitionId": "oak_plank", "quantity": 1, "equipped": False},
                {"id": "r-ingot", "definitionId": "iron_ingot", "quantity": 1, "equipped": False},
                {"id": "r-log", "definitionId": "oak_log", "quantity": 3, "equipped": False},
                {"id": "r-ore", "definitionId": "iron_ore", "quantity": 5, "equipped": False},
                {"id": "r-moss", "definitionId": "moss_fibre", "quantity": 20, "equipped": False},
                {"id": "r-dust", "definitionId": "memory_dust", "quantity": 11, "equipped": False},
            ] + [
                {"id": f"r-extra-{i}", "definitionId": "thin_glass_wing", "quantity": 2, "equipped": False}
                for i in range(11)
            ]
            # 20 unequipped items + 1 equipped
            self.assertEqual(bot._bag_used_and_cap(self._char(inv=inv)), (20, 20))

            state = {
                "inv": list(inv),
                "pos": {"x": 12, "y": 13},
                "bank_items": [{"id": "b-0", "definitionId": "moss_fibre", "quantity": 5}],
                "recoveries": [{"id": f"rec-{i}", "reason": "MARKET_RETURN"} for i in range(11)],
                "moves": [],
                "bank_deposits": [],
                "collect_calls": 0,
                "listings_created": [],
            }

            def get_char(cid: str) -> dict[str, Any]:
                return self._char(cid=cid, inv=list(state["inv"]), pos=dict(state["pos"]))

            def move_to_pos(cid: str, pos: dict[str, Any], **kw: Any) -> dict[str, Any]:
                state["pos"] = {"x": int(pos["x"]), "y": int(pos["y"])}
                state["moves"].append((state["pos"]["x"], state["pos"]["y"]))
                return {"character": get_char(cid)}

            def get_bank(cid: str) -> dict[str, Any]:
                # Enforce live proximity check at dawnglass-bank (6, 18)
                if state["pos"] != {"x": 6, "y": 18}:
                    raise ApiHttpError(422, "GET", f"/v1/bank/{cid}", '{"error":{"code":"BANK_TOO_FAR"}}', code="BANK_TOO_FAR")
                return {"capacity": 20, "gold": 3200, "items": list(state["bank_items"])}

            def bank_move(cid: str, item_id: str, direction: str, qty: int = 1) -> dict[str, Any]:
                self.assertEqual(state["pos"], {"x": 6, "y": 18})
                self.assertEqual(direction, "deposit")
                found = next(i for i in state["inv"] if i["id"] == item_id)
                state["inv"] = [i for i in state["inv"] if i["id"] != item_id]
                existing = next((b for b in state["bank_items"] if b.get("definitionId") == found["definitionId"]), None)
                if existing:
                    existing["quantity"] += qty
                else:
                    state["bank_items"].append({"id": f"bank-{item_id}", "definitionId": found["definitionId"], "quantity": qty})
                state["bank_deposits"].append((item_id, found["definitionId"], qty))
                return {"bank": {"capacity": 20, "gold": 3200, "items": list(state["bank_items"])}}

            def collect_recs(cid: str) -> dict[str, Any]:
                state["collect_calls"] += 1
                used_now, cap_now = bot._bag_used_and_cap(get_char(cid))
                free_now = cap_now - used_now
                take = min(free_now, len(state["recoveries"]))
                for k in range(take):
                    rec = state["recoveries"].pop(0)
                    state["inv"].append({"id": f"got-{rec['id']}", "definitionId": "singing_sap", "quantity": 1, "equipped": False})
                return {"collected": take, "remaining": len(state["recoveries"])}

            bot.client.get_character = get_char  # type: ignore[method-assign]
            bot.client.move_to_position = move_to_pos  # type: ignore[method-assign]
            bot.client.get_bank = get_bank  # type: ignore[method-assign]
            bot.client.bank_move_item = bank_move  # type: ignore[method-assign]
            bot.client.market_events = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_recoveries = lambda cid: list(state["recoveries"])  # type: ignore[method-assign]
            bot.client.market_collect_recoveries = collect_recs  # type: ignore[method-assign]
            bot.client.market_listings = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_prices = lambda cid, d: {"lowest": 10, "week": 10, "month": 10, "volume": 5}  # type: ignore[method-assign]
            bot.client.market_definition = lambda cid, d: {
                "catalog": [{"definitionId": d, "offers": [
                    {"quantity": 10, "listing": {"status": "ACTIVE", "quantity": 10, "totalPrice": 100, "unitPrice": 10}}
                ]}], "equipment": [],
            }  # type: ignore[method-assign]
            bot.client.market_create_listing = (
                lambda cid, iid, q, total: state["listings_created"].append((iid, q, total)) or {"id": "L-1"}
            )  # type: ignore[method-assign]
            bot.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}  # type: ignore[method-assign]

            res = bot._market_sync_and_sell(get_char("main-1"), "earth")
            self.assertTrue(res["ok"])
            # Moved <= 5 safe items (target 4), with merging moss_fibre prioritized FIRST!
            self.assertEqual(len(state["bank_deposits"]), 4)
            self.assertEqual(state["bank_deposits"][0][1], "moss_fibre")
            # Returned to market and collected 4 recoveries in a single non-looping call
            self.assertEqual(state["collect_calls"], 1)
            self.assertEqual(res["recoveries"], 4)
            self.assertEqual(res["recoveries_remaining"], 7)
            self.assertEqual(len(state["recoveries"]), 7)
            # Protected items untouched
            deposited_ids = {d[0] for d in state["bank_deposits"]}
            for protected_id in ("eq-w", "prot-1", "prot-2", "key-b", "r-dust"):
                self.assertNotIn(protected_id, deposited_ids)
            events = self._read_events(bot)
            self.assertEqual(sum(1 for e in events if e.get("event") == "market_recoveries_collected"), 1)
            self.assertEqual(sum(1 for e in events if e.get("event") == "market_recoveries_skipped_bag_full"), 0)

    def test_bank_full_and_unknown_capacity_safe_skip_and_warn_throttling(self) -> None:
        """Bank full or unknown capacity -> 0 moves, no crash, WARN throttled across repeated syncs until 30m or state change."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            inv = [
                {"id": f"r-{i}", "definitionId": "oak_log", "quantity": 2, "equipped": False}
                for i in range(20)
            ]
            char = self._char(inv=inv)
            calls = {"moves": 0, "collect": 0}
            bank_resp: dict[str, Any] = {
                "capacity": 20,
                "gold": 1000,
                # 18 slots used -> 2 free == reserve (2) -> NO new-slot deposits allowed
                "items": [{"id": f"b-{i}", "definitionId": "iron_ore", "quantity": 5} for i in range(18)],
            }
            bot.client.get_character = lambda cid: char  # type: ignore[method-assign]
            bot.client.move_to_position = lambda cid, pos, **kw: {"character": char}  # type: ignore[method-assign]
            bot.client.get_bank = lambda cid: dict(bank_resp)  # type: ignore[method-assign]
            bot.client.bank_move_item = lambda cid, iid, d, q=1: calls.__setitem__("moves", calls["moves"] + 1) or {}  # type: ignore[method-assign]
            bot.client.market_events = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_recoveries = lambda cid: [{"id": "rec-1"}, {"id": "rec-2"}]  # type: ignore[method-assign]
            bot.client.market_collect_recoveries = lambda cid: calls.__setitem__("collect", calls["collect"] + 1) or {}  # type: ignore[method-assign]
            bot.client.market_listings = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}  # type: ignore[method-assign]

            # Sync 1, 2, 3 within throttle window (30m) -> only ONE WARN emitted, 0 moves, 0 collects
            bot._market_sync_and_sell(char, "earth")
            bot._market_sync_and_sell(char, "earth")
            bot._market_sync_and_sell(char, "earth")
            self.assertEqual(calls["moves"], 0)
            self.assertEqual(calls["collect"], 0)
            warns = [e for e in self._read_events(bot) if e.get("event") == "market_recoveries_skipped_bag_full"]
            self.assertEqual(len(warns), 1)
            self.assertEqual(warns[0]["level"], "WARN")

            # Advance throttle timestamp past 1800s -> emits 2nd WARN
            prev_at, prev_sig = bot._last_recoveries_skip_warn["main-1"]
            bot._last_recoveries_skip_warn["main-1"] = (prev_at - 1900.0, prev_sig)
            bot._market_sync_and_sell(char, "earth")
            warns2 = [e for e in self._read_events(bot) if e.get("event") == "market_recoveries_skipped_bag_full"]
            self.assertEqual(len(warns2), 2)

            # Unknown bank capacity -> never guesses capacity, 0 moves
            bot._bag_overflow_bank_skip_until.clear()
            bank_resp.clear()
            bank_resp.update({"gold": 1000})  # missing capacity and items
            moved, _ = bot._free_bag_slots_to_bank(char, "main-1", target_free_slots=2, already_at_bank=True)
            self.assertEqual(moved, 0)
            self.assertEqual(calls["moves"], 0)
            ev_unk = [e for e in self._read_events(bot) if e.get("event") == "bag_overflow_bank_skipped" and e.get("reason") == "unknown_bank_capacity"]
            self.assertEqual(len(ev_unk), 1)

            # Stackable merge when Bank is at reserve limit (2 free == 2 reserve):
            # oak_log x2 merges into existing oak_log x50 (0 new slots!), while iron_ore x5 with 996 in bank is skipped (996+5>999)
            bot._bag_overflow_bank_skip_until.clear()
            inv_merge = [
                {"id": "ore-over", "definitionId": "iron_ore", "quantity": 5, "equipped": False},
                {"id": "log-ok", "definitionId": "oak_log", "quantity": 2, "equipped": False},
            ] + [{"id": f"pad-{i}", "definitionId": "glass_dust", "quantity": 1, "equipped": False} for i in range(18)]
            char_m = self._char(inv=inv_merge)
            bank_resp.clear()
            bank_resp.update({
                "capacity": 20,
                "gold": 1000,
                "items": [
                    {"id": "b-ore", "definitionId": "iron_ore", "quantity": 996},
                    {"id": "b-log", "definitionId": "oak_log", "quantity": 50},
                ] + [{"id": f"b-p-{i}", "definitionId": "amber_shard", "quantity": 1} for i in range(16)],
            })
            deposited_merge: list[tuple[str, int]] = []
            bot.client.bank_move_item = lambda cid, iid, d, q=1: deposited_merge.append((iid, q)) or {}  # type: ignore[method-assign]
            moved_m, _ = bot._free_bag_slots_to_bank(char_m, "main-1", target_free_slots=2, already_at_bank=True)
            self.assertEqual(moved_m, 1)
            self.assertEqual(deposited_merge, [("log-ok", 2)])

    def test_guardrails_never_deposit_equipped_quest_boss_card_precious_or_listed_items(self) -> None:
        """Guardrails block equipped, bound, favorite, boss/normal cards, keys, quest mats, craft mats, meals, equipment, listed items."""
        # Pick a real craft/harvest quest from catalog to verify active_quest_reserved_defs integration
        craft_quest_id = None
        quest_target_def = None
        for qid, q in self.catalog.quests.items():
            for obj in q.get("objectives") or []:
                if str(obj.get("kind", "")).lower() in ("harvest", "collect") and obj.get("target"):
                    tgt = str(obj["target"])
                    if (self.catalog.items.get(tgt) or {}).get("type") == "resource":
                        craft_quest_id = qid
                        quest_target_def = tgt
                        break
            if craft_quest_id:
                break
        self.assertIsNotNone(craft_quest_id)
        self.assertIsNotNone(quest_target_def)

        inv = [
            {"id": "i-eq", "definitionId": "oak_log", "quantity": 2, "equipped": True},
            {"id": "i-bound", "definitionId": "oak_log", "quantity": 2, "bound": True, "equipped": False},
            {"id": "i-fav", "definitionId": "oak_log", "quantity": 2, "favorite": True, "equipped": False},
            {"id": "i-cat-bound", "definitionId": "rootglass_initiate_key", "quantity": 1, "equipped": False},
            {"id": "i-boss", "definitionId": "broodmother_vitralis_card", "quantity": 1, "equipped": False},
            {"id": "i-card", "definitionId": "mossling_card", "quantity": 1, "equipped": False},
            {"id": "i-key1", "definitionId": "rootglass_burrow_key", "quantity": 1, "equipped": False},
            {"id": "i-key2", "definitionId": "amberheart_vault_key", "quantity": 1, "equipped": False},
            {"id": "i-mount", "definitionId": "trail_horse", "quantity": 1, "equipped": False},
            {"id": "i-pet", "definitionId": "hearth_hound", "quantity": 1, "equipped": False},
            {"id": "i-meal", "definitionId": "silverfin_chowder", "quantity": 5, "equipped": False},
            {"id": "i-dust", "definitionId": "memory_dust", "quantity": 20, "equipped": False},
            {"id": "i-equip", "definitionId": "glasswing_charm", "slot": "amulet", "rarity": "rare", "cardSlots": 2, "quantity": 1, "equipped": False},
            {"id": "i-carded", "definitionId": "oak_log", "quantity": 2, "insertedCards": ["mossling_card"], "equipped": False},
            {"id": "i-quest", "definitionId": quest_target_def, "quantity": 3, "equipped": False},
            {"id": "i-craft", "definitionId": "silverfin", "quantity": 4, "equipped": False},
            {"id": "i-listed", "definitionId": "singing_sap", "quantity": 10, "equipped": False},
            {"id": "i-epic", "definitionId": "oak_log", "rarity": "epic", "quantity": 1, "equipped": False},
            {"id": "", "definitionId": "oak_log", "quantity": 2, "equipped": False},
            # Safe resources:
            {"id": "safe-1", "definitionId": "oak_plank", "quantity": 1, "equipped": False},
            {"id": "safe-2", "definitionId": "iron_ingot", "quantity": 2, "equipped": False},
        ]
        char = self._char(inv=inv, quest_progress=[[craft_quest_id, "active", 0]])
        reserved = market_rules.active_quest_reserved_defs(char["questProgress"], self.catalog.quests, self.catalog.recipes)
        self.assertIn(quest_target_def, reserved)

        cands = market_rules.select_bank_overflow_candidates(
            char,
            self.catalog.items,
            EconomyPolicy(),
            reserved_defs=reserved,
            active_listing_item_ids={"i-listed"},
            craft_reserved_defs={"silverfin"},
        )
        self.assertEqual([c.item_id for c in cands], ["safe-1", "safe-2"])

    def test_one_free_slot_partial_collect_soft_server_bag_full_and_smithy_fallback(self) -> None:
        """1 free slot collects partially without looping; 422 BAG_FULL handled softly; Bank full falls back to Smithy dismantle."""
        with tempfile.TemporaryDirectory() as td:
            # Part A: 1 free slot (19/20) + Bank full -> collects once (1 collected, 10 remaining), no loop
            bot = self._make_bot(Path(td) / "a")
            inv19 = [{"id": f"r-{i}", "definitionId": "oak_log", "quantity": 1, "equipped": False} for i in range(19)]
            char19 = self._char(inv=inv19)
            collect_calls = {"n": 0}
            bot.client.get_character = lambda cid: char19  # type: ignore[method-assign]
            bot.client.move_to_position = lambda cid, pos, **kw: {"character": char19}  # type: ignore[method-assign]
            bot.client.get_bank = lambda cid: {"capacity": 20, "gold": 500, "items": [{"id": f"b-{i}", "definitionId": "iron_ore", "quantity": 1} for i in range(19)]}  # type: ignore[method-assign]
            bot.client.market_events = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_recoveries = lambda cid: [{"id": f"rec-{i}"} for i in range(11)]  # type: ignore[method-assign]
            bot.client.market_collect_recoveries = lambda cid: collect_calls.__setitem__("n", collect_calls["n"] + 1) or {"collected": 1, "remaining": 10}  # type: ignore[method-assign]
            bot.client.market_listings = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}  # type: ignore[method-assign]

            res_a = bot._market_sync_and_sell(char19, "earth")
            self.assertEqual(collect_calls["n"], 1)
            self.assertEqual(res_a["recoveries"], 1)
            self.assertEqual(res_a["recoveries_remaining"], 10)

            # Part B: 1 free slot + server raises 422 BAG_FULL -> soft throttled WARN, no crash, no market_recoveries_failed
            bot_b = self._make_bot(Path(td) / "b")
            bot_b.client.get_character = lambda cid: char19  # type: ignore[method-assign]
            bot_b.client.move_to_position = lambda cid, pos, **kw: {"character": char19}  # type: ignore[method-assign]
            bot_b.client.get_bank = lambda cid: {"capacity": 20, "gold": 500, "items": [{"id": f"b-{i}", "definitionId": "iron_ore", "quantity": 1} for i in range(19)]}  # type: ignore[method-assign]
            bot_b.client.market_events = lambda cid: []  # type: ignore[method-assign]
            bot_b.client.market_recoveries = lambda cid: [{"id": "rec-1"}]  # type: ignore[method-assign]

            def raise_bag_full(cid: str) -> dict[str, Any]:
                raise ApiHttpError(422, "POST", f"/v1/market/{cid}/collect", '{"error":{"code":"BAG_FULL","message":"Your backpack is full"}}', code="BAG_FULL")

            bot_b.client.market_collect_recoveries = raise_bag_full  # type: ignore[method-assign]
            bot_b.client.market_listings = lambda cid: []  # type: ignore[method-assign]
            bot_b.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}  # type: ignore[method-assign]

            res_b = bot_b._market_sync_and_sell(char19, "earth")
            self.assertTrue(res_b["ok"])
            events_b = self._read_events(bot_b)
            self.assertEqual(sum(1 for e in events_b if e.get("event") == "market_recoveries_failed"), 0)
            skips_b = [e for e in events_b if e.get("event") == "market_recoveries_skipped_bag_full"]
            self.assertEqual(len(skips_b), 1)
            self.assertEqual(skips_b[0].get("reason"), "server_bag_full")

            # Part C: 20/20 bag + Bank full + 2 recyclable junk rings -> falls back to Smithy dismantle -> collects!
            bot_c = self._make_bot(Path(td) / "c")
            inv_c = [
                {"id": "eq-ring", "definitionId": "mossbound_ring", "slot": "ring", "rarity": "rare",
                 "bonuses": {"earth": 30, "power": 25}, "equipped": True, "quantity": 1},
                {"id": "junk-1", "definitionId": "mossbound_ring", "slot": "ring", "rarity": "common",
                 "bonuses": {"water": 1}, "equipmentRoll": {"version": 2, "itemLevel": 1, "affixes": []}, "equipped": False, "quantity": 1},
                {"id": "junk-2", "definitionId": "mossbound_ring", "slot": "ring", "rarity": "common",
                 "bonuses": {"water": 1}, "equipmentRoll": {"version": 2, "itemLevel": 1, "affixes": []}, "equipped": False, "quantity": 1},
            ] + [{"id": f"k-{i}", "definitionId": "rootglass_initiate_key", "bound": True, "quantity": 1, "equipped": False} for i in range(18)]
            state_c = {"inv": list(inv_c), "dismantled": [], "collected": 0}
            bot_c.client.get_character = lambda cid: self._char(cid=cid, inv=list(state_c["inv"]))  # type: ignore[method-assign]
            bot_c.client.move_to_position = lambda cid, pos, **kw: {"character": self._char(cid=cid, inv=list(state_c["inv"]))}  # type: ignore[method-assign]
            bot_c.client.get_bank = lambda cid: {"capacity": 20, "gold": 500, "items": [{"id": f"b-{i}", "definitionId": "iron_ore", "quantity": 1} for i in range(20)]}  # type: ignore[method-assign]

            def forge_dismantle(cid: str, item_ids: list[str]) -> dict[str, Any]:
                state_c["dismantled"].extend(item_ids)
                state_c["inv"] = [i for i in state_c["inv"] if i["id"] not in set(item_ids)]
                return {"dust": len(item_ids) * 2}

            bot_c.client.forge_dismantle = forge_dismantle  # type: ignore[method-assign]
            bot_c.client.market_events = lambda cid: []  # type: ignore[method-assign]
            bot_c.client.market_recoveries = lambda cid: [{"id": "rec-1"}, {"id": "rec-2"}]  # type: ignore[method-assign]
            bot_c.client.market_collect_recoveries = lambda cid: state_c.__setitem__("collected", 2) or {"collected": 2, "remaining": 0}  # type: ignore[method-assign]
            bot_c.client.market_listings = lambda cid: []  # type: ignore[method-assign]
            bot_c.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}  # type: ignore[method-assign]

            res_c = bot_c._market_sync_and_sell(self._char(inv=list(state_c["inv"])), "earth")
            self.assertEqual(sorted(state_c["dismantled"]), ["junk-1", "junk-2"])
            self.assertEqual(res_c["recoveries"], 2)

    def test_main_and_alt_town_hub_overflow_and_per_char_isolation(self) -> None:
        """Both main and alt free critically full bags in _town_hub_routine; throttle & skip state stay isolated per char."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.economy.enable_craft_arbitrage = False
            bot.account_state.update(main_character_id="main-1", alt_character_ids=["alt-1"])

            inv_main = [{"id": f"m-r-{i}", "definitionId": "oak_log", "quantity": 1, "equipped": False} for i in range(20)]
            inv_alt = (
                [{"id": "a-dust", "definitionId": "memory_dust", "quantity": 5, "equipped": False}]
                + [{"id": f"a-r-{i}", "definitionId": "iron_ore", "quantity": 1, "equipped": False} for i in range(19)]
            )
            chars_inv = {"main-1": list(inv_main), "alt-1": list(inv_alt)}
            bank_items: list[dict[str, Any]] = []
            deposits_by_char: dict[str, list[str]] = {"main-1": [], "alt-1": []}

            def get_char(cid: str) -> dict[str, Any]:
                return self._char(cid=cid, name="HeroMain" if cid == "main-1" else "AltOne", inv=list(chars_inv[cid]), gold=20)

            def bank_move(cid: str, iid: str, direction: str, qty: int = 1) -> dict[str, Any]:
                deposits_by_char[cid].append(iid)
                found = next(i for i in chars_inv[cid] if i["id"] == iid)
                chars_inv[cid] = [i for i in chars_inv[cid] if i["id"] != iid]
                if not any(b.get("definitionId") == found["definitionId"] for b in bank_items):
                    bank_items.append({"id": f"b-{iid}", "definitionId": found["definitionId"], "quantity": qty})
                return {"bank": {"capacity": 20, "gold": 2500, "items": list(bank_items)}}

            bot.client.get_character = get_char  # type: ignore[method-assign]
            bot.client.move_to_position = lambda cid, pos, **kw: {"character": get_char(cid)}  # type: ignore[method-assign]
            bot.client.get_bank = lambda cid: {"capacity": 20, "gold": 2500, "items": list(bank_items)}  # type: ignore[method-assign]
            bot.client.bank_move_item = bank_move  # type: ignore[method-assign]
            bot.client.market_events = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_recoveries = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_listings = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}  # type: ignore[method-assign]

            res_main = bot._town_hub_routine(get_char("main-1"), "earth", proactive_trip=False)
            self.assertIn("bank_overflow", res_main["tended"])
            self.assertEqual(len(deposits_by_char["main-1"]), 4)
            self.assertEqual(len(chars_inv["main-1"]), 16)

            res_alt = bot._town_hub_routine(get_char("alt-1"), "earth", proactive_trip=False)
            # Alt sweeps precious memory_dust first (19/20, still <2 free) -> then overflow frees 3 more -> 16/20!
            self.assertIn("bank_items", res_alt["tended"])
            self.assertIn("bank_overflow", res_alt["tended"])
            self.assertIn("a-dust", deposits_by_char["alt-1"])
            self.assertEqual(len(chars_inv["alt-1"]), 16)

            # Per-character isolation for WARN throttling & cooldown
            self.assertFalse(bot._emit_recoveries_skipped_throttled(char_id="main-1", recoveries=5, bag_used=20, bag_cap=20))
            self.assertTrue(bot._emit_recoveries_skipped_throttled(char_id="main-1", recoveries=6, bag_used=20, bag_cap=20))
            # Alt is NOT throttled by Main's warn state!
            self.assertFalse(bot._emit_recoveries_skipped_throttled(char_id="alt-1", recoveries=5, bag_used=20, bag_cap=20))
            bot._bag_overflow_bank_skip_until["main-1"] = (time.time() + 600, 20)
            self.assertTrue(bot._bag_overflow_on_cooldown("main-1", 20))
            self.assertFalse(bot._bag_overflow_on_cooldown("alt-1", 20))


class TestProfitOptimizationV2(unittest.TestCase):
    """Profit Optimization V2: Market discipline, Craft/Gather, Dungeon prep/HP, Combat risk model."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def _make_bot(self, td_path: Path) -> DawnGlassBot:
        from bot.bot import DawnGlassBot as _Bot
        from bot.config import BotConfig as _Cfg, ScheduleConfig as _Sched
        td_path.mkdir(parents=True, exist_ok=True)
        sec = td_path / "account.json"
        sec.write_text(json.dumps({
            "email": "profitv2@example.com",
            "password": "AuditPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = _Cfg(
            secrets_path=sec,
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=_Sched(active_start_hour=0, active_end_hour=24, action_delay_min_s=0.0, action_delay_max_s=0.0, micro_pause_prob=0.0),
        )
        bot = _Bot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0  # type: ignore[method-assign]
        return bot

    def _char(self, *, cid: str = "main-1", level: int = 17, max_hp: int = 191, hp: int = 191, gold: int = 200,
              map_id: str = "LW-H0", inv: Optional[list[dict[str, Any]]] = None,
              attrs: Optional[dict[str, int]] = None, qp: Optional[list[Any]] = None,
              profs: Optional[list[dict[str, Any]]] = None) -> dict[str, Any]:
        return {
            "id": cid,
            "name": "HeroMain",
            "level": level,
            "hp": hp,
            "maxHp": max_hp,
            "derivedStats": {"maxHp": max_hp},
            "energy": 600,
            "gold": gold,
            "currentMapId": map_id,
            "position": {"x": 10, "y": 10},
            "attributes": attrs if attrs is not None else {"air": 64, "fire": 0, "earth": 0, "water": 0, "vitality": 16},
            "inventory": inv if inv is not None else [],
            "questProgress": qp if qp is not None else [],
            "professions": profs if profs is not None else [
                {"id": "woodworker", "level": 1, "xp": 32},
                {"id": "miner", "level": 1, "xp": 40},
                {"id": "hunter_fisher", "level": 1, "xp": 48},
                {"id": "forgecrafter", "level": 1, "xp": 0},
            ],
        }

    def test_market_rejects_zero_volume_troll_floors_and_clamps_overpriced_week_avg(self) -> None:
        policy = EconomyPolicy()
        # 1) Troll zero-volume floor (warm_resin 890g/unit, vol=0, week=None) -> REJECTED!
        mresp_wr = {"catalog": [{"definitionId": "warm_resin", "offers": [
            {"quantity": 1, "listing": {"status": "ACTIVE", "quantity": 1, "totalPrice": 890, "unitPrice": 890}}
        ]}]}
        q_wr = market_rules.price_stackable(
            "warm_resin", 10, mresp_wr, {"lowest": 890, "week": None, "volume": 0}, 2.0, policy
        )
        self.assertFalse(q_wr.ok)
        self.assertEqual(q_wr.reason, "illiquid_zero_volume")

        # 2) Real liquid singing_sap (week=75.15, vol=47) with inflated 1210g ask -> clamped to ~827g (1.10*week)
        mresp_sap = {"catalog": [{"definitionId": "singing_sap", "offers": [
            {"quantity": 10, "listing": {"status": "ACTIVE", "quantity": 10, "totalPrice": 1210, "unitPrice": 121}}
        ]}]}
        q_sap = market_rules.price_stackable(
            "singing_sap", 10, mresp_sap, {"lowest": 116.9, "week": 75.15, "volume": 47}, 4.0, policy
        )
        self.assertTrue(q_sap.ok)
        self.assertEqual(q_sap.target_total, 827)
        self.assertEqual(q_sap.fee, 9)
        self.assertEqual(q_sap.expected_net, 818)
        self.assertEqual(q_sap.volume, 47)

        # 3) Overpriced 2-slot equipment (1970g ask vs 100g week avg) -> capped near 100*1.8*1.5 = 270g
        item_eq = {"id": "eq-g", "definitionId": "glasswing_charm", "cardSlots": 2, "rarity": "rare"}
        mresp_eq = {"equipment": [{"id": "o1", "status": "ACTIVE", "totalPrice": 1970, "item": {"cardSlots": 2}}]}
        q_eq = market_rules.price_equipment(
            item_eq, mresp_eq, {"lowest": 700, "week": 100, "volume": 1}, min_total=96, policy=policy
        )
        self.assertTrue(q_eq.ok)
        self.assertEqual(q_eq.target_total, 270)
        self.assertEqual(q_eq.expected_net, 267)

    def test_market_tier1_unit_min_price_allows_lv17_liquid_oak_and_iron(self) -> None:
        policy = EconomyPolicy()
        # Previously Lv17 inflated oak_log/iron_ore unit_min_price to 8.0g, blocking all liquid sales!
        oak_min = market_rules.unit_min_price("oak_log", self.catalog.items.get("oak_log"), 17)
        iron_min = market_rules.unit_min_price("iron_ore", self.catalog.items.get("iron_ore"), 17)
        self.assertLessEqual(oak_min, 1.5)
        self.assertLessEqual(iron_min, 1.5)
        q_oak = market_rules.price_stackable(
            "oak_log", 100, {}, {"lowest": 2.5, "week": 1.6, "volume": 3083}, oak_min, policy
        )
        self.assertTrue(q_oak.ok)
        self.assertGreaterEqual(q_oak.target_total, 160)
        self.assertLessEqual(q_oak.target_total, 245)
        q_iron = market_rules.price_stackable(
            "iron_ore", 10, {}, {"lowest": 3.2, "week": 4.48, "volume": 410}, iron_min, policy
        )
        self.assertTrue(q_iron.ok)
        self.assertGreaterEqual(q_iron.target_total, 30)

    def test_market_per_def_cap_proactive_stale_cancel_skip_throttle_and_fee_breaker(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            now = int(time.time())
            # 1) Proactive stale cancel runs even when listing cap (13) is NOT full!
            #    singing_sap listed 30h ago at 1169g vs 75.15g week avg (vol=47) -> canceled!
            canceled: list[str] = []
            created: list[tuple[str, int, int]] = []
            char = self._char(
                gold=150,
                inv=[
                    {"id": "sap-bag", "definitionId": "singing_sap", "quantity": 20, "equipped": False},
                    {"id": "gd-bag", "definitionId": "glass_dust", "quantity": 20, "equipped": False},
                ],
            )
            bot.market_state.update(
                listing_meta={
                    "L-sap-1": {"char_id": "main-1", "def_id": "singing_sap", "item_id": "sap-old-1", "qty": 10, "total_price": 1169, "listed_at": now - 30 * 3600, "reprice_count": 0},
                    "L-sap-2": {"char_id": "main-1", "def_id": "singing_sap", "item_id": "sap-old-2", "qty": 10, "total_price": 825, "listed_at": now - 2 * 3600, "reprice_count": 0},
                    "L-sap-3": {"char_id": "main-1", "def_id": "singing_sap", "item_id": "sap-old-3", "qty": 10, "total_price": 825, "listed_at": now - 1 * 3600, "reprice_count": 0},
                }
            )
            active_list = [
                {"id": "L-sap-1", "status": "ACTIVE", "quantity": 10, "totalPrice": 1169, "item": {"definitionId": "singing_sap"}},
                {"id": "L-sap-2", "status": "ACTIVE", "quantity": 10, "totalPrice": 825, "item": {"definitionId": "singing_sap"}},
                {"id": "L-sap-3", "status": "ACTIVE", "quantity": 10, "totalPrice": 825, "item": {"definitionId": "singing_sap"}},
            ]
            bot.client.get_character = lambda cid: char  # type: ignore[method-assign]
            bot.client.move_to_position = lambda cid, pos, **kw: {"character": char}  # type: ignore[method-assign]
            bot.client.market_events = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_recoveries = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_listings = lambda cid: [l for l in active_list if l["id"] not in canceled]  # type: ignore[method-assign]
            bot.client.market_cancel_listing = lambda cid, lid: canceled.append(lid) or {}  # type: ignore[method-assign]
            bot.client.market_prices = lambda cid, did: (
                {"lowest": 116.9, "week": 75.15, "volume": 47}
                if did == "singing_sap"
                else {"lowest": None, "week": None, "volume": 0}
            )  # type: ignore[method-assign]
            bot.client.market_definition = lambda cid, did: (
                {"catalog": [{"definitionId": "singing_sap", "offers": [{"quantity": 10, "listing": {"id": "other", "status": "ACTIVE", "quantity": 10, "totalPrice": 1169, "unitPrice": 116.9}}]}], "equipment": []}
                if did == "singing_sap"
                else {"catalog": [], "equipment": []}
            )  # type: ignore[method-assign]
            bot.client.market_create_listing = lambda cid, iid, q, total: created.append((iid, q, total)) or {"id": "L-new"}  # type: ignore[method-assign]
            bot.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}  # type: ignore[method-assign]

            res = bot._market_sync_and_sell(char, "air")
            # Stale L-sap-1 canceled; 2 singing_sap still active -> per_def_listing_cap blocks listing another!
            self.assertEqual(canceled, ["L-sap-1"])
            self.assertEqual(res["canceled"], 1)
            self.assertEqual(created, [])
            skip_reasons = {s["def_id"]: s["reason"] for s in res["skipped"]}
            self.assertEqual(skip_reasons.get("singing_sap"), "per_def_listing_cap")
            self.assertEqual(skip_reasons.get("glass_dust"), "no_market_price")

            # 2) Skip log throttling: second sync emits 0 additional market_listing_skipped log lines
            events_path = Path(td) / "logs" / "bot_events.jsonl"
            skip_lines_1 = [l for l in events_path.read_text().splitlines() if "market_listing_skipped" in l]
            bot._market_sync_and_sell(char, "air")
            skip_lines_2 = [l for l in events_path.read_text().splitlines() if "market_listing_skipped" in l]
            self.assertEqual(len(skip_lines_1), len(skip_lines_2))

            # 3) Fee-burn circuit breaker: when fees - sales > 100, low-volume (vol=2) item is rejected
            bot.market_state.update(fees_total_gold=250, sales_total_gold=50, listing_meta={}, price_cache={})
            active_list.clear()
            char_lowvol = self._char(gold=150, inv=[
                {"id": "sc-ok", "definitionId": "silverfin_chowder", "quantity": 14},
                {"id": "sf-1", "definitionId": "silverfin", "quantity": 20},
            ])
            bot.client.get_character = lambda cid: char_lowvol  # type: ignore[method-assign]
            bot.client.market_prices = lambda cid, did: {"lowest": 10, "week": 10, "volume": 2}  # type: ignore[method-assign]
            bot.client.market_definition = lambda cid, did: {"catalog": [{"definitionId": did, "offers": [{"quantity": 10, "listing": {"status": "ACTIVE", "quantity": 10, "totalPrice": 100, "unitPrice": 10}}]}], "equipment": []}  # type: ignore[method-assign]
            res_cb = bot._market_sync_and_sell(char_lowvol, "air")
            self.assertEqual(res_cb["listed"], [])
            self.assertEqual(res_cb["skipped"][0]["reason"], "illiquid_zero_volume")

    def test_craft_arbitrage_rejects_zero_volume_and_self_supply_targets_8_chowder(self) -> None:
        policy = EconomyPolicy()
        char_lv17 = self._char(level=17)
        # 1) Zero-volume resource recipe (rough_mosscloth low=100, week=None, vol=0) -> REJECTED!
        rm_rec = self.catalog.recipes["rough_mosscloth"]
        cand_rm = craft_rules.evaluate_arbitrage(
            rm_rec, char_lv17, {"moss_fibre": 20}, {}, self.catalog, self.engine, policy,
            lambda did: {"lowest": 100, "week": None, "volume": 0} if did == "rough_mosscloth" else {"lowest": 2, "week": 2, "volume": 631},
        )
        self.assertIsNone(cand_rm)

        # 2) Liquid silverfin_chowder (low=None, week=165.74, vol=19) -> HIGH PROFIT arbitrage!
        sc_rec = self.catalog.recipes["silverfin_chowder"]
        cand_sc = craft_rules.evaluate_arbitrage(
            sc_rec, char_lv17, {"silverfin": 20, "dewcap_milk": 10}, {}, self.catalog, self.engine, policy,
            lambda did: {
                "silverfin_chowder": {"lowest": None, "week": 165.74, "volume": 19},
                "silverfin": {"lowest": 7.5, "week": 10, "volume": 2},
                "dewcap_milk": {"lowest": None, "week": None, "volume": 0},
            }.get(did),
        )
        self.assertIsNotNone(cand_sc)
        assert cand_sc is not None
        self.assertGreater(cand_sc["net_profit"], 1000)

        # 3) Self-supply cooks silverfin_chowder when have=6 (< 14 dungeon_min_hp_meals), targeting 18 (capped by mats=6)!
        sup = craft_rules.evaluate_self_supply(
            sc_rec, char_lv17, {"silverfin_chowder": 6, "silverfin": 12, "dewcap_milk": 6}, self.catalog, policy
        )
        self.assertIsNotNone(sup)
        assert sup is not None
        self.assertEqual(sup["quantity"], 6)

        # 4) Lv17 market reserve keeps >= 14 silverfin_chowder (23 -> usable 9 < 10 -> not listed; 24 -> usable 10 -> listed!)
        c_23 = self._char(level=17, inv=[{"id": "sc23", "definitionId": "silverfin_chowder", "quantity": 23}])
        self.assertEqual(market_rules.select_stackable_candidates(c_23, self.catalog.items, policy), [])
        c_24 = self._char(level=17, inv=[{"id": "sc24", "definitionId": "silverfin_chowder", "quantity": 24}])
        cands_24 = market_rules.select_stackable_candidates(c_24, self.catalog.items, policy)
        self.assertEqual([(c.definition_id, c.quantity) for c in cands_24], [("silverfin_chowder", 10)])

    def test_dungeon_vitality_respec_lifts_191hp_to_221hp_and_preserves_on_earth_respec(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._char(
                level=17, max_hp=191, hp=191,
                attrs={"air": 64, "fire": 0, "earth": 0, "water": 0, "vitality": 16},
                inv=[{"id": "k1", "definitionId": "rootglass_initiate_key", "quantity": 1, "bound": True}],
                qp=[["first_rootglass_key", "complete", [1]], ["rootglass_expedition", "available", [0, 0, 0, 0, 0]]],
            )
            min_vit = bot._compute_dungeon_min_vitality_points(char)
            # base_without_attr_vit = 191 - 32 = 159; deficit = 220 - 159 = 61 -> ceil(61/2) = 31 vit!
            self.assertEqual(min_vit, 31)
            needs_reset, new_attrs = bot.strategy.plan_attribute_allocation(
                17, char["attributes"], 0, target_element="air", min_vitality_points=min_vit, max_vitality_ratio=0.45
            )
            self.assertTrue(needs_reset)
            assert new_attrs is not None
            self.assertEqual(new_attrs["vitality"], 31)
            self.assertEqual(new_attrs["air"], 49)
            self.assertEqual(159 + new_attrs["vitality"] * 2, 221)  # >= 220!

            # Once respec'd to 31 vit, no repeat respec oscillation!
            char_after = dict(char, maxHp=221, derivedStats={"maxHp": 221}, attributes=dict(new_attrs))
            needs_reset2, new_attrs2 = bot.strategy.plan_attribute_allocation(
                17, char_after["attributes"], 0, target_element="air", min_vitality_points=min_vit, max_vitality_ratio=0.45
            )
            self.assertFalse(needs_reset2)
            self.assertIsNone(new_attrs2)

            # Entering Rootglass respecs to Earth while preserving 31 vitality (221 Max HP >= 220!)
            needs_reset_e, earth_attrs = bot.strategy.plan_attribute_allocation(
                17, char_after["attributes"], 0, target_element="earth", min_vitality_points=min_vit, max_vitality_ratio=0.45
            )
            self.assertTrue(needs_reset_e)
            assert earth_attrs is not None
            self.assertEqual(earth_attrs["earth"], 49)
            self.assertEqual(earth_attrs["vitality"], 31)

    def test_equipment_affix_scoring_and_dungeon_vitality_boost(self) -> None:
        from bot.strategy import effective_item_stats
        item_aff = {
            "id": "ring-new",
            "definitionId": "sapcallers_loop",
            "slot": "ring",
            "rarity": "uncommon",
            "equipped": False,
            "equipmentRoll": {
                "itemLevel": 15,
                "affixes": [
                    {"stat": "air", "tier": 2, "value": 5},
                    {"stat": "vitality", "tier": 3, "value": 6},
                ],
            },
        }
        stats = effective_item_stats(item_aff, self.catalog.items.get("sapcallers_loop"))
        # Merges catalog bonuses (water:4, vitality:2) + affixes (air:5, vitality:6) -> vitality:8, air:5
        self.assertEqual(stats.get("vitality"), 8.0)
        self.assertEqual(stats.get("air"), 5.0)
        # Dungeon HP boost (vitality_weight=0.95) gives higher score than standard 0.65
        dec_std = self.engine.evaluate_equipment(item_aff, "air", current_equipped_score=0.0, player_level=17)
        dec_vit = self.engine.evaluate_equipment(item_aff, "air", current_equipped_score=0.0, player_level=17, vitality_weight=0.95)
        self.assertEqual(dec_vit.action, "keep_equip")
        self.assertGreater(dec_vit.score, dec_std.score)

    def test_dungeon_prep_action_gathers_silverfin_hunts_dewcap_and_cooks_chowder(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            qp = [["first_rootglass_key", "complete", [1]], ["rootglass_expedition", "available", [0, 0, 0, 0, 0]]]
            key = {"id": "k1", "definitionId": "rootglass_initiate_key", "quantity": 1, "bound": True}

            # 1) Missing silverfin -> plans quest_harvest silverfin on MW-04 (or nearby silverfin map)
            c1 = self._char(level=17, max_hp=221, hp=221, map_id="MW-01", inv=[key, {"id": "dm", "definitionId": "dewcap_milk", "quantity": 3}], qp=qp)
            p1 = bot._plan_dungeon_prep_action(c1, None)
            self.assertIsNotNone(p1)
            assert p1 is not None
            self.assertEqual(p1.kind, "quest_harvest")
            self.assertEqual(p1.resource_id, "silverfin")

            # 2) Enough silverfin (28), missing dewcap_milk (2/14) -> plans hunt dewcap
            c2 = self._char(level=17, max_hp=221, hp=221, map_id="MW-04", inv=[
                key,
                {"id": "sf", "definitionId": "silverfin", "quantity": 28},
                {"id": "dm", "definitionId": "dewcap_milk", "quantity": 2},
            ], qp=qp)
            p2 = bot._plan_dungeon_prep_action(c2, None)
            self.assertIsNotNone(p2)
            assert p2 is not None
            self.assertEqual(p2.kind, "hunt")
            self.assertEqual(p2.monster_id, "dewcap")

            # 3) Has >= 3 craftable batches -> plans quest_craft silverfin_chowder at LW-H0 workshop (capped at batch 10)
            c3 = self._char(level=17, max_hp=221, hp=221, map_id="MW-04", inv=[
                key,
                {"id": "sf", "definitionId": "silverfin", "quantity": 28},
                {"id": "dm", "definitionId": "dewcap_milk", "quantity": 14},
            ], qp=qp)
            p3 = bot._plan_dungeon_prep_action(c3, None)
            self.assertIsNotNone(p3)
            assert p3 is not None
            self.assertEqual(p3.kind, "quest_craft")
            self.assertEqual(p3.recipe_id, "silverfin_chowder")
            self.assertEqual(p3.craft_quantity, 10)
            self.assertEqual(p3.target_map_id, "LW-H0")

            # 4) With 13 HP meals -> still preps; once >= 14 HP meals owned -> prep returns None
            c4_13 = self._char(level=17, max_hp=221, hp=221, map_id="LW-H0", inv=[
                key,
                {"id": "sc", "definitionId": "silverfin_chowder", "quantity": 13},
            ], qp=qp)
            self.assertIsNotNone(bot._plan_dungeon_prep_action(c4_13, None))
            c4 = self._char(level=17, max_hp=221, hp=221, map_id="LW-H0", inv=[
                key,
                {"id": "sc", "definitionId": "silverfin_chowder", "quantity": 14},
            ], qp=qp)
            self.assertIsNone(bot._plan_dungeon_prep_action(c4, None))

    def test_encounter_risk_model_blocks_ah07_3pack_and_howler_sapcaller_2pack(self) -> None:
        # Lv17 Air player with 221 Max HP
        g_3pack = {"id": "ah07-1", "mapId": "AH-07", "enemyEncounterTypes": ["amber_spitter", "barkmaw_howler", "sapcaller"], "respawnAt": 0}
        g_2howler_sap = {"id": "ah07-2", "mapId": "AH-07", "enemyEncounterTypes": ["barkmaw_howler", "sapcaller"], "respawnAt": 0}
        g_2howler_spit = {"id": "ah07-3", "mapId": "AH-07", "enemyEncounterTypes": ["barkmaw_howler", "amber_spitter"], "respawnAt": 0}
        g_1sap = {"id": "ah07-4", "mapId": "AH-07", "enemyEncounterTypes": ["sapcaller"], "respawnAt": 0}
        g_1spit = {"id": "ah07-5", "mapId": "AH-07", "enemyEncounterTypes": ["amber_spitter"], "respawnAt": 0}
        g_2spit = {"id": "ah02-1", "mapId": "AH-02", "enemyEncounterTypes": ["amber_spitter", "amber_spitter"], "respawnAt": 0}
        g_3moss = {"id": "mw01-1", "mapId": "MW-01", "enemyEncounterTypes": ["mossling", "mossling", "mossling"], "respawnAt": 0}

        self.assertFalse(self.engine.is_encounter_group_safe(g_3pack, 17, primary_element="air", player_max_hp=221))
        self.assertFalse(self.engine.is_encounter_group_safe(g_2howler_sap, 17, primary_element="air", player_max_hp=221))
        self.assertFalse(self.engine.is_encounter_group_safe(g_2howler_spit, 17, primary_element="air", player_max_hp=221))
        self.assertTrue(self.engine.is_encounter_group_safe(g_1sap, 17, primary_element="air", player_max_hp=221))
        self.assertTrue(self.engine.is_encounter_group_safe(g_1spit, 17, primary_element="air", player_max_hp=221))
        self.assertTrue(self.engine.is_encounter_group_safe(g_2spit, 17, primary_element="air", player_max_hp=221))
        self.assertTrue(self.engine.is_encounter_group_safe(g_3moss, 17, primary_element="air", player_max_hp=221))


class TestProfitOptimizationV21(unittest.TestCase):
    """V2.1: Rootglass 14-meal prep, silverfin preservation vs broth/market, and RB-05 full-clear sustain."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())
        cls.rg = (cls.catalog.raw.get("dungeons") or {})["rootglass"]

    def _make_bot(self, td_path: Path):
        from bot.bot import DawnGlassBot as _Bot
        from bot.config import BotConfig as _Cfg, ScheduleConfig as _Sched
        td_path.mkdir(parents=True, exist_ok=True)
        sec = td_path / "secrets.json"
        sec.write_text(json.dumps({
            "email": "v21@example.com",
            "password": "AuditPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5DdD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = _Cfg(
            secrets_path=sec,
            session_path=td_path / "session.json",
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=_Sched(
                active_start_hour=0, active_end_hour=24,
                action_delay_min_s=0.0, action_delay_max_s=0.0,
                micro_pause_prob=0.0, random_side_action_prob=0.0, skip_tick_prob=0.0,
                max_session_minutes=60.0,
            ),
        )
        bot = _Bot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        bot._session_remaining_seconds = lambda: 3600.0  # type: ignore[method-assign]
        return bot

    def _equip(self) -> list:
        return [
            {"id": f"eq{i}", "definitionId": "bentwood_tool", "slot": s, "equipped": True, "quantity": 1}
            for i, s in enumerate(("weapon", "head", "armor", "ring"))
        ]

    def _char(
        self,
        *,
        level: int = 18,
        max_hp: int = 221,
        hp: int = 221,
        energy: int = 800,
        gold: int = 120,
        map_id: str = "LW-H0",
        inv: list | None = None,
        qp: list | None = None,
    ) -> dict:
        return {
            "id": "char-v21",
            "name": "HeroMain",
            "classId": "farstrider",
            "level": level,
            "xp": 0,
            "gold": gold,
            "hp": hp,
            "maxHp": max_hp,
            "energy": energy,
            "currentMapId": map_id,
            "position": {"x": 12, "y": 12},
            "inventory": list(inv) if inv is not None else [],
            "professions": [{"id": p, "level": 5} for p in ("woodworker", "miner", "hunter_fisher", "forgecrafter")],
            "attributes": {"air": 54, "vitality": 31, "earth": 0, "fire": 0, "water": 0},
            "derivedStats": {"maxHp": max_hp},
            "questProgress": list(qp) if qp is not None else [],
            "achievementProgress": [],
        }

    def test_dungeon_gate_requires_14_hp_meals_blocks_8_and_13_allows_14(self) -> None:
        policy = EconomyPolicy()
        self.assertEqual(policy.dungeon_min_hp_meals, 14)
        for qty in (0, 8, 13):
            ch = self._char(inv=self._equip() + [
                {"id": "sc", "definitionId": "silverfin_chowder", "quantity": qty, "equipped": False}
            ])
            ok, why = dungeon_rules.dungeon_can_enter(self.rg, ch, policy, first_story=True, session_remaining_s=3600)
            self.assertFalse(ok, f"qty={qty} must be blocked")
            self.assertEqual(why, "not_enough_hp_meals")
        ch14 = self._char(inv=self._equip() + [
            {"id": "sc", "definitionId": "silverfin_chowder", "quantity": 14, "equipped": False}
        ])
        ok14, why14 = dungeon_rules.dungeon_can_enter(self.rg, ch14, policy, first_story=True, session_remaining_s=3600)
        self.assertTrue(ok14, why14)

    def test_silverfin_preserved_for_chowder_blocks_broth_until_14_meals_then_allows_broth(self) -> None:
        policy = EconomyPolicy()
        chowder_rec = self.catalog.recipes["silverfin_chowder"]
        broth_rec = self.catalog.recipes["silverfin_broth"]
        char = self._char(level=18)

        # 1) chowder=6 (<14), plenty of silverfin & moss_fibre, 0 dewcap_milk -> broth MUST be blocked!
        inv_under = {"silverfin_chowder": 6, "silverfin": 15, "moss_fibre": 10, "dewcap_milk": 0}
        self.assertIsNone(craft_rules.evaluate_self_supply(broth_rec, char, inv_under, self.catalog, policy))
        self.assertIsNone(craft_rules.evaluate_arbitrage(
            broth_rec, char, inv_under, {}, self.catalog, self.engine, policy,
            lambda did: {"lowest": 100, "week": 100, "volume": 20} if did == "silverfin_broth" else {"lowest": 2, "week": 2, "volume": 20},
        ))

        # 2) Full _craft_arbitrage_at_hub: chowder=1, dewcap_milk=1, silverfin=11, moss_fibre=10 (live 19:21 repro!)
        #    MUST cook 1x silverfin_chowder and MUST NOT spend remaining 9 silverfin on 3x silverfin_broth!
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            state = {"char": self._char(inv=[
                {"id": "sc", "definitionId": "silverfin_chowder", "quantity": 1, "equipped": False},
                {"id": "sf", "definitionId": "silverfin", "quantity": 11, "equipped": False},
                {"id": "dm", "definitionId": "dewcap_milk", "quantity": 1, "equipped": False},
                {"id": "mf", "definitionId": "moss_fibre", "quantity": 10, "equipped": False},
            ])}
            crafted = []

            def fake_craft(cid, rid, ws, quantity=1):
                crafted.append((rid, quantity))
                for it in state["char"]["inventory"]:
                    if rid == "silverfin_chowder":
                        if it["definitionId"] == "silverfin_chowder":
                            it["quantity"] += quantity
                        elif it["definitionId"] == "silverfin":
                            it["quantity"] -= 2 * quantity
                        elif it["definitionId"] == "dewcap_milk":
                            it["quantity"] -= quantity
                return {"result": rid}

            bot.client.get_character = lambda cid: dict(state["char"])
            bot.client.move_to_position = lambda cid, pos, **kw: {}
            bot.client.market_listings = lambda cid: []
            bot.client.market_prices = lambda cid, did: {"lowest": 50, "week": 50, "volume": 20}
            bot.client.craft_recipe = fake_craft
            res = bot._craft_arbitrage_at_hub(dict(state["char"]), "air")
            self.assertEqual(crafted, [("silverfin_chowder", 1)])
            self.assertEqual(res["executed"], 1)

        # 3) Once chowder == 14 (>= dungeon_min_hp_meals), broth self-supply IS allowed normally!
        inv_ready = {"silverfin_chowder": 14, "silverfin": 15, "moss_fibre": 10, "silverfin_broth": 0}
        self.assertIsNone(craft_rules.evaluate_self_supply(chowder_rec, char, inv_ready, self.catalog, policy))
        broth_sup = craft_rules.evaluate_self_supply(broth_rec, char, inv_ready, self.catalog, policy)
        self.assertIsNotNone(broth_sup)
        assert broth_sup is not None
        self.assertEqual(broth_sup["recipe_id"], "silverfin_broth")
        self.assertEqual(broth_sup["quantity"], 5)

    def test_market_and_bank_overflow_protect_silverfin_and_chowder_under_14(self) -> None:
        policy = EconomyPolicy()
        # 1) Under 14 chowder (e.g. 3 chowder, 20 silverfin, 10 dewcap_milk): MUST NOT list silverfin or dewcap_milk!
        ch_prep = self._char(level=18, inv=[
            {"id": "sc", "definitionId": "silverfin_chowder", "quantity": 3, "equipped": False},
            {"id": "sf", "definitionId": "silverfin", "quantity": 20, "equipped": False},
            {"id": "dm", "definitionId": "dewcap_milk", "quantity": 10, "equipped": False},
            {"id": "mf", "definitionId": "moss_fibre", "quantity": 20, "equipped": False},
        ])
        cands_prep = market_rules.select_stackable_candidates(ch_prep, self.catalog.items, policy)
        self.assertEqual([c.definition_id for c in cands_prep], ["moss_fibre"])

        # 2) At >= 14 chowder: silverfin can be listed normally; chowder only lists surplus above 14 reserve!
        ch_ready = self._char(level=18, inv=[
            {"id": "sc", "definitionId": "silverfin_chowder", "quantity": 23, "equipped": False},  # 23-14=9 < 10 -> keep!
            {"id": "sf", "definitionId": "silverfin", "quantity": 20, "equipped": False},
        ])
        cands_ready = market_rules.select_stackable_candidates(ch_ready, self.catalog.items, policy)
        self.assertEqual([(c.definition_id, c.quantity) for c in cands_ready], [("silverfin", 10)])

        ch_surplus = self._char(level=18, inv=[
            {"id": "sc", "definitionId": "silverfin_chowder", "quantity": 24, "equipped": False},  # 24-14=10 -> list 10, keep 14!
        ])
        cands_surplus = market_rules.select_stackable_candidates(ch_surplus, self.catalog.items, policy)
        self.assertEqual([(c.definition_id, c.quantity) for c in cands_surplus], [("silverfin_chowder", 10)])

        # 3) _self_supply_craft_reserved_defs reserves silverfin & dewcap_milk while chowder < 14 even with 0 dewcap_milk
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            ch_no_milk = self._char(level=18, inv=[
                {"id": "sc", "definitionId": "silverfin_chowder", "quantity": 5, "equipped": False},
                {"id": "sf", "definitionId": "silverfin", "quantity": 16, "equipped": False},
            ])
            res_defs = bot._self_supply_craft_reserved_defs(ch_no_milk)
            self.assertIn("silverfin", res_defs)
            self.assertIn("dewcap_milk", res_defs)

    def test_rb05_boss_has_enough_meals_from_14_starting_stock_to_heal_and_clear(self) -> None:
        """Reproduces live RB-05 arrival (57/221 HP after burning 8 meals in RB-01..04):
        starting with 14 meals leaves 6 meals at RB-05 -> heals to 221/221 (5 meals) and clears RB-05!
        """
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            state = {
                "char": self._char(
                    level=18, max_hp=221, hp=57, energy=700, map_id="RB-05",
                    inv=self._equip() + [
                        {"id": "sc-1", "definitionId": "silverfin_chowder", "quantity": 6, "equipped": False},
                    ],
                ),
                "meals_used": 0,
                "fought": 0,
                "left": 0,
            }

            def fake_use(cid, inst_id):
                state["meals_used"] += 1
                state["char"]["hp"] = min(221, state["char"]["hp"] + 40)
                for it in state["char"]["inventory"]:
                    if it["id"] == inst_id:
                        it["quantity"] -= 1
                return dict(state["char"])

            def fake_engage(*a, **kw):
                state["fought"] += 1
                state["char"]["currentMapId"] = "MW-06"
                return {"phase": "COMPLETED", "winner": "player", "turns": 35}

            bot.client.use_consumable = fake_use
            bot.client.leave_dungeon = lambda cid: state.__setitem__("left", state["left"] + 1) or {}
            bot.client.get_character = lambda cid: dict(state["char"])
            bot._engage_encounter_group = fake_engage

            plan = ActionPlan(kind="dungeon_room", target_map_id="RB-05", reason="Clear RB-05 boss")
            out = bot._execute_dungeon_room(dict(state["char"]), plan, "earth", {"earth": 54, "vitality": 31})
            self.assertEqual(out["status"], "cleared")
            self.assertEqual(state["left"], 0)
            self.assertEqual(state["fought"], 1)
            # 57 -> 97 -> 137 -> 177 -> 217 (>= 92% of 221 = 203.32) -> 4 meals used, 2 spare!
            self.assertEqual(state["meals_used"], 4)
            self.assertEqual(bot.state.data.get("dungeon_runs_completed"), 1)
            self.assertEqual(bot.state.data.get("dungeon_rooms_cleared"), 1)


class TestProfitOptimizationV21b(unittest.TestCase):
    """V2.1b: Synchronize town/Fountain HP top-up threshold with dungeon_can_enter (98%)."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.rg = (cls.catalog.raw.get("dungeons") or {})["rootglass"]

    def _make_bot(self, td_path: Path):
        from bot.bot import DawnGlassBot as _Bot
        from bot.config import BotConfig as _Cfg, ScheduleConfig as _Sched
        td_path.mkdir(parents=True, exist_ok=True)
        sec = td_path / "secrets.json"
        sec.write_text(json.dumps({
            "email": "v21b@example.com",
            "password": "AuditPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5DdD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = _Cfg(
            secrets_path=sec,
            session_path=td_path / "session.json",
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=_Sched(
                active_start_hour=0, active_end_hour=24,
                action_delay_min_s=0.0, action_delay_max_s=0.0,
                micro_pause_prob=0.0, random_side_action_prob=0.0, skip_tick_prob=0.0,
                max_session_minutes=60.0,
            ),
        )
        bot = _Bot(cfg)
        bot.config.economy.enable_craft_arbitrage = False
        bot.config.economy.enable_market_selling = False
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        bot._session_remaining_seconds = lambda: 3600.0  # type: ignore[method-assign]
        return bot

    def _equip(self) -> list:
        return [
            {"id": f"eq{i}", "definitionId": "bentwood_tool", "slot": s, "equipped": True, "quantity": 1}
            for i, s in enumerate(("weapon", "head", "armor", "ring"))
        ]

    def _char(
        self,
        *,
        level: int = 18,
        max_hp: int = 221,
        hp: int = 210,
        energy: int = 843,
        gold: int = 98,
        map_id: str = "LW-H0",
        meals: int = 14,
        has_key: bool = False,
        qp: list | None = None,
    ) -> dict:
        inv = self._equip()
        if meals > 0:
            inv.append({"id": "sc", "definitionId": "silverfin_chowder", "quantity": meals, "equipped": False})
        if has_key:
            inv.append({"id": "rk", "definitionId": "rootglass_initiate_key", "quantity": 1, "equipped": False})
        return {
            "id": "char-v21b",
            "name": "HeroMain",
            "classId": "farstrider",
            "level": level,
            "xp": 4121,
            "gold": gold,
            "hp": hp,
            "maxHp": max_hp,
            "energy": energy,
            "currentMapId": map_id,
            "position": {"x": 12, "y": 12},
            "inventory": inv,
            "professions": [{"id": p, "level": 5} for p in ("woodworker", "miner", "hunter_fisher", "forgecrafter")],
            "attributes": {"air": 54, "vitality": 31, "earth": 0, "fire": 0, "water": 0},
            "derivedStats": {"maxHp": max_hp},
            "questProgress": list(qp) if qp is not None else [
                ["first_rootglass_key", "complete", [1], None],
                ["rootglass_expedition", "active", [4, 0], None],
            ],
            "achievementProgress": [],
        }

    def test_shared_hp_threshold_policy_helpers(self) -> None:
        self.assertEqual(dungeon_rules.dungeon_min_hp(221), 216)
        self.assertEqual(dungeon_rules.town_hp_topup_threshold(221, dungeon_prep=False), 209)
        self.assertEqual(dungeon_rules.town_hp_topup_threshold(221, dungeon_prep=True), 216)
        self.assertEqual(dungeon_rules.fountain_stop_hp(221, dungeon_prep=False), 212)
        self.assertEqual(dungeon_rules.fountain_stop_hp(221, dungeon_prep=True), 221)

    def test_town_hub_tops_up_210_and_207_hp_during_dungeon_prep_and_skips_redundant_217(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            policy = bot.config.economy

            # 1) Live repro: 210/221 (~95.0%) while prepping Rootglass -> MUST heal at Fountain to >=217 (221) then gate passes!
            ch_210 = self._char(hp=210, max_hp=221, meals=14, map_id="LW-H0")
            ok_before, why_before = dungeon_rules.dungeon_can_enter(self.rg, ch_210, policy, first_story=True, session_remaining_s=3600)
            self.assertFalse(ok_before)
            self.assertEqual(why_before, "hp_not_full")

            heal_calls = {"n": 0}
            healed_char = {**ch_210, "hp": 221}
            bot.client.get_character = lambda cid: dict(healed_char if heal_calls["n"] > 0 else ch_210)

            def fake_heal(ch: dict[str, Any], max_wait_s: float = 45.0) -> dict[str, Any]:
                heal_calls["n"] += 1
                return dict(ch, hp=221, restoringHealth=False)

            bot._heal_at_fountain = fake_heal  # type: ignore[method-assign]
            res_210 = bot._town_hub_routine(dict(ch_210), "air", proactive_trip=False)
            self.assertEqual(res_210["status"], "ok")
            self.assertIn("heal", res_210["tended"])
            self.assertEqual(heal_calls["n"], 1)
            ok_after, why_after = dungeon_rules.dungeon_can_enter(self.rg, healed_char, policy, first_story=True, session_remaining_s=3600)
            self.assertTrue(ok_after, why_after)

            # 2) ~94% HP (207/221) during dungeon prep -> also heals at Fountain!
            heal_calls["n"] = 0
            ch_207 = self._char(hp=207, max_hp=221, meals=14, map_id="LW-H0")
            bot.client.get_character = lambda cid: dict(ch_207, hp=221 if heal_calls["n"] > 0 else 207)
            res_207 = bot._town_hub_routine(dict(ch_207), "air", proactive_trip=False)
            self.assertIn("heal", res_207["tended"])
            self.assertEqual(heal_calls["n"], 1)

            # 3) Already >=98% HP (217/221) during dungeon prep -> MUST NOT call Fountain redundantly!
            heal_calls["n"] = 0
            ch_217 = self._char(hp=217, max_hp=221, meals=14, map_id="LW-H0")
            bot.client.get_character = lambda cid: dict(ch_217)
            res_217 = bot._town_hub_routine(dict(ch_217), "air", proactive_trip=False)
            self.assertNotIn("heal", res_217["tended"])
            self.assertEqual(heal_calls["n"], 0)

    def test_town_hub_does_not_force_98_heal_outside_dungeon_prep(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            heal_calls = {"n": 0}
            bot._heal_at_fountain = lambda ch, max_wait_s=45.0: heal_calls.__setitem__("n", heal_calls["n"] + 1) or dict(ch, hp=ch["maxHp"])  # type: ignore[method-assign]

            # Case A: rootglass_expedition already complete & no key -> NOT prepping dungeon -> 210/221 (95.0%) skips Fountain!
            ch_done = self._char(
                hp=210, max_hp=221, meals=0, has_key=False, map_id="LW-H0",
                qp=[["first_rootglass_key", "complete", [1], None], ["rootglass_expedition", "complete", [5, 1], None]],
            )
            bot.client.get_character = lambda cid: dict(ch_done)
            res_done = bot._town_hub_routine(dict(ch_done), "air", proactive_trip=False)
            self.assertNotIn("heal", res_done["tended"])
            self.assertEqual(heal_calls["n"], 0)

            # Case B: low-level alt (Lv10, maxHp 140) at 134/140 (95.7%) -> skips Fountain!
            ch_alt = self._char(level=10, hp=134, max_hp=140, meals=0, map_id="LW-H0", qp=[])
            bot.client.get_character = lambda cid: dict(ch_alt)
            res_alt = bot._town_hub_routine(dict(ch_alt), "earth", proactive_trip=False)
            self.assertNotIn("heal", res_alt["tended"])
            self.assertEqual(heal_calls["n"], 0)

            # Case C: enable_dungeon_farm=False -> skips 98% top-up at 210/221!
            bot.config.economy.enable_dungeon_farm = False
            ch_disabled = self._char(hp=210, max_hp=221, meals=14, map_id="LW-H0")
            bot.client.get_character = lambda cid: dict(ch_disabled)
            res_dis = bot._town_hub_routine(dict(ch_disabled), "air", proactive_trip=False)
            self.assertNotIn("heal", res_dis["tended"])
            self.assertEqual(heal_calls["n"], 0)

    def test_fountain_wait_reaches_full_hp_for_dungeon_prep_and_plan_dungeon_tops_up_hp_only_block(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            # 1) _heal_at_fountain during dungeon prep does NOT exit early at 213/221 (96.4%); waits until 221/221!
            ch_prep = self._char(hp=210, max_hp=221, meals=14, map_id="LW-H0")
            polls = [
                {**ch_prep, "hp": 213, "restoringHealth": True},
                {**ch_prep, "hp": 218, "restoringHealth": True},
                {**ch_prep, "hp": 221, "restoringHealth": False},
            ]
            idx = {"i": 0}
            bot.client.approach_and_interact = lambda *a, **kw: {"character": {**ch_prep, "hp": 210, "restoringHealth": True}}
            bot.client.get_character = lambda cid: polls[min(idx.__setitem__("i", idx["i"] + 1) or idx["i"] - 1, len(polls) - 1)]
            orig_sleep = time.sleep
            try:
                time.sleep = lambda _s: None
                healed = bot._heal_at_fountain(dict(ch_prep), max_wait_s=10.0)
            finally:
                time.sleep = orig_sleep
            self.assertGreaterEqual(int(healed["hp"]), 217)
            self.assertEqual(int(healed["hp"]), 221)
            self.assertEqual(idx["i"], 3)

            # 2) _plan_dungeon_action: when 13/14 meals + 210/221 HP, does NOT jump to Fountain yet (lets prep get 14th meal first)
            ch_13 = self._char(hp=210, max_hp=221, meals=13, has_key=True, map_id="MW-16")
            self.assertIsNone(bot._plan_dungeon_action(ch_13))

            # 3) Once 14/14 meals + 210/221 HP (blocked ONLY by hp_not_full), plans dungeon_heal_fountain -> heals -> enters!
            ch_14_low = self._char(hp=210, max_hp=221, meals=14, has_key=True, map_id="MW-16")
            plan_heal = bot._plan_dungeon_action(ch_14_low)
            self.assertIsNotNone(plan_heal)
            assert plan_heal is not None
            self.assertEqual(plan_heal.kind, "dungeon_heal_fountain")
            self.assertEqual(plan_heal.target_map_id, "LW-H0")

            bot._heal_at_fountain = lambda ch, max_wait_s=45.0: dict(ch, hp=221, map_id="LW-H0", currentMapId="LW-H0")  # type: ignore[method-assign]
            exec_out = bot._execute_action_plan(dict(ch_14_low), plan_heal, "air", {"air": 54, "vitality": 31})
            self.assertEqual(exec_out["action"], "dungeon_heal_fountain")
            self.assertEqual(exec_out["hp"], 221)

            ch_14_full = {**ch_14_low, "hp": 221, "currentMapId": "LW-H0"}
            plan_enter = bot._plan_dungeon_action(ch_14_full)
            self.assertIsNotNone(plan_enter)
            assert plan_enter is not None
            self.assertEqual(plan_enter.kind, "dungeon_enter")
            self.assertEqual(plan_enter.target_map_id, "MW-06")

    def test_fountain_minimal_colyseus_snapshot_preserves_dungeon_prep_and_recover_key_travels_to_npc(self) -> None:
        """Repro of live 20:32-20:33 findings:
        1) approach_and_interact returns a minimal Colyseus character snapshot (no questProgress/inventory);
           _heal_at_fountain MUST still wait past 215/221 until 221/221 because dungeon_prep was evaluated on full char.
        2) When char is on LW-H0 with 0 keys (after first entry consumed initiate key), _plan_dungeon_action MUST
           plan dungeon_recover_key (travel to MW-06 + approach rootglass_warden) instead of calling recover_key remotely.
        """
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            ch_full = self._char(hp=195, max_hp=221, meals=14, has_key=False, map_id="LW-H0")
            # Minimal snapshot from Colyseus (no questProgress, no inventory!)
            minimal_snap_char = {
                "id": ch_full["id"], "name": ch_full["name"], "level": 18,
                "hp": 195, "maxHp": 221, "currentMapId": "LW-H0", "position": {"x": 12, "y": 11},
                "restoringHealth": True,
            }
            polls = [
                {**ch_full, "hp": 215, "restoringHealth": True},
                {**ch_full, "hp": 221, "restoringHealth": False},
            ]
            idx = {"i": 0}
            bot.client.approach_and_interact = lambda *a, **kw: {"character": dict(minimal_snap_char)}
            bot.client.get_character = lambda cid: polls[min(idx.__setitem__("i", idx["i"] + 1) or idx["i"] - 1, len(polls) - 1)]
            orig_sleep = time.sleep
            try:
                time.sleep = lambda _s: None
                healed = bot._heal_at_fountain(dict(ch_full), max_wait_s=10.0)
            finally:
                time.sleep = orig_sleep
            self.assertEqual(int(healed["hp"]), 221)
            self.assertEqual(idx["i"], 2)  # did NOT exit early at 215/221!

            # Now char is on LW-H0 with 221/221 HP, 14/14 chowder, 0 keys -> MUST plan dungeon_recover_key to MW-06!
            ch_lwh0_nokey = self._char(hp=221, max_hp=221, meals=14, has_key=False, map_id="LW-H0")
            events: list[tuple] = []
            bot.client.quest_action = lambda cid, act, qid: events.append(("quest_action", act, qid)) or {
                **ch_lwh0_nokey, "currentMapId": "MW-06", "position": {"x": 12, "y": 13},
                "inventory": list(ch_lwh0_nokey["inventory"]) + [
                    {"id": "rk-rec", "definitionId": "rootglass_initiate_key", "quantity": 1, "equipped": False}
                ],
            }
            plan_rec = bot._plan_dungeon_action(ch_lwh0_nokey)
            self.assertIsNotNone(plan_rec)
            assert plan_rec is not None
            self.assertEqual(plan_rec.kind, "dungeon_recover_key")
            self.assertEqual(plan_rec.target_map_id, "MW-06")
            self.assertEqual(plan_rec.quest_id, "first_rootglass_key")
            self.assertEqual(plan_rec.entity_id, "rootglass_warden")
            self.assertEqual(events, [])  # MUST NOT call recover_key from LW-H0!

            # Execute dungeon_recover_key: travels LW-H0 -> MW-06, approaches rootglass_warden, then calls recover_key!
            loc = {"map": "LW-H0", "pos": {"x": 12, "y": 12}}

            def fake_travel(cid, src, dst, cat, **kw):
                events.append(("travel", src, dst))
                loc["map"] = dst
                loc["pos"] = {"x": 10, "y": 10}
                return {"character": {**ch_lwh0_nokey, "currentMapId": dst, "position": dict(loc["pos"])}}

            def fake_approach(ch, eid, epos, **kw):
                events.append(("approach", loc["map"], eid, epos))
                loc["pos"] = {"x": 12, "y": 13}
                return True, {}, {**ch, "currentMapId": loc["map"], "position": dict(loc["pos"])}, ""

            bot.client.travel_to_map = fake_travel
            bot.client.get_character = lambda cid: {**ch_lwh0_nokey, "currentMapId": loc["map"], "position": dict(loc["pos"])}
            bot._approach_entity_resilient = fake_approach  # type: ignore[method-assign]
            out = bot._execute_action_plan(dict(ch_lwh0_nokey), plan_rec, "air", {"air": 54, "vitality": 31})
            self.assertEqual(out["action"], "dungeon_recover_key")
            self.assertEqual(out["status"], "recovered")
            self.assertEqual(events[0], ("travel", "LW-H0", "MW-06"))
            self.assertEqual(events[1][0:3], ("approach", "MW-06", "rootglass_warden"))
            self.assertEqual(events[2], ("quest_action", "recover_key", "first_rootglass_key"))


class TestProfitOptimizationV21c(unittest.TestCase):
    """V2.1c: Bank dungeon key detection/withdraw, QUEST_KEY_OWNED recovery, and Bank deposit key guards."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.rg = cls.catalog.raw["dungeons"]["rootglass"]

    def _make_bot(self, td_path: Path):
        from bot.bot import DawnGlassBot as _Bot
        from bot.config import BotConfig as _Cfg, ScheduleConfig as _Sched
        td_path.mkdir(parents=True, exist_ok=True)
        sec = td_path / "secrets.json"
        sec.write_text(json.dumps({
            "email": "v21c@example.com",
            "password": "AuditPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5DdD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = _Cfg(
            secrets_path=sec,
            session_path=td_path / "session.json",
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=_Sched(
                active_start_hour=0, active_end_hour=24,
                action_delay_min_s=0.0, action_delay_max_s=0.0,
                micro_pause_prob=0.0, random_side_action_prob=0.0, skip_tick_prob=0.0,
                max_session_minutes=60.0,
            ),
        )
        bot = _Bot(cfg)
        bot.config.economy.enable_craft_arbitrage = False
        bot.config.economy.enable_market_selling = False
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        bot._session_remaining_seconds = lambda now_ts=None: 3600.0  # type: ignore[method-assign]
        return bot

    def _char(
        self,
        *,
        cid: str = "main-1",
        level: int = 19,
        hp: int = 249,
        max_hp: int = 249,
        energy: int = 850,
        meals: int = 14,
        key_def: Optional[str] = None,
        map_id: str = "AH-04",
        pos: Optional[dict[str, int]] = None,
        qp: Optional[list[Any]] = None,
        extra_inv: Optional[list[dict[str, Any]]] = None,
    ) -> dict[str, Any]:
        inv: list[dict[str, Any]] = [
            {"id": f"eq-{i}", "definitionId": f"gear_{i}", "slot": s, "equipped": True, "quantity": 1}
            for i, s in enumerate(("weapon", "armor", "helmet", "boots"))
        ]
        if meals > 0:
            inv.append({"id": "m-ch", "definitionId": "silverfin_chowder", "quantity": meals, "equipped": False})
        if key_def:
            inv.append({"id": f"inv-{key_def}", "definitionId": key_def, "quantity": 1, "equipped": False})
        if extra_inv:
            inv.extend(extra_inv)
        return {
            "id": cid,
            "name": "HeroMain",
            "level": level,
            "hp": hp,
            "maxHp": max_hp,
            "derivedStats": {"maxHp": max_hp},
            "energy": energy,
            "gold": 120,
            "currentMapId": map_id,
            "position": dict(pos or {"x": 10, "y": 10}),
            "attributes": {"air": 54, "vitality": 31, "earth": 0, "fire": 0, "water": 0},
            "inventory": inv,
            "questProgress": qp if qp is not None else [
                ["first_rootglass_key", "complete", [1]],
                ["rootglass_expedition", "active", [1, 1, 1, 1, 0]],
            ],
        }

    def test_inventory_has_key_skips_bank_and_recover_and_enters_dungeon(self) -> None:
        """When inventory already holds a Rootglass key, never call get_bank, bank_move_item, or recover_key."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            calls: list[str] = []
            bot.client.get_bank = lambda cid: calls.append("get_bank") or {}  # type: ignore[method-assign]
            bot.client.bank_move_item = lambda *a, **kw: calls.append("bank_move_item") or {}  # type: ignore[method-assign]
            bot.client.quest_action = lambda *a, **kw: calls.append("recover_key") or {}  # type: ignore[method-assign]

            for kdef in ("rootglass_initiate_key", "rootglass_burrow_key"):
                ch = self._char(key_def=kdef, map_id="AH-04")
                plan = bot._plan_dungeon_action(ch)
                self.assertIsNotNone(plan)
                assert plan is not None
                self.assertEqual(plan.kind, "dungeon_enter")
                self.assertEqual(plan.target_map_id, "MW-06")
                self.assertEqual(plan.entity_id, "rootglass_warden")
            self.assertEqual(calls, [])

    def test_bank_key_withdrawn_before_enter_without_calling_recover_key(self) -> None:
        """Inventory has 0 keys, Bank holds rootglass_burrow_key -> withdraw(1), update inv, gate pass, enter (no recover_key)."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            state = {
                "char": self._char(key_def=None, map_id="AH-04", pos={"x": 8, "y": 8}),
                "bank": {
                    "capacity": 20,
                    "gold": 5800,
                    "items": [
                        {"id": "b-ore", "definitionId": "iron_ore", "quantity": 5},
                        # Nested definition shape also supported:
                        {"itemId": "bank-key-uuid-99", "definition": {"id": "rootglass_burrow_key", "type": "resource"}, "quantity": 1},
                    ],
                },
            }
            events: list[tuple] = []

            def fake_get_bank(cid):
                events.append(("get_bank", state["char"]["currentMapId"], dict(state["char"]["position"])))
                return dict(state["bank"], items=list(state["bank"]["items"]))

            def fake_travel(cid, src, dst, cat, **kw):
                events.append(("travel", src, dst))
                c = dict(state["char"])
                c["currentMapId"] = dst
                c["position"] = {"x": 12, "y": 12}
                state["char"] = c
                return {"character": c}

            def fake_move(cid, pos, **kw):
                events.append(("move", state["char"]["currentMapId"], int(pos["x"]), int(pos["y"])))
                c = dict(state["char"])
                c["position"] = {"x": int(pos["x"]), "y": int(pos["y"])}
                state["char"] = c
                return {"character": c}

            def fake_move_item(cid, iid, direction, qty=1):
                events.append(("bank_move_item", cid, iid, direction, qty))
                self.assertEqual(direction, "withdraw")
                self.assertEqual(iid, "bank-key-uuid-99")
                self.assertEqual(qty, 1)
                state["bank"]["items"] = [it for it in state["bank"]["items"] if it.get("itemId") != iid]
                c = dict(state["char"])
                c["inventory"] = list(c["inventory"]) + [
                    {"id": "inv-withdrawn-99", "definitionId": "rootglass_burrow_key", "quantity": 1, "equipped": False}
                ]
                state["char"] = c
                return {"bank": dict(state["bank"], items=list(state["bank"]["items"])), "character": c}

            bot.client.get_bank = fake_get_bank  # type: ignore[method-assign]
            bot.client.travel_to_map = fake_travel  # type: ignore[method-assign]
            bot.client.move_to_position = fake_move  # type: ignore[method-assign]
            bot.client.bank_move_item = fake_move_item  # type: ignore[method-assign]
            bot.client.get_character = lambda cid: dict(state["char"])  # type: ignore[method-assign]
            bot.client.quest_action = lambda *a, **kw: (_ for _ in ()).throw(AssertionError("recover_key must NOT be called"))  # type: ignore[method-assign]

            # 1) Plan sees key in Bank -> returns dungeon_withdraw_key (NOT dungeon_recover_key)
            plan_w = bot._plan_dungeon_action(dict(state["char"]))
            self.assertIsNotNone(plan_w)
            assert plan_w is not None
            self.assertEqual(plan_w.kind, "dungeon_withdraw_key")
            self.assertEqual(plan_w.target_map_id, "LW-H0")
            self.assertEqual(plan_w.entity_id, "dawnglass-bank")

            # 2) Execute withdraw: travels AH-04 -> LW-H0, moves to (6,18), withdraws 1x bank-key-uuid-99
            out = bot._execute_action_plan(dict(state["char"]), plan_w, "air", state["char"]["attributes"])
            self.assertEqual(out["action"], "dungeon_withdraw_key")
            self.assertEqual(out["status"], "withdrawn")
            self.assertTrue(out["has_key"])
            self.assertIn(("bank_move_item", "main-1", "bank-key-uuid-99", "withdraw", 1), events)
            self.assertEqual(dungeon_rules.count_items(state["char"]["inventory"], ("rootglass_initiate_key", "rootglass_burrow_key")), 1)
            self.assertEqual(bot.account_state.data.get("bank_key_defs"), [])

            # 3) Next plan sees key in inventory -> gate passes -> returns dungeon_enter (still 0 recover_key calls!)
            plan_e = bot._plan_dungeon_action(dict(state["char"]))
            self.assertIsNotNone(plan_e)
            assert plan_e is not None
            self.assertEqual(plan_e.kind, "dungeon_enter")
            self.assertEqual(plan_e.target_map_id, "MW-06")

            # 4) Verify priority: when both initiate & burrow keys exist in Bank, initiate key is picked first
            both = dungeon_rules.find_bank_key_item(
                {"items": [
                    {"id": "bk-burrow", "definitionId": "rootglass_burrow_key", "quantity": 1},
                    {"id": "bk-init", "definitionId": "rootglass_initiate_key", "quantity": 1},
                ]},
                ("rootglass_initiate_key", "rootglass_burrow_key"),
            )
            self.assertIsNotNone(both)
            assert both is not None
            self.assertEqual(both["item_id"], "bk-init")
            self.assertEqual(both["definition_id"], "rootglass_initiate_key")

    def test_quest_key_owned_no_30m_cooldown_throttled_warn_and_bank_withdraw_fallback(self) -> None:
        """422 QUEST_KEY_OWNED must NOT set 30m cooldown or spam WARN; withdraws from Bank or falls back safely."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            ch_mw06 = self._char(key_def=None, map_id="MW-06", pos={"x": 12, "y": 13})
            bank_items = [{"id": "bk-rg-1", "definitionId": "rootglass_burrow_key", "quantity": 1}]
            key_owned_err = ApiHttpError(
                422,
                "POST",
                "/v1/characters/main-1/quests/actions",
                '{"error":{"code":"QUEST_KEY_OWNED","message":"You already have a key for this dungeon in your pack or bank."}}',
                code="QUEST_KEY_OWNED",
            )
            bank_far_err = ApiHttpError(
                422, "GET", "/v1/bank/main-1", '{"error":{"code":"BANK_TOO_FAR"}}', code="BANK_TOO_FAR"
            )
            bot.client.get_character = lambda cid: dict(ch_mw06)  # type: ignore[method-assign]
            bot.client.quest_action = lambda cid, act, qid: (_ for _ in ()).throw(key_owned_err)  # type: ignore[method-assign]
            bot.client.get_bank = lambda cid: (_ for _ in ()).throw(bank_far_err)  # type: ignore[method-assign]
            bot._approach_entity_resilient = lambda ch, eid, epos, **kw: (True, {}, ch, "")  # type: ignore[method-assign]

            # Part A: dungeon_recover_key hits 422 QUEST_KEY_OWNED -> NO 30m cooldown, routes to Bank check!
            rec_plan = ActionPlan(
                kind="dungeon_recover_key",
                target_map_id="MW-06",
                quest_id="first_rootglass_key",
                entity_id="rootglass_warden",
                entity_pos={"x": 13, "y": 13},
                adjacent=True,
                dungeon_id="rootglass",
                reason="test recover",
            )
            out1 = bot._execute_action_plan(dict(ch_mw06), rec_plan, "air", ch_mw06["attributes"])
            self.assertEqual(out1["status"], "check_bank_for_key")
            self.assertEqual(int(bot.state.data.get("dungeon_key_recover_cooldown_until") or 0), 0)

            # Second QUEST_KEY_OWNED within 30m -> WARN is throttled (only 1 dungeon_key_owned_detected, 0 dungeon_key_recover_failed)
            out2 = bot._execute_action_plan(dict(ch_mw06), rec_plan, "air", ch_mw06["attributes"])
            self.assertEqual(out2["status"], "check_bank_for_key")
            self.assertEqual(int(bot.state.data.get("dungeon_key_recover_cooldown_until") or 0), 0)
            log_path = bot.config.logs_dir / "bot_events.jsonl"
            evts = [json.loads(line) for line in log_path.read_text(encoding="utf-8").splitlines() if line.strip()]
            owned_warns = [e for e in evts if e.get("event") == "dungeon_key_owned_detected"]
            failed_warns = [e for e in evts if e.get("event") == "dungeon_key_recover_failed"]
            self.assertEqual(len(owned_warns), 1)
            self.assertEqual(len(failed_warns), 0)

            # Next _plan_dungeon_action plans dungeon_withdraw_key instead of retrying recover_key!
            plan_next = bot._plan_dungeon_action(dict(ch_mw06))
            self.assertIsNotNone(plan_next)
            assert plan_next is not None
            self.assertEqual(plan_next.kind, "dungeon_withdraw_key")
            self.assertEqual(plan_next.target_map_id, "LW-H0")

            # Part B: Safe fallback if Bank ALSO turns out to have 0 keys after QUEST_KEY_OWNED -> does NOT enter dungeon
            bot.client.get_bank = lambda cid: {"capacity": 20, "gold": 500, "items": []}  # type: ignore[method-assign]
            bot.client.travel_to_map = lambda cid, src, dst, cat, **kw: {"character": dict(ch_mw06, currentMapId=dst)}  # type: ignore[method-assign]
            bot.client.move_to_position = lambda cid, pos, **kw: {}  # type: ignore[method-assign]
            bot.client.get_character = lambda cid: dict(ch_mw06, currentMapId="LW-H0", position={"x": 6, "y": 18})  # type: ignore[method-assign]
            out_w = bot._execute_action_plan(dict(ch_mw06), plan_next, "air", ch_mw06["attributes"])
            self.assertEqual(out_w["status"], "not_in_bank")
            self.assertFalse(out_w["has_key"])
            self.assertEqual(int(bot.state.data.get("dungeon_key_recover_cooldown_until") or 0), 0)
            # Safe fallback: _plan_dungeon_action returns None (neither enters without key nor spams recover_key)
            self.assertIsNone(bot._plan_dungeon_action(dict(ch_mw06, currentMapId="LW-H0", position={"x": 6, "y": 18})))

            # Part C: Bank truly has key & char has no key anywhere initially -> normal recover_key still works when Bank empty
            bot2 = self._make_bot(Path(td) / "b")
            bot2.client.get_bank = lambda cid: {"capacity": 20, "gold": 500, "items": []}  # type: ignore[method-assign]
            rec_calls: list[tuple] = []
            bot2.client.quest_action = lambda cid, act, qid: rec_calls.append((act, qid)) or dict(
                ch_mw06,
                inventory=list(ch_mw06["inventory"]) + [
                    {"id": "rec-k", "definitionId": "rootglass_initiate_key", "quantity": 1, "equipped": False}
                ],
            )  # type: ignore[method-assign]
            plan_ok = bot2._plan_dungeon_action(dict(ch_mw06))
            self.assertIsNotNone(plan_ok)
            assert plan_ok is not None
            self.assertEqual(rec_calls, [("recover_key", "first_rootglass_key")])
            self.assertEqual(plan_ok.kind, "dungeon_enter")
            self.assertTrue(len(bank_items) == 1)

    def test_bank_deposit_guards_never_bank_any_dungeon_keys(self) -> None:
        """Neither _alt_bank_item_sweep nor _free_bag_slots_to_bank may ever deposit any dungeon/type=key item."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            all_keys_inv = [
                {"id": "k-rg-i", "definitionId": "rootglass_initiate_key", "quantity": 1, "equipped": False},
                {"id": "k-rg-b", "definitionId": "rootglass_burrow_key", "quantity": 2, "equipped": False},
                {"id": "k-ah-i", "definitionId": "amberheart_initiate_key", "quantity": 1, "equipped": False},
                {"id": "k-ah-v", "definitionId": "amberheart_vault_key", "quantity": 2, "equipped": False},
                {"id": "k-cs-i", "definitionId": "crownless_initiate_key", "quantity": 1, "equipped": False},
                {"id": "k-cs-s", "definitionId": "crownless_sanctuary_key", "quantity": 2, "equipped": False},
                {"id": "k-custom", "definitionId": "mystery_gate_pass", "quantity": 1, "equipped": False},
                {"id": "safe-dust", "definitionId": "memory_dust", "quantity": 25, "equipped": False},
                {"id": "safe-oak", "definitionId": "oak_log", "quantity": 5, "equipped": False},
            ]
            # Add custom type="key" item to catalog for verification
            bot.catalog.items["mystery_gate_pass"] = {"id": "mystery_gate_pass", "type": "key", "rarity": "rare"}

            # 1) _alt_bank_item_sweep with plenty of free Bank slots (18/20 free)
            char_alt = self._char(cid="alt-1", level=10, map_id="LW-H0", pos={"x": 6, "y": 18}, meals=0, extra_inv=all_keys_inv)
            alt_moves: list[tuple] = []
            bot.client.get_bank = lambda cid: {"capacity": 20, "gold": 1000, "items": [{"id": "b0", "definitionId": "oak_plank", "quantity": 1}]}  # type: ignore[method-assign]
            bot.client.bank_move_item = lambda cid, iid, d, q=1: alt_moves.append((iid, d, q)) or {}  # type: ignore[method-assign]
            moved_alt = bot._alt_bank_item_sweep(char_alt, "alt-1", already_at_bank=True)
            self.assertEqual(moved_alt, 1)
            self.assertEqual(alt_moves, [("safe-dust", "deposit", 25)])

            # 2) _free_bag_slots_to_bank with full bag (19/20 unequipped) -> deposits oak_log, NEVER any key!
            pad = [{"id": f"eq-pad-{i}", "definitionId": f"pad_{i}", "slot": "ring", "equipped": False, "quantity": 1} for i in range(10)]
            char_full = self._char(cid="main-1", level=19, map_id="LW-H0", pos={"x": 6, "y": 18}, meals=0, extra_inv=all_keys_inv + pad)
            ov_moves: list[tuple] = []
            bot.client.bank_move_item = lambda cid, iid, d, q=1: ov_moves.append((iid, d, q)) or {}  # type: ignore[method-assign]
            moved_ov, _ = bot._free_bag_slots_to_bank(char_full, "main-1", target_free_slots=4, already_at_bank=True)
            self.assertEqual(moved_ov, 1)
            self.assertEqual(ov_moves, [("safe-oak", "deposit", 5)])

    def test_shared_has_key_helper_syncs_prep_vitality_repeat_and_enter_guard(self) -> None:
        """All dungeon helpers recognize Bank keys via _dungeon_key_status; _execute_dungeon_enter refuses missing key."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.economy.dungeon_allow_rootglass_repeat = True
            # Populate Bank cache with rootglass_burrow_key (inventory has 0 keys)
            bot._update_bank_snapshot({
                "capacity": 20,
                "gold": 5800,
                "items": [{"id": "bk-rep-1", "definitionId": "rootglass_burrow_key", "quantity": 1}],
            })
            qp_done = [
                ["first_rootglass_key", "complete", [1]],
                ["rootglass_expedition", "complete", [1, 1, 1, 1, 1]],
            ]
            ch_rep = self._char(level=19, hp=210, max_hp=223, meals=14, key_def=None, map_id="LW-H0", qp=qp_done)
            # Repeat farm HP prep recognizes Bank key via shared helper!
            self.assertTrue(bot._is_dungeon_hp_prep_active(ch_rep))
            # Repeat farm dungeon plan recognizes Bank key, checks price, plans fountain heal or withdraw!
            bot.client.market_prices = lambda cid, did: {"lowest": 100, "week": 100, "volume": 5}  # type: ignore[method-assign]
            plan_heal = bot._plan_dungeon_action(ch_rep)
            self.assertIsNotNone(plan_heal)
            assert plan_heal is not None
            self.assertEqual(plan_heal.kind, "dungeon_heal_fountain")
            # At full HP with key in Bank -> plans dungeon_withdraw_key
            ch_rep_full = dict(ch_rep, hp=223)
            plan_w = bot._plan_dungeon_action(ch_rep_full)
            self.assertIsNotNone(plan_w)
            assert plan_w is not None
            self.assertEqual(plan_w.kind, "dungeon_withdraw_key")

            # Defense-in-depth: _execute_dungeon_enter refuses to call enter_dungeon if inventory has 0 keys
            enter_called = {"n": 0}
            bot.client.enter_dungeon = lambda cid, did: enter_called.__setitem__("n", enter_called["n"] + 1) or {}  # type: ignore[method-assign]
            ch_at_mw06_nokey = self._char(key_def=None, map_id="MW-06")
            enter_plan = ActionPlan(
                kind="dungeon_enter", target_map_id="MW-06",
                entity_id="rootglass_warden", entity_pos={"x": 13, "y": 13}, dungeon_id="rootglass", reason="test",
            )
            res_no_key = bot._execute_dungeon_enter(ch_at_mw06_nokey, enter_plan, "air", ch_at_mw06_nokey["attributes"])
            self.assertEqual(res_no_key["status"], "missing_key")
            self.assertEqual(enter_called["n"], 0)


class TestProfitOptV22BossPrep(unittest.TestCase):
    """V2.2: Rootglass RB-05 (Broodmother Vitralis) combat AI, Vitality preservation, element choice & retry gates."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.rg = cls.catalog.raw["dungeons"]["rootglass"]
        cls.av = cls.catalog.raw["dungeons"]["amberheart"]
        cls.cs = cls.catalog.raw["dungeons"]["crownless"]

    def _make_bot(self, tmpdir: Path):
        from bot.bot import DawnGlassBot
        cfg = BotConfig(
            state_dir=tmpdir / "state",
            logs_dir=tmpdir / "logs",
            schedule=ScheduleConfig(
                active_start_hour=0, active_end_hour=24,
                action_delay_min_s=0.0, action_delay_max_s=0.0,
                micro_pause_prob=0.0, random_side_action_prob=0.0, skip_tick_prob=0.0,
                max_session_minutes=60.0,
            ),
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        bot._session_remaining_seconds = lambda: 3600.0  # type: ignore[method-assign]
        return bot

    def _lumen_char(
        self,
        *,
        level: int = 20,
        hp: int = 249,
        max_hp: int = 249,
        attrs: Optional[dict[str, int]] = None,
        spell_ranks: Optional[dict[str, int]] = None,
        meals: int = 14,
        key_def: Optional[str] = "rootglass_initiate_key",
        map_id: str = "MW-06",
    ) -> dict[str, Any]:
        at = dict(attrs or {"air": 59, "earth": 0, "fire": 0, "water": 0, "vitality": 36})
        inv: list[dict[str, Any]] = [
            {"id": f"eq-{i}", "definitionId": "mosswake_hood", "slot": s, "equipped": True, "quantity": 1}
            for i, s in enumerate(("weapon", "head", "boots", "ring", "amulet"))
        ]
        if meals > 0:
            inv.append({"id": "meal-1", "definitionId": "silverfin_chowder", "quantity": meals, "equipped": False})
        if key_def:
            inv.append({"id": "key-1", "definitionId": key_def, "quantity": 1, "equipped": False})
        return {
            "id": "main-lumen",
            "name": "HeroMain",
            "classId": "farstrider",
            "level": level,
            "xp": 800,
            "gold": 150,
            "hp": hp,
            "maxHp": max_hp,
            "energy": 850,
            "currentMapId": map_id,
            "position": {"x": 12, "y": 12},
            "inventory": inv,
            "attributes": at,
            "characterPoints": 0,
            "derivedStats": {
                "air": at.get("air", 0) + 3,
                "earth": at.get("earth", 0),
                "fire": 3,
                "water": 5,
                "vitality": at.get("vitality", 0) + 31,
                "power": 3,
                "maxHp": max_hp,
            },
            "spellRanks": dict(
                spell_ranks
                if spell_ranks is not None
                else {"farstrider_fleet_arrow": 5, "farstrider_thorn_volley": 4, "farstrider_briar_pin": 3}
            ),
            "knownSpellIds": [
                "farstrider_fleet_arrow",
                "farstrider_briar_pin",
                "farstrider_slipstream",
                "farstrider_gale_snare",
                "farstrider_thorn_volley",
                "farstrider_horizon_step",
                "farstrider_tailwind",
                "farstrider_hunters_mark",
            ],
            "professions": [{"id": p, "level": 8} for p in ("woodworker", "miner", "hunter_fisher", "forgecrafter")],
            "questProgress": [
                ["first_rootglass_key", "complete", [1]],
                ["rootglass_expedition", "active", [1, 1, 1, 1, 0]],
            ],
            "achievementProgress": [],
        }

    def test_v22_attribute_allocator_preserves_vitality_and_lifts_lv20_boss_max_hp(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.state.update(dungeon_runs_failed=1, dungeon_fail_level_bump={"rootglass": 2})

            # 1) Lv20 HeroMain currently at 221 HP (air=73, vit=22, base_without_attr_vit=177)
            char_low_hp = self._lumen_char(
                level=20, hp=221, max_hp=221,
                attrs={"air": 73, "earth": 0, "fire": 0, "water": 0, "vitality": 22},
            )
            min_vit = bot._compute_dungeon_min_vitality_points(char_low_hp)
            # target=248 -> deficit=248-177=71 -> ceil(71/2)=36 vit -> maxHp=177+72=249!
            self.assertEqual(min_vit, 36)
            needs_reset, new_attrs = bot.strategy.plan_attribute_allocation(
                20, char_low_hp["attributes"], 0,
                target_element="air", min_vitality_points=min_vit, max_vitality_ratio=0.45,
                preserve_vitality=True,
            )
            self.assertTrue(needs_reset)
            assert new_attrs is not None
            self.assertEqual(new_attrs["vitality"], 36)
            self.assertEqual(new_attrs["air"], 59)
            self.assertEqual(177 + new_attrs["vitality"] * 2, 249)

            # 2) No respec oscillation once at 59 Air / 36 Vit (249 Max HP)
            char_lifted = self._lumen_char(level=20, hp=249, max_hp=249, attrs=new_attrs)
            nr2, na2 = bot.strategy.plan_attribute_allocation(
                20, char_lifted["attributes"], 0,
                target_element="air", min_vitality_points=min_vit, max_vitality_ratio=0.45,
                preserve_vitality=True,
            )
            self.assertFalse(nr2)
            self.assertIsNone(na2)

            # 3) preserve_vitality=True NEVER slashes Vitality (e.g. 31->18 bug after gear vit upgrade)
            respec_keep_vit = bot.strategy.plan_attribute_allocation(
                19, {"air": 59, "earth": 0, "fire": 0, "water": 0, "vitality": 31}, 0,
                target_element="earth", min_vitality_points=17, max_vitality_ratio=0.45,
                preserve_vitality=True,
            )
            self.assertTrue(respec_keep_vit[0])
            assert respec_keep_vit[1] is not None
            self.assertEqual(respec_keep_vit[1]["vitality"], 31)
            self.assertEqual(respec_keep_vit[1]["earth"], 59)

    def test_v22_choose_dungeon_element_data_driven_air_vs_earth(self) -> None:
        # 1) HeroMain Lv20 & Lv21 (Fleet Arrow Rank 5) -> Air wins on cracked Vitralis (6 AP exact!)
        lumen20 = self._lumen_char(level=20)
        self.assertEqual(dungeon_rules.choose_dungeon_element("rootglass", self.rg, lumen20), "air")
        lumen21_earth_overland = self._lumen_char(
            level=21, attrs={"earth": 64, "air": 0, "fire": 0, "water": 0, "vitality": 36}
        )
        self.assertEqual(
            dungeon_rules.choose_dungeon_element("rootglass", self.rg, lumen21_earth_overland, fallback_element="earth"),
            "air",
        )

        # 2) Uninvested / Earth-focused Farstrider (Fleet Arrow Rank 1) -> keeps Earth recommendation
        earth_char = self._lumen_char(
            level=19,
            spell_ranks={"farstrider_fleet_arrow": 1, "farstrider_thorn_volley": 4, "farstrider_briar_pin": 4},
        )
        self.assertEqual(dungeon_rules.choose_dungeon_element("rootglass", self.rg, earth_char), "earth")

        # 3) _execute_dungeon_enter keeps Air & high Vitality (no destructive Earth/18-vit respec!)
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._lumen_char(level=20, hp=249, max_hp=249)
            calls = {"reset": 0, "set_attrs": None, "entered": None}
            bot.client.reset_attributes = lambda cid: calls.__setitem__("reset", calls["reset"] + 1) or {}  # type: ignore[method-assign]
            bot.client.set_attributes = lambda cid, a: calls.__setitem__("set_attrs", dict(a)) or dict(char, attributes=dict(a))  # type: ignore[method-assign]
            bot.client.approach_and_interact = lambda *a, **k: {}  # type: ignore[method-assign]
            bot.client.enter_dungeon = lambda cid, did: calls.__setitem__("entered", did) or {}  # type: ignore[method-assign]
            bot.client.get_character = lambda cid: dict(char, currentMapId="RB-01")  # type: ignore[method-assign]
            plan = ActionPlan(
                kind="dungeon_enter", target_map_id="MW-06",
                entity_id="rootglass_warden", entity_pos={"x": 13, "y": 13}, dungeon_id="rootglass", reason="test",
            )
            out = bot._execute_dungeon_enter(char, plan, "air", char["attributes"])
            self.assertEqual(out["map_id"], "RB-01")
            self.assertEqual(calls["entered"], "rootglass")
            self.assertEqual(calls["reset"], 0)
            self.assertIsNone(calls["set_attrs"])

    def test_v22_rb05_shattering_brood_dodge_and_moving_sight_at_dist_2(self) -> None:
        engine = StrategyEngine(self.catalog, CombatPolicy(), EconomyPolicy())
        prio = dungeon_rules.target_priority_order(["broodmother_vitralis", "glasswing_nibbler", "dewcap"])

        # 1) Player standing inside Shattering Brood marked cross -> MUST dodge out before casting!
        danger = [
            {"x": 5, "y": 5}, {"x": 6, "y": 5}, {"x": 4, "y": 5}, {"x": 5, "y": 6}, {"x": 5, "y": 4}
        ]
        danger_set = {(c["x"], c["y"]) for c in danger}
        battle_brood = {
            "phase": "ACTIVE",
            "arenaId": "dungeon-rb-05-v1",
            "activeUnitId": "player",
            "barriers": [],
            "units": {
                "player": {
                    "id": "player", "team": "player", "alive": True,
                    "position": {"x": 5, "y": 5}, "ap": 6, "mp": 3, "walkedThisTurn": 0,
                    "knownSpellIds": ["farstrider_fleet_arrow", "farstrider_thorn_volley"],
                    "spellRanks": {"farstrider_fleet_arrow": 5},
                },
                "boss": {
                    "id": "boss", "team": "enemy", "alive": True,
                    "encounterType": "broodmother_vitralis",
                    "position": {"x": 5, "y": 7}, "hp": 450, "turnsStarted": 1,
                    "vitralis": {"fissuredUntil": 0, "warning": {"cells": danger, "resolvesOnTurn": 2}},
                },
            },
        }
        cmd_dodge = engine.choose_battle_action(
            battle_brood, "air", {"air": 62, "power": 3}, priority_monster_ids=prio
        )
        self.assertEqual(cmd_dodge["type"], "battle.move")
        dest = (cmd_dodge["destination"]["x"], cmd_dodge["destination"]["y"])
        self.assertNotIn(dest, danger_set)
        # Dodge simultaneously moves >= 2 cells to trigger Moving Sight (+10% dmg + 5% shield)!
        self.assertGreaterEqual(abs(dest[0] - 5) + abs(dest[1] - 5), 2)

        # 2) Even WITHOUT Brood warning, at dist == 2 (V2.1c immobile bug!), Moving Sight MUST move >= 2 cells!
        battle_dist2 = {
            "phase": "ACTIVE",
            "arenaId": "dungeon-rb-05-v1",
            "activeUnitId": "player",
            "barriers": [],
            "units": {
                "player": {
                    "id": "player", "team": "player", "alive": True,
                    "position": {"x": 5, "y": 5}, "ap": 6, "mp": 3, "walkedThisTurn": 0,
                    "knownSpellIds": ["farstrider_fleet_arrow"],
                    "spellRanks": {"farstrider_fleet_arrow": 5},
                },
                "boss": {
                    "id": "boss", "team": "enemy", "alive": True,
                    "encounterType": "broodmother_vitralis",
                    "position": {"x": 5, "y": 7}, "hp": 450, "turnsStarted": 2,
                    "vitralis": {"fissuredUntil": 0},
                },
            },
        }
        cmd_ms = engine.choose_battle_action(
            battle_dist2, "air", {"air": 62, "power": 3}, priority_monster_ids=prio
        )
        self.assertEqual(cmd_ms["type"], "battle.move")
        dest2 = (cmd_ms["destination"]["x"], cmd_ms["destination"]["y"])
        self.assertGreaterEqual(abs(dest2[0] - 5) + abs(dest2[1] - 5), 2)
        self.assertGreaterEqual(abs(dest2[0] - 5) + abs(dest2[1] - 7), 2)

    def test_v22_rb05_egg_crack_hatchling_priority_and_ap_efficient_lethal_cast(self) -> None:
        engine = StrategyEngine(self.catalog, CombatPolicy(), EconomyPolicy())
        prio = dungeon_rules.target_priority_order(["broodmother_vitralis", "glasswing_nibbler", "dewcap"])

        # 1) Adjacent 12-HP Glass Egg beats uncracked boss & picks cheap 2-AP lethal Fleet Arrow over 3-AP Thorn Volley!
        battle_egg = {
            "phase": "ACTIVE",
            "arenaId": "dungeon-rb-05-v1",
            "activeUnitId": "player",
            "barriers": [],
            "units": {
                "player": {
                    "id": "player", "team": "player", "alive": True,
                    "position": {"x": 5, "y": 3}, "ap": 6, "mp": 0, "walkedThisTurn": 2,
                    "knownSpellIds": ["farstrider_fleet_arrow", "farstrider_thorn_volley", "farstrider_briar_pin"],
                    "spellRanks": {"farstrider_fleet_arrow": 5, "farstrider_thorn_volley": 4, "farstrider_briar_pin": 3},
                },
                "boss": {
                    "id": "boss", "team": "enemy", "alive": True,
                    "encounterType": "broodmother_vitralis",
                    "position": {"x": 5, "y": 7}, "hp": 520, "turnsStarted": 2,
                    "vitralis": {"fissuredUntil": 0},
                },
                "boss:egg:1": {
                    "id": "boss:egg:1", "team": "enemy", "alive": True,
                    "encounterType": "glasswing_nibbler",
                    "summon": {"ownerUnitId": "boss", "kind": "egg", "hatchesOnTurn": 4},
                    "position": {"x": 5, "y": 6}, "hp": 12,
                },
            },
        }
        # Even on an Earth build, Fleet Arrow (2 AP, 14 dmg >= 12 HP) MUST beat Thorn Volley (3 AP) to save AP!
        cmd_egg = engine.choose_battle_action(
            battle_egg, "earth", {"earth": 60, "air": 3, "power": 3}, priority_monster_ids=prio
        )
        self.assertEqual(cmd_egg["type"], "battle.cast")
        self.assertEqual(cmd_egg["targetUnitId"], "boss:egg:1")
        self.assertEqual(cmd_egg["spellId"], "farstrider_fleet_arrow")

        # 2) Glasswing Hatchling (24 HP, 14 dmg/turn) beats Vitralis boss!
        battle_hatch = {
            **battle_egg,
            "units": {
                "player": battle_egg["units"]["player"],
                "boss": battle_egg["units"]["boss"],
                "boss:hatch:1": {
                    "id": "boss:hatch:1", "team": "enemy", "alive": True,
                    "encounterType": "glasswing_nibbler",
                    "summon": {"ownerUnitId": "boss", "kind": "hatchling", "firstRound": 3},
                    "position": {"x": 5, "y": 6}, "hp": 24,
                },
            },
        }
        cmd_hatch = engine.choose_battle_action(
            battle_hatch, "air", {"air": 62, "power": 3}, priority_monster_ids=prio
        )
        self.assertEqual(cmd_hatch["type"], "battle.cast")
        self.assertEqual(cmd_hatch["targetUnitId"], "boss:hatch:1")

        # 3) On Earth build facing high-HP Vitralis solo with Hunter's Mark available -> marks boss first!
        battle_mark = {
            **battle_egg,
            "units": {
                "player": {
                    **battle_egg["units"]["player"],
                    "knownSpellIds": ["farstrider_hunters_mark", "farstrider_thorn_volley", "farstrider_briar_pin"],
                },
                "boss": {**battle_egg["units"]["boss"], "vitralis": {"fissuredUntil": 3}},
            },
        }
        cmd_mark = engine.choose_battle_action(
            battle_mark, "earth", {"earth": 60, "power": 3}, priority_monster_ids=prio
        )
        self.assertEqual(cmd_mark["type"], "battle.cast")
        self.assertEqual(cmd_mark["spellId"], "farstrider_hunters_mark")
        self.assertEqual(cmd_mark["targetUnitId"], "boss")

    def test_v22_cooldown_gate_retry_hp_floor_and_overland_chowder_reserve(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            future_cd = int(time.time()) + 86000
            bot.state.update(
                dungeon_cooldown_until={"rootglass": future_cd},
                dungeon_fail_level_bump={"rootglass": 2},
                dungeon_runs_failed=1,
            )
            char_ready = self._lumen_char(level=20, hp=249, max_hp=249, meals=14)

            # 1) During 24h cooldown -> NEVER enter Rootglass or hijack prep loop
            self.assertIsNone(bot._plan_dungeon_action(char_ready))
            self.assertIsNone(bot._plan_dungeon_prep_action(self._lumen_char(level=20, meals=2), None))

            # 2) After cooldown expires, retry gate (level_bump=2) blocks 223 maxHp (< 240 retry floor)
            policy = EconomyPolicy()
            ch_low_retry = self._lumen_char(level=20, hp=223, max_hp=223, meals=14)
            ok_low, why_low = dungeon_rules.dungeon_can_enter(
                self.rg, ch_low_retry, policy, first_story=True, session_remaining_s=3600, level_bump=2
            )
            self.assertFalse(ok_low)
            self.assertEqual(why_low, "max_hp_too_low")

            # 3) At 249 maxHp + 14 chowders + Lv20 + 850 energy + 15m+ session -> PASSES retry gate!
            ok_hi, why_hi = dungeon_rules.dungeon_can_enter(
                self.rg, char_ready, policy, first_story=True, session_remaining_s=3600, level_bump=2
            )
            self.assertTrue(ok_hi, why_hi)

            # 4) AV & CS remain strictly solo-blocked
            ok_av, why_av = dungeon_rules.dungeon_can_enter(
                self.av, char_ready, policy, first_story=True, party_size=1, session_remaining_s=3600
            )
            self.assertFalse(ok_av)
            self.assertEqual(why_av, "solo_not_allowed")
            ok_cs, why_cs = dungeon_rules.dungeon_can_enter(
                self.cs, self._lumen_char(level=28, hp=300, max_hp=300), policy, first_story=True, party_size=1, session_remaining_s=3600
            )
            self.assertFalse(ok_cs)
            self.assertEqual(why_cs, "solo_not_allowed")

            # 5) Overland survival respects 14-bowl chowder reserve (walks to Fountain instead of eating reserve!)
            engine = StrategyEngine(self.catalog, CombatPolicy(), policy)
            dec_res = engine.evaluate_survival(
                hp=180, max_hp=249, energy=800, level=20, current_map="AH-06",
                inventory_counts={"silverfin_chowder": 14}, hp_meal_reserve=14,
            )
            self.assertEqual(dec_res.action, "heal_fountain")
            dec_surplus = engine.evaluate_survival(
                hp=180, max_hp=249, energy=800, level=20, current_map="AH-06",
                inventory_counts={"silverfin_chowder": 15}, hp_meal_reserve=14,
            )
            self.assertEqual(dec_surplus.action, "eat_hp_meal")
            self.assertEqual(dec_surplus.item_id, "silverfin_chowder")

    def test_v22_boss_room_98_heal_and_85_emergency_leave_rules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            # 1) Entering RB-05 at 233/249 (93.6% >= 92% normal, < 98% boss target) with 4 meals -> eats 1 meal to 249!
            state = {"char": self._lumen_char(level=20, hp=233, max_hp=249, meals=4, map_id="RB-05"), "used": 0, "elem": None}

            def use_cons(cid, iid):
                c = dict(state["char"])
                c["hp"] = min(249, int(c["hp"]) + 40)
                state["char"] = c
                state["used"] += 1
                return c

            def engage(char, group, elem, attrs, **kw):
                state["elem"] = elem
                state["char"] = dict(state["char"], currentMapId="MW-06")
                return {"phase": "COMPLETED", "winner": "player"}

            bot.client.get_character = lambda cid: state["char"]  # type: ignore[method-assign]
            bot.client.use_consumable = use_cons  # type: ignore[method-assign]
            bot._engage_encounter_group = engage  # type: ignore[method-assign]
            plan = ActionPlan(kind="dungeon_room", target_map_id="RB-05", reason="boss")
            out = bot._execute_dungeon_room(state["char"], plan, "air", state["char"]["attributes"])
            self.assertEqual(out["status"], "cleared")
            self.assertEqual(state["used"], 1)
            self.assertEqual(state["elem"], "air")

            # 2) Entering RB-05 with 0 meals at 80% HP (< 85% boss leave threshold) -> safe world.leave_dungeon (0 cooldown!)
            char_low = self._lumen_char(level=20, hp=200, max_hp=249, meals=0, map_id="RB-05")
            left = {"n": 0}
            bot.client.leave_dungeon = lambda cid: left.__setitem__("n", left["n"] + 1) or {}  # type: ignore[method-assign]
            bot.client.get_character = lambda cid: dict(char_low, currentMapId="MW-06")  # type: ignore[method-assign]
            out_leave = bot._execute_dungeon_room(char_low, plan, "air", char_low["attributes"])
            self.assertEqual(out_leave["status"], "emergency_left")
            self.assertEqual(left["n"], 1)
            self.assertEqual(bot.state.data.get("dungeon_runs_failed", 0), 0)
            self.assertEqual(bot.state.data.get("dungeon_cooldown_until", {}), {})


class TestV23EncounterRequiredResilience(unittest.TestCase):
    """V2.3: HTTP 422 ENCOUNTER_REQUIRED soft handling on start_battle."""

    def _make_bot(self, td: Path) -> DawnGlassBot:
        secrets = td / "account.json"
        secrets.write_text(json.dumps({
            "email": "test@example.com",
            "password": "secret",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "k",
        }))
        os.chmod(secrets, 0o600)
        cfg = BotConfig(
            auth_mode="wallet",
            secrets_path=secrets,
            wallet_key_path=td / "wallet.json",
            session_path=td / "session.json",
            logs_dir=td / "logs",
            state_dir=td / "state",
            chrome_profile_dir=td / "chrome",
            schedule=ScheduleConfig(
                active_start_hour=0,
                active_end_hour=24,
                action_delay_min_s=0.0,
                action_delay_max_s=0.0,
                micro_pause_prob=0.0,
                random_side_action_prob=0.0,
                skip_tick_prob=0.0,
            ),
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0
        return bot

    def _base_ah04_char(self, groups: list[dict]) -> dict:
        return {
            "id": "c-ah04",
            "name": "HeroMain",
            "classId": "farstrider",
            "level": 20,
            "xp": 4056,
            "hp": 249,
            "derivedStats": {"maxHp": 249},
            "energy": 809,
            "gold": 102,
            "currentMapId": "AH-04",
            "position": {"x": 8, "y": 8},
            "movementRemainingMs": 0,
            "attributes": {"air": 59, "vitality": 36, "earth": 0, "fire": 0, "water": 0},
            "characterPoints": 0,
            "spellPoints": 0,
            "spellRanks": {"farstrider_fleet_arrow": 5, "farstrider_briar_pin": 1},
            "knownSpellIds": ["farstrider_fleet_arrow", "farstrider_briar_pin"],
            "inventory": [],
            "questProgress": [],
            "adventureQuest": {"encounterGroups": groups},
        }

    def _encounter_required_exc(self, char_id: str, *, with_code: bool = True) -> ApiHttpError:
        body = (
            '{"error":{"code":"ENCOUNTER_REQUIRED","message":"Approach a creature group first.","retryable":false},'
            '"meta":{"requestId":"req-v23-1"}}'
        )
        return ApiHttpError(
            422,
            "POST",
            f"/v1/battles/{char_id}/start",
            body,
            code=("ENCOUNTER_REQUIRED" if with_code else None),
        )

    def test_v23_is_encounter_required_vs_too_far_and_other_422(self) -> None:
        exc_code = self._encounter_required_exc("c1", with_code=True)
        exc_msg_only = ApiHttpError(
            422,
            "POST",
            "/v1/battles/c1/start",
            '{"error":{"message":"Approach a creature group first."}}',
            code=None,
        )
        exc_too_far = ApiHttpError(
            422,
            "POST",
            "/v1/battles/c1/start",
            '{"error":{"code":"TOO_FAR","message":"Move closer before starting this battle."}}',
            code="TOO_FAR",
        )
        exc_other_422 = ApiHttpError(
            422,
            "POST",
            "/v1/battles/c1/start",
            '{"error":{"code":"INSUFFICIENT_ENERGY","message":"Not enough energy."}}',
            code="INSUFFICIENT_ENERGY",
        )
        exc_500 = ApiHttpError(
            500,
            "POST",
            "/v1/battles/c1/start",
            '{"error":{"code":"ENCOUNTER_REQUIRED","message":"Approach a creature group first."}}',
            code="ENCOUNTER_REQUIRED",
        )

        self.assertTrue(DawnGlassBot._is_encounter_required_error(exc_code))
        self.assertFalse(DawnGlassBot._is_too_far_error(exc_code))

        self.assertTrue(DawnGlassBot._is_encounter_required_error(exc_msg_only))
        self.assertFalse(DawnGlassBot._is_too_far_error(exc_msg_only))

        self.assertTrue(DawnGlassBot._is_too_far_error(exc_too_far))
        self.assertFalse(DawnGlassBot._is_encounter_required_error(exc_too_far))

        self.assertFalse(DawnGlassBot._is_encounter_required_error(exc_other_422))
        self.assertFalse(DawnGlassBot._is_too_far_error(exc_other_422))
        self.assertFalse(DawnGlassBot._is_encounter_required_error(exc_500))

        # Other 422 errors must still raise from _engage_encounter_group as before
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._base_ah04_char([
                {
                    "id": "roaming-sapcaller-ah-04-1",
                    "mapId": "AH-04",
                    "encounterType": "sapcaller",
                    "enemyEncounterTypes": ["sapcaller"],
                    "position": {"x": 10, "y": 10},
                    "size": 1,
                    "respawnAt": 0,
                }
            ])
            bot.client.approach_and_interact = lambda *a, **kw: {"character": {"id": "c-ah04", "position": {"x": 10, "y": 10}}}
            bot.client.start_battle = lambda cid, eid=None: (_ for _ in ()).throw(exc_other_422)
            with self.assertRaises(ApiHttpError) as ctx:
                bot._engage_encounter_group(char, char["adventureQuest"]["encounterGroups"][0], "air", {"air": 59})
            self.assertEqual(ctx.exception.code, "INSUFFICIENT_ENERGY")

            # Missing group id must NOT call start_battle at all
            start_called = {"n": 0}
            bot.client.start_battle = lambda cid, eid=None: start_called.__setitem__("n", start_called["n"] + 1) or {}
            res_missing = bot._engage_encounter_group(char, {"id": "", "position": {"x": 10, "y": 10}}, "air", {"air": 59})
            self.assertEqual(res_missing["status"], "encounter_unavailable")
            self.assertEqual(start_called["n"], 0)

    def test_v23_encounter_required_recovers_after_refresh_and_reapproach(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            roam_positions = [
                {"x": 12, "y": 9},  # initial
                {"x": 13, "y": 9},  # after 1st ENCOUNTER_REQUIRED refresh
            ]
            state = {
                "roam_idx": 0,
                "start_calls": 0,
                "moves": [],
                "interacts": [],
                "char": self._base_ah04_char([
                    {
                        "id": "roaming-sapcaller-ah-04-1",
                        "mapId": "AH-04",
                        "encounterType": "sapcaller",
                        "enemyEncounterTypes": ["sapcaller"],
                        "position": dict(roam_positions[0]),
                        "size": 1,
                        "respawnAt": 0,
                    }
                ]),
            }

            def _world_snap():
                pos = roam_positions[min(state["roam_idx"], len(roam_positions) - 1)]
                state["char"]["adventureQuest"]["encounterGroups"][0]["position"] = dict(pos)
                return {"character": json.loads(json.dumps(state["char"])), "openBattles": [], "adventureEntities": []}

            bot.client.get_world = lambda cid: _world_snap()
            bot.client.world_move = lambda cid, x, y: (
                state["moves"].append((x, y))
                or state["char"].__setitem__("position", {"x": x, "y": y})
                or _world_snap()
            )
            bot.client.world_interact = lambda cid, eid: state["interacts"].append(eid) or _world_snap()

            def mock_start_battle(cid, enc_id=None):
                state["start_calls"] += 1
                if state["start_calls"] == 1:
                    state["roam_idx"] = 1
                    raise self._encounter_required_exc(cid)
                return {"phase": "COMPLETED", "winner": "player"}

            bot.client.start_battle = mock_start_battle

            sleeps: list[float] = []
            with mock.patch("bot.bot.time.sleep", side_effect=lambda s: sleeps.append(s)):
                res = bot._engage_encounter_group(
                    state["char"],
                    state["char"]["adventureQuest"]["encounterGroups"][0],
                    "air",
                    {"air": 59, "vitality": 36},
                )

            self.assertEqual(res["phase"], "COMPLETED")
            self.assertEqual(res["winner"], "player")
            self.assertEqual(state["start_calls"], 2)
            self.assertEqual(state["moves"], [(12, 9), (13, 9)])
            self.assertEqual(len(state["interacts"]), 2)
            self.assertEqual([round(s, 2) for s in sleeps], [0.35])
            self.assertEqual(bot.state.data.get("consecutive_errors", 0), 0)
            self.assertIsNone(bot.state.data.get("last_error"))

            recs = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines()]
            retries = [r for r in recs if r.get("event") == "start_battle_encounter_required_retry"]
            errs = [r for r in recs if r.get("level") == "ERROR"]
            self.assertEqual(len(retries), 1)
            self.assertEqual(retries[0]["level"], "WARN")
            self.assertEqual(len(errs), 0)

    def test_v23_encounter_required_refresh_gone_returns_unavailable_and_planner_picks_other(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            grp1 = {
                "id": "roaming-sapcaller-ah-04-1",
                "mapId": "AH-04",
                "encounterType": "sapcaller",
                "enemyEncounterTypes": ["sapcaller"],
                "position": {"x": 12, "y": 9},
                "size": 1,
                "respawnAt": 0,
            }
            grp2 = {
                "id": "roaming-sapcaller-ah-04-4",
                "mapId": "AH-04",
                "encounterType": "sapcaller",
                "enemyEncounterTypes": ["sapcaller"],
                "position": {"x": 6, "y": 11},
                "size": 1,
                "respawnAt": 0,
            }
            state = {
                "char": self._base_ah04_char([grp1, grp2]),
                "start_calls": [],
                "gone": False,
            }

            def _world_snap():
                groups = [grp2] if state["gone"] else [grp1, grp2]
                state["char"]["adventureQuest"]["encounterGroups"] = json.loads(json.dumps(groups))
                return {"character": json.loads(json.dumps(state["char"])), "openBattles": [], "adventureEntities": []}

            bot.client.login = lambda prefer_browser=True: None
            bot.client.list_characters = lambda: [json.loads(json.dumps(state["char"]))]
            bot.client.get_character = lambda cid: json.loads(json.dumps(state["char"]))
            bot.client.get_world = lambda cid: _world_snap()
            bot.client.get_battle = lambda cid: (_ for _ in ()).throw(ApiHttpError(404, "GET", f"/v1/battles/{cid}", "none"))
            bot.client.world_move = lambda cid, x, y: (
                state["char"].__setitem__("position", {"x": x, "y": y}) or _world_snap()
            )
            bot.client.world_interact = lambda cid, eid: _world_snap()

            def mock_start(cid, eid=None):
                state["start_calls"].append(eid)
                if eid == "roaming-sapcaller-ah-04-1":
                    state["gone"] = True
                    raise self._encounter_required_exc(cid)
                return {"phase": "COMPLETED", "winner": "player"}

            bot.client.start_battle = mock_start

            # Execute hunt cycle 1: grp1 vanishes on refresh -> encounter_unavailable, 0 errors
            hunt_plan = ActionPlan(kind="hunt", target_map_id="AH-04", monster_id="sapcaller", reason="test hunt AH-04")
            with mock.patch("bot.bot.time.sleep", side_effect=lambda s: None):
                out1 = bot._execute_action_plan(
                    bot._hydrate_char(state["char"]),
                    hunt_plan,
                    "air",
                    {"air": 59, "vitality": 36},
                    world=_world_snap(),
                )
            self.assertEqual(out1["status"], "encounter_unavailable")
            self.assertEqual(out1["encounter_id"], "roaming-sapcaller-ah-04-1")
            self.assertFalse(out1["battle_fought"])
            self.assertEqual(bot.state.data.get("consecutive_errors", 0), 0)
            self.assertIsNone(bot.state.data.get("last_error"))

            # Execute hunt cycle 2: planner selects remaining grp2 and wins
            with mock.patch("bot.bot.time.sleep", side_effect=lambda s: None):
                out2 = bot._execute_action_plan(
                    bot._hydrate_char(state["char"]),
                    hunt_plan,
                    "air",
                    {"air": 59, "vitality": 36},
                    world=_world_snap(),
                )
            self.assertEqual(out2["encounter_id"], "roaming-sapcaller-ah-04-4")
            self.assertTrue(out2["battle_fought"])
            self.assertEqual(out2["battle_winner"], "player")
            self.assertEqual(bot.state.data.get("consecutive_errors", 0), 0)

            recs = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines()]
            gone_evts = [r for r in recs if r.get("event") == "start_battle_encounter_required_gone"]
            errs = [r for r in recs if r.get("level") == "ERROR"]
            self.assertEqual(len(gone_evts), 1)
            self.assertEqual(gone_evts[0]["level"], "INFO")
            self.assertEqual(len(errs), 0)

            # Also verify empty same-map list on get_world refresh treats overland encounter as gone
            char_empty = self._base_ah04_char([grp1])
            bot.client.get_world = lambda cid: {
                "character": {**char_empty, "adventureQuest": {"encounterGroups": []}},
                "adventureEntities": [],
            }
            bot.client.approach_and_interact = lambda *a, **kw: {"character": {"id": "c-ah04", "position": {"x": 12, "y": 9}}}
            bot.client.start_battle = lambda cid, eid=None: (_ for _ in ()).throw(self._encounter_required_exc(cid))
            with mock.patch("bot.bot.time.sleep", side_effect=lambda s: None):
                res_empty = bot._engage_encounter_group(char_empty, grp1, "air", {"air": 59})
            self.assertEqual(res_empty["status"], "encounter_unavailable")
            self.assertEqual(bot.state.data.get("consecutive_errors", 0), 0)

    def test_v23_encounter_required_exhausted_skips_softly_and_rotates_without_error(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            grp_bad = {
                "id": "roaming-sapcaller-ah-04-1",
                "mapId": "AH-04",
                "encounterType": "sapcaller",
                "enemyEncounterTypes": ["sapcaller"],
                "position": {"x": 12, "y": 9},
                "size": 1,
                "respawnAt": 0,
            }
            grp_ok = {
                "id": "roaming-sapcaller-ah-04-4",
                "mapId": "AH-04",
                "encounterType": "sapcaller",
                "enemyEncounterTypes": ["sapcaller"],
                "position": {"x": 5, "y": 11},
                "size": 1,
                "respawnAt": 0,
            }
            state = {
                "char": self._base_ah04_char([grp_bad, grp_ok]),
                "start_calls": [],
            }

            def _world_snap():
                return {"character": json.loads(json.dumps(state["char"])), "openBattles": [], "adventureEntities": []}

            bot.client.get_character = lambda cid: json.loads(json.dumps(state["char"]))
            bot.client.get_world = lambda cid: _world_snap()
            bot.client.world_move = lambda cid, x, y: (
                state["char"].__setitem__("position", {"x": x, "y": y}) or _world_snap()
            )
            bot.client.world_interact = lambda cid, eid: _world_snap()

            def mock_start(cid, eid=None):
                state["start_calls"].append(eid)
                if eid == "roaming-sapcaller-ah-04-1":
                    raise self._encounter_required_exc(cid)
                return {"phase": "COMPLETED", "winner": "player"}

            bot.client.start_battle = mock_start
            hunt_plan = ActionPlan(kind="hunt", target_map_id="AH-04", monster_id="sapcaller", reason="test hunt AH-04")

            sleeps: list[float] = []
            with mock.patch("bot.bot.time.sleep", side_effect=lambda s: sleeps.append(s)):
                out1 = bot._execute_action_plan(
                    bot._hydrate_char(state["char"]),
                    hunt_plan,
                    "air",
                    {"air": 59, "vitality": 36},
                    world=_world_snap(),
                )

            # Strictly bounded: 1 initial + 2 retries = 3 attempts, backoff [0.35, 0.7]
            self.assertEqual(out1["status"], "encounter_required_skipped")
            self.assertEqual(out1["encounter_required_attempts"], 3)
            self.assertFalse(out1["battle_fought"])
            self.assertEqual(state["start_calls"].count("roaming-sapcaller-ah-04-1"), 3)
            self.assertEqual([round(s, 2) for s in sleeps], [0.35, 0.7])
            self.assertIn("roaming-sapcaller-ah-04-1", bot._too_far_skip_until)
            self.assertEqual(bot.state.data.get("consecutive_errors", 0), 0)
            self.assertIsNone(bot.state.data.get("last_error"))

            recs = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines()]
            retries = [r for r in recs if r.get("event") == "start_battle_encounter_required_retry"]
            skips = [r for r in recs if r.get("event") == "start_battle_encounter_required_skipped"]
            errs = [r for r in recs if r.get("level") == "ERROR"]
            self.assertEqual(len(retries), 2)
            self.assertEqual(len(skips), 1)
            self.assertEqual(skips[0]["level"], "WARN")
            self.assertEqual(len(errs), 0)

            # Next hunt cycle skips grp_bad via _too_far_skip_until and fights grp_ok cleanly
            with mock.patch("bot.bot.time.sleep", side_effect=lambda s: None):
                out2 = bot._execute_action_plan(
                    bot._hydrate_char(state["char"]),
                    hunt_plan,
                    "air",
                    {"air": 59, "vitality": 36},
                    world=_world_snap(),
                )
            self.assertEqual(out2["encounter_id"], "roaming-sapcaller-ah-04-4")
            self.assertTrue(out2["battle_fought"])
            self.assertEqual(out2["battle_winner"], "player")

            # Also verify dungeon room soft-skips encounter_required_skipped without 24h fail cooldown
            dg_char = self._base_ah04_char([])
            dg_char["currentMapId"] = "RB-01"
            bot.client.get_character = lambda cid: dict(dg_char)
            bot._engage_encounter_group = lambda *a, **kw: {  # type: ignore[method-assign]
                "status": "encounter_required_skipped",
                "encounter_id": "rootglass-rb-01",
            }
            dg_out = bot._execute_dungeon_room(
                dg_char,
                ActionPlan(kind="dungeon_room", target_map_id="RB-01", reason="test"),
                "air",
                {"air": 59, "vitality": 36},
            )
            self.assertEqual(dg_out["status"], "encounter_required_skipped")
            self.assertEqual(bot.state.data.get("dungeon_runs_failed", 0), 0)
            self.assertEqual(bot.state.data.get("dungeon_cooldown_until", {}), {})


class TestTransientWarnDowngrade(unittest.TestCase):
    """Offline tests for downgrading self-recovering transient events from WARN to INFO while preserving real alerts."""

    def _make_bot(self, tmp_dir: Path) -> DawnGlassBot:
        tmp_dir.mkdir(parents=True, exist_ok=True)
        sec_path = tmp_dir / "account.json"
        sec_path.write_text(json.dumps({
            "email": "transient_test@example.com",
            "password": "pw",
            "registration_status": "wallet_registered",
            "wallet_address": "0x" + "1" * 40,
        }))
        os.chmod(sec_path, 0o600)
        cfg = BotConfig(
            secrets_path=sec_path,
            session_path=tmp_dir / "session.json",
            logs_dir=tmp_dir / "logs",
            state_dir=tmp_dir / "state",
            schedule=ScheduleConfig(
                active_start_hour=7,
                active_start_minute=10,
                active_end_hour=2,
                active_end_minute=10,
                action_delay_min_s=0.0,
                action_delay_max_s=0.0,
                micro_pause_prob=0.0,
                random_side_action_prob=0.0,
                skip_tick_prob=0.0,
            ),
        )
        bot = DawnGlassBot(cfg)
        bot._active_char_id = "char-amber"
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0  # type: ignore[method-assign]
        return bot

    def test_reforming_single_and_repeated_escalation_levels(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            t_active = datetime.datetime(2026, 12, 30, 14, 0, 0, tzinfo=ZoneInfo("Asia/Ho_Chi_Minh")).timestamp()
            orig_cp = bot.scheduler.can_play
            bot.scheduler.can_play = lambda now_ts=None, mutate=True: orig_cp(now_ts=t_active, mutate=mutate)  # type: ignore[method-assign]
            bot.scheduler.clamp_delay_to_active_window = lambda d, now_ts=None: d  # type: ignore[method-assign]
            bot.scheduler.is_within_active_hours = lambda now_ts=None: True  # type: ignore[method-assign]

            # 1) Single reforming transient error -> recovers on next cycle -> logs INFO (not WARN), keeps 3.0s backoff
            mono = {"t": 1000.0}
            seq = [
                ColyseusCommandError("This creature group is still reforming."),
                {"status": "ok", "outcome": {"action": "hunt"}},
                ColyseusCommandError("This creature group is still reforming."),
                {"status": "ok", "outcome": {"action": "hunt"}},
                ColyseusCommandError("This creature group is still reforming."),
                {"status": "paused", "reason": "test_done"},
            ]
            idx = {"i": 0}
            sleeps: list[float] = []

            def fake_cycle(*, allow_idle_skip=True):
                i = idx["i"]
                idx["i"] += 1
                # Advance clock by 120s between cycles (all 3 reforming events occur within 10m = 600s)
                mono["t"] += 120.0
                item = seq[i]
                if isinstance(item, Exception):
                    raise item
                bot.state.update(consecutive_errors=0)
                return item

            bot.run_single_cycle = fake_cycle  # type: ignore[method-assign]
            with mock.patch("bot.bot.time.monotonic", side_effect=lambda: mono["t"]):
                rc, _ = bot.run_session_loop(
                    allow_idle_skip=False,
                    max_transient_errors=3,
                    sleeper=lambda s: sleeps.append(s),
                )

            self.assertEqual(rc, 0)
            # Retry backoff on each attempt=1 reforming error remains 3.0s
            self.assertIn(3.0, sleeps)
            recs = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines() if l.strip()]
            trans = [r for r in recs if r.get("event") == "session_transient_error"]
            self.assertEqual(len(trans), 3)
            # 1st & 2nd occurrences within 10m -> INFO; 3rd occurrence within 10m -> escalates to WARN
            self.assertEqual([r["level"] for r in trans], ["INFO", "INFO", "WARN"])
            self.assertEqual([r["recent_count_10m"] for r in trans], [1, 2, 3])
            self.assertTrue(all(r.get("error_kind") == "creature_reforming" for r in trans))

            # 2) After >10 minutes (>600s), rolling window prunes old timestamps -> single reforming returns to INFO
            lvl_after, kind_after, cnt_after = bot._record_session_transient_and_level(
                ColyseusCommandError("This creature group is still reforming."),
                attempt=1,
                consecutive_errors=1,
                now_mono=mono["t"] + 650.0,
            )
            self.assertEqual((lvl_after, kind_after, cnt_after), ("INFO", "creature_reforming", 1))

            # 3) Two consecutive reforming errors (attempt=2 / consecutive_errors=2) immediately escalate to WARN
            lvl_consec, _, _ = bot._record_session_transient_and_level(
                ColyseusCommandError("This creature group is still reforming."),
                attempt=2,
                consecutive_errors=2,
                now_mono=mono["t"] + 655.0,
            )
            self.assertEqual(lvl_consec, "WARN")

            # 4) Non-self-recovering transient errors (path, active battle conflict, API 503, Timeout) stay WARN on attempt 1
            for non_rec_exc in (
                ColyseusCommandError("No path reaches that cell."),
                ColyseusCommandError("Finish your current battle before performing this action."),
                ApiHttpError(503, "GET", "/v1/world", "service unavailable"),
                TimeoutError("socket timeout"),
            ):
                lvl, _, _ = bot._record_session_transient_and_level(
                    non_rec_exc,
                    attempt=1,
                    consecutive_errors=1,
                    now_mono=mono["t"] + 1500.0,
                )
                self.assertEqual(lvl, "WARN", f"Expected WARN for {non_rec_exc!r}")

    def test_world_command_cooldown_wait_logs_info_with_same_backoff(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            attempts = {"n": 0}

            class _FakeChannel:
                def send_world_command(self, cmd):
                    attempts["n"] += 1
                    if attempts["n"] <= 2:
                        raise ColyseusCommandError("This creature group is still reforming.")
                    return {"character": {"id": "char-amber", "position": {"x": 5, "y": 5}}}

                def close(self):
                    pass

            bot.client._get_world_channel = lambda cid: _FakeChannel()  # type: ignore[method-assign]
            bot.client.wait_movement_ready = lambda cid, extra_jitter_s=0.0: 0.0  # type: ignore[method-assign]

            sleeps: list[float] = []
            with mock.patch("bot.client.time.sleep", side_effect=lambda s: sleeps.append(s)):
                snap = bot.client.world_interact("char-amber", "roaming-capstalker-mw-16-3")

            self.assertEqual(snap["character"]["id"], "char-amber")
            self.assertEqual(attempts["n"], 3)
            self.assertEqual([round(s, 2) for s in sleeps], [0.8, 1.6])

            recs = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines() if l.strip()]
            waits = [r for r in recs if r.get("event") == "world_command_cooldown_wait"]
            self.assertEqual(len(waits), 2)
            self.assertTrue(all(r["level"] == "INFO" for r in waits))
            self.assertEqual([r["attempt"] for r in waits], [1, 2])
            self.assertEqual([r for r in recs if r.get("level") in ("WARN", "ERROR")], [])

    def test_approach_interact_too_far_and_retry_info_and_exhausted_error(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "char-amber"
            enc_id = "roaming-capstalker-mw-16-3"
            char = {
                "id": cid,
                "name": "AltTwo",
                "level": 9,
                "currentMapId": "MW-16",
                "position": {"x": 11, "y": 15},
                "hp": 140,
                "maxHp": 149,
                "energy": 900,
                "adventureQuest": {
                    "encounterGroups": [
                        {
                            "id": enc_id,
                            "mapId": "MW-16",
                            "encounterType": "capstalker",
                            "enemyEncounterTypes": ["capstalker"],
                            "position": {"x": 11, "y": 15},
                            "size": 1,
                            "respawnAt": 0,
                        }
                    ]
                },
            }

            def _world_snap():
                return {"character": json.loads(json.dumps(char)), "openBattles": [], "adventureEntities": []}

            interact_calls = {"n": 0}
            start_calls = {"n": 0}

            bot.client.wait_movement_ready = lambda c, extra_jitter_s=0.0: 0.0  # type: ignore[method-assign]
            bot.client.get_world = lambda c: _world_snap()  # type: ignore[method-assign]
            bot.client.world_move = lambda c, x, y: _world_snap()  # type: ignore[method-assign]
            bot.client.get_latest_encounter_group = lambda c, m, e, snap=None: char["adventureQuest"]["encounterGroups"][0]  # type: ignore[method-assign]

            def fake_interact(c, eid):
                interact_calls["n"] += 1
                if interact_calls["n"] == 1:
                    raise ColyseusCommandError("Move closer before interacting.")
                return _world_snap()

            def fake_start(c, eid=None):
                start_calls["n"] += 1
                if start_calls["n"] == 1:
                    raise ApiHttpError(
                        422,
                        "POST",
                        f"/v1/battles/{cid}/start",
                        '{"error":{"code":"TOO_FAR","message":"Move closer before starting this battle.","retryable":false}}',
                    )
                return {"phase": "COMPLETED", "winner": "player"}

            bot.client.world_interact = fake_interact  # type: ignore[method-assign]
            bot.client.start_battle = fake_start  # type: ignore[method-assign]
            bot._run_battle_to_completion = lambda *a, **kw: {"phase": "COMPLETED", "winner": "player", "turns": 5}  # type: ignore[method-assign]

            with mock.patch("bot.bot.time.sleep", return_value=None):
                res = bot._engage_encounter_group(
                    char,
                    char["adventureQuest"]["encounterGroups"][0],
                    "earth",
                    {"earth": 25},
                )

            self.assertEqual(res["winner"], "player")
            recs = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines() if l.strip()]
            approach_evs = [r for r in recs if r.get("event") == "approach_interact_too_far"]
            retry_evs = [r for r in recs if r.get("event") == "start_battle_too_far_retry"]
            self.assertEqual(len(approach_evs), 1)
            self.assertEqual(approach_evs[0]["level"], "INFO")
            self.assertEqual(len(retry_evs), 1)
            self.assertEqual(retry_evs[0]["level"], "INFO")
            self.assertEqual([r for r in recs if r.get("level") in ("WARN", "ERROR")], [])

            # Also verify exhausted TOO_FAR retries emit start_battle_too_far_exhausted at ERROR
            bot.client.start_battle = lambda c, eid=None: (_ for _ in ()).throw(  # type: ignore[method-assign]
                ApiHttpError(
                    422,
                    "POST",
                    f"/v1/battles/{cid}/start",
                    '{"error":{"code":"TOO_FAR","message":"Move closer before starting this battle.","retryable":false}}',
                )
            )
            with mock.patch("bot.bot.time.sleep", return_value=None):
                res_ex = bot._engage_encounter_group(
                    char,
                    char["adventureQuest"]["encounterGroups"][0],
                    "earth",
                    {"earth": 25},
                    max_too_far_retries=2,
                )
            self.assertEqual(res_ex["status"], "too_far_skipped")
            recs2 = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines() if l.strip()]
            ex_evs = [r for r in recs2 if r.get("event") == "start_battle_too_far_exhausted"]
            all_retries = [r for r in recs2 if r.get("event") == "start_battle_too_far_retry"]
            self.assertEqual(len(ex_evs), 1)
            self.assertEqual(ex_evs[0]["level"], "ERROR")
            self.assertTrue(all(r["level"] == "INFO" for r in all_retries))

    def test_critical_events_preserve_warn_and_error_levels(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            t_active = datetime.datetime(2026, 12, 30, 14, 0, 0, tzinfo=ZoneInfo("Asia/Ho_Chi_Minh")).timestamp()
            orig_cp = bot.scheduler.can_play
            orig_eb = bot.scheduler.end_session_with_break
            bot.scheduler.can_play = lambda now_ts=None, mutate=True: orig_cp(now_ts=t_active, mutate=mutate)  # type: ignore[method-assign]
            bot.scheduler.end_session_with_break = lambda **kw: orig_eb(now_ts=t_active, **kw)  # type: ignore[method-assign]

            # 1) Non-retryable API 400 error -> cycle_error remains ERROR
            bot.run_single_cycle = lambda allow_idle_skip=True: (_ for _ in ()).throw(ApiHttpError(400, "POST", "/v1/test", "bad request"))  # type: ignore[method-assign]
            rc, payload = bot.run_session_loop(allow_idle_skip=False)
            self.assertEqual(rc, 0)
            self.assertEqual(payload["reason"], "api_error_graceful_end")

            # 2) Encounter loss blacklist -> encounter_lost_blacklisted remains WARN
            bot._record_overland_encounter_loss(
                "char-amber",
                "MW-16",
                {"id": "roaming-capstalker-mw-16-1", "encounterType": "capstalker", "enemyEncounterTypes": ["capstalker"], "size": 2},
            )

            # 3) Bag full market recoveries skip -> market_recoveries_skipped_bag_full remains WARN
            bot._emit_recoveries_skipped_throttled(
                char_id="char-amber",
                recoveries=2,
                bag_used=60,
                bag_cap=60,
            )

            recs = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines() if l.strip()]
            by_ev = {r["event"]: r["level"] for r in recs}
            self.assertEqual(by_ev.get("cycle_error"), "ERROR")
            self.assertEqual(by_ev.get("encounter_lost_blacklisted"), "WARN")
            self.assertEqual(by_ev.get("market_recoveries_skipped_bag_full"), "WARN")


class TestV24BagRecoveriesCraftAndMarketFixes(unittest.TestCase):
    """V2.4: Selective reserve-preserving recoveries, craft bag precheck, MARKET_TOO_FAR fix, bank consolidation & energy meal free-bag."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()

    def _make_bot(self, td_path: Path) -> DawnGlassBot:
        from bot.bot import DawnGlassBot as _Bot
        from bot.config import BotConfig as _Cfg, ScheduleConfig as _Sched
        td_path.mkdir(parents=True, exist_ok=True)
        sec = td_path / "account.json"
        sec.write_text(json.dumps({
            "email": "v24@example.com",
            "password": "AuditPassword123!",
            "registration_status": "wallet_registered",
            "turnstile_site_key": "0x4AAA",
            "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A",
        }), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = _Cfg(
            secrets_path=sec,
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            schedule=_Sched(active_start_hour=0, active_end_hour=24, action_delay_min_s=0.0, action_delay_max_s=0.0, micro_pause_prob=0.0),
        )
        bot = _Bot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0  # type: ignore[method-assign]
        return bot

    def _char(
        self,
        *,
        cid: str = "main-1",
        level: int = 24,
        gold: int = 150,
        energy: int = 840,
        map_id: str = "LW-H0",
        pos: Optional[dict[str, int]] = None,
        inv: Optional[list[dict[str, Any]]] = None,
        profs: Optional[list[dict[str, Any]]] = None,
    ) -> dict[str, Any]:
        return {
            "id": cid,
            "name": "HeroMain",
            "level": level,
            "hp": 291,
            "maxHp": 291,
            "derivedStats": {"maxHp": 291},
            "energy": energy,
            "gold": gold,
            "bagUpgrades": 0,
            "currentMapId": map_id,
            "position": dict(pos) if pos else {"x": 8, "y": 6},
            "inventory": list(inv) if inv is not None else [],
            "questProgress": [],
            "professions": profs if profs is not None else [
                {"id": "woodworker", "level": 6, "xp": 0},
                {"id": "miner", "level": 3, "xp": 0},
                {"id": "hunter_fisher", "level": 9, "xp": 0},
                {"id": "forgecrafter", "level": 1, "xp": 0},
            ],
        }

    def _read_events(self, bot: DawnGlassBot) -> list[dict[str, Any]]:
        p = bot.config.logs_dir / "bot_events.jsonl"
        if not p.exists():
            return []
        return [json.loads(ln) for ln in p.read_text(encoding="utf-8").splitlines() if ln.strip()]

    def test_v24_selective_recoveries_bag_full_bank_full_and_bank_merge_drains_without_blocking_reserve(self) -> None:
        """20/20 bag + Bank full -> no spam, no crash; 19/20 bag -> claims bank-mergeable recoveries & merges to Bank (0 net slots), defers illiquid clutter."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            # Part A: 20/20 bag + Bank at reserve (18/20) + structured BATTLE_LOOT recoveries with NO bag overlap -> 0 claims, throttled
            inv20 = [{"id": f"i-{k}", "definitionId": "glass_dust", "quantity": 1, "equipped": False} for k in range(20)]
            recs_live = [
                {"id": f"rec-wr-{k}", "reason": "BATTLE_LOOT", "item": {"definitionId": "warm_resin", "quantity": 1}}
                for k in range(3)
            ] + [
                {"id": "rec-hh-1", "reason": "BATTLE_LOOT", "item": {"definitionId": "hushhorn_hair", "quantity": 1}},
                {"id": "rec-sb-1", "reason": "BATTLE_LOOT", "item": {"definitionId": "silent_bell", "quantity": 1}},
            ]
            bank_items = [
                {"id": "b-wr", "definitionId": "warm_resin", "quantity": 37},
            ] + [{"id": f"b-pad-{k}", "definitionId": "oak_log", "quantity": 10} for k in range(17)]
            bot._bank_items_cache = list(bank_items)

            state = {
                "inv": list(inv20),
                "bank": list(bank_items),
                "recs": list(recs_live),
                "pos": {"x": 8, "y": 6},
                "claimed": [],
                "bank_deposits": [],
            }

            def get_char(cid: str) -> dict[str, Any]:
                return self._char(cid=cid, inv=list(state["inv"]), pos=dict(state["pos"]))

            def move_to_pos(cid: str, pos: dict[str, Any], **kw: Any) -> dict[str, Any]:
                state["pos"] = {"x": int(pos["x"]), "y": int(pos["y"])}
                return {"character": get_char(cid)}

            def get_bank(cid: str) -> dict[str, Any]:
                return {"capacity": 20, "gold": 10000, "items": list(state["bank"])}

            def bank_move(cid: str, item_id: str, direction: str, qty: int = 1) -> dict[str, Any]:
                self.assertEqual(direction, "deposit")
                found = next(i for i in state["inv"] if i["id"] == item_id)
                state["inv"] = [i for i in state["inv"] if i["id"] != item_id]
                existing = next((b for b in state["bank"] if b["definitionId"] == found["definitionId"]), None)
                self.assertIsNotNone(existing)
                existing["quantity"] += qty
                state["bank_deposits"].append((found["definitionId"], qty))
                return {"bank": {"capacity": 20, "gold": 10000, "items": list(state["bank"])}}

            def claim_rec(cid: str, rid: str) -> dict[str, Any]:
                rec = next(r for r in state["recs"] if r["id"] == rid)
                state["recs"] = [r for r in state["recs"] if r["id"] != rid]
                did = rec["item"]["definitionId"]
                qty = rec["item"]["quantity"]
                existing = next((i for i in state["inv"] if i["definitionId"] == did), None)
                if existing:
                    existing["quantity"] += qty
                else:
                    state["inv"].append({"id": f"inv-{rid}", "definitionId": did, "quantity": qty, "equipped": False})
                state["claimed"].append(rid)
                return get_char(cid)

            bot.client.get_character = get_char  # type: ignore[method-assign]
            bot.client.move_to_position = move_to_pos  # type: ignore[method-assign]
            bot.client.get_bank = get_bank  # type: ignore[method-assign]
            bot.client.bank_move_item = bank_move  # type: ignore[method-assign]
            bot.client.market_events = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_recoveries = lambda cid: list(state["recs"])  # type: ignore[method-assign]
            bot.client.market_claim_recovery = claim_rec  # type: ignore[method-assign]
            bot.client.market_listings = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}  # type: ignore[method-assign]

            bot._market_sync_and_sell(get_char("main-1"), "air")
            bot._market_sync_and_sell(get_char("main-1"), "air")
            self.assertEqual(state["claimed"], [])
            skips_a = [e for e in self._read_events(bot) if e.get("event") == "market_recoveries_skipped_bag_full"]
            self.assertEqual(len(skips_a), 1)  # throttled!

            # Part B: Open 1 slot (19/20) -> selectively claims all 3 warm_resin (1 temp slot -> bank-merged -> 0 net slots!),
            # defers illiquid hushhorn_hair & silent_bell to protect bag reserve (emits INFO, 0 new WARN!)
            state["inv"].pop()
            self.assertEqual(len(state["inv"]), 19)
            res_b = bot._market_sync_and_sell(get_char("main-1"), "air")
            self.assertTrue(res_b["ok"])
            self.assertEqual(sorted(state["claimed"]), ["rec-wr-0", "rec-wr-1", "rec-wr-2"])
            self.assertEqual(state["bank_deposits"], [("warm_resin", 3)])
            # Bag STILL has 1 free slot (19/20), NOT jammed to 20/20!
            self.assertEqual(len(state["inv"]), 19)
            # Remaining 2 illiquid recoveries safely deferred with INFO (no extra WARN!)
            self.assertEqual(len(state["recs"]), 2)
            events_b = self._read_events(bot)
            self.assertEqual(len([e for e in events_b if e.get("event") == "market_recoveries_skipped_bag_full"]), 1)
            deferred_evs = [e for e in events_b if e.get("event") == "market_recoveries_deferred_reserve"]
            self.assertEqual(len(deferred_evs), 1)
            self.assertEqual(deferred_evs[0]["level"], "INFO")

            # Part C: With 4 free slots (16/20), planner claims at most 2 new illiquid defs so >=2 free slots remain!
            state["inv"] = state["inv"][:16]
            plan_c = market_rules.plan_selective_recoveries(
                [
                    {"id": "r1", "item": {"definitionId": "hushhorn_hair", "quantity": 1}},
                    {"id": "r2", "item": {"definitionId": "silent_bell", "quantity": 1}},
                    {"id": "r3", "item": {"definitionId": "pale_hoof", "quantity": 1}},
                ],
                get_char("main-1"),
                self.catalog.items,
                bot.config.economy,
                bag_used=16,
                bag_cap=20,
            )
            self.assertEqual(len(plan_c["claim_ids"]), 2)
            self.assertEqual(plan_c["projected_free_after_claims"], 2)
            self.assertEqual(plan_c["deferred_count"], 1)

    def test_v24_craft_precheck_blocks_inventory_full_and_allows_when_slot_or_merge(self) -> None:
        """20/20 bag skips rough_mosscloth pre-API (0 422 calls); 19/20 protects reserve unless merging; 18/20 crafts normally."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            craft_calls: list[tuple[str, int]] = []
            move_calls: list[dict[str, Any]] = []

            def fake_craft(cid: str, rid: str, wsid: str, quantity: int = 1) -> dict[str, Any]:
                craft_calls.append((rid, quantity))
                return {"result": "ok"}

            bot.client.market_listings = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_prices = lambda cid, did: (
                {"lowest": 99, "week": 100, "volume": 5}
                if did == "rough_mosscloth"
                else {"lowest": 1.5, "week": 1.7, "volume": 500}
            )  # type: ignore[method-assign]
            bot.client.move_to_position = lambda cid, pos, **kw: move_calls.append(pos) or {"character": {}}  # type: ignore[method-assign]
            bot.client.craft_recipe = fake_craft  # type: ignore[method-assign]

            # 1) 20/20 bag with moss_fibre x19, 0 rough_mosscloth -> precheck blocks BEFORE move or craft API!
            inv20 = [{"id": "mf-1", "definitionId": "moss_fibre", "quantity": 19, "equipped": False}] + [
                {"id": f"p-{k}", "definitionId": "glass_dust", "quantity": 1, "equipped": False} for k in range(19)
            ]
            char20 = self._char(inv=inv20)
            bot.client.get_character = lambda cid: char20  # type: ignore[method-assign]
            res20 = bot._craft_arbitrage_at_hub(char20, "air")
            self.assertEqual(res20["executed"], 0)
            self.assertEqual(craft_calls, [])
            self.assertEqual(move_calls, [])
            evs = self._read_events(bot)
            self.assertEqual([e for e in evs if e.get("event") == "craft_arbitrage_failed"], [])
            skip_evs = [e for e in evs if e.get("event") == "craft_arbitrage_skipped_bag_full"]
            self.assertEqual(len(skip_evs), 1)
            self.assertEqual(skip_evs[0]["level"], "INFO")

            # 2) 19/20 bag without rough_mosscloth -> arbitrage reserve guard (min_free_after=1) skips cleanly
            char19 = self._char(inv=inv20[:19])
            bot.client.get_character = lambda cid: char19  # type: ignore[method-assign]
            res19 = bot._craft_arbitrage_at_hub(char19, "air")
            self.assertEqual(res19["executed"], 0)
            self.assertEqual(craft_calls, [])

            # 3) 20/20 bag WITH existing rough_mosscloth stack -> merges_existing_stack (0 new slots!) -> CRAFTS!
            inv20_merge = list(inv20[:19]) + [
                {"id": "rm-exist", "definitionId": "rough_mosscloth", "quantity": 2, "equipped": False}
            ]
            char20_m = self._char(inv=inv20_merge)
            bot.client.get_character = lambda cid: char20_m  # type: ignore[method-assign]
            res_m = bot._craft_arbitrage_at_hub(char20_m, "air")
            self.assertEqual(res_m["executed"], 1)
            self.assertEqual(craft_calls[0][0], "rough_mosscloth")

            # 4) 18/20 bag (2 free slots) without rough_mosscloth -> crafts normally (leaves 1 reserve slot)!
            craft_calls.clear()
            char18 = self._char(inv=inv20[:18])
            bot.client.get_character = lambda cid: char18  # type: ignore[method-assign]
            res18 = bot._craft_arbitrage_at_hub(char18, "air")
            self.assertEqual(res18["executed"], 1)
            self.assertEqual(craft_calls[0][0], "rough_mosscloth")

            # 5) Self-supply silverfin_broth skipped when bag tight (19/20, 0 broth), allowed when plenty of slots
            rec_broth = self.catalog.recipes["silverfin_broth"]
            self.assertIsNone(
                craft_rules.evaluate_self_supply(
                    rec_broth, char19, {"silverfin": 10, "moss_fibre": 10, "silverfin_chowder": 14},
                    self.catalog, bot.config.economy, bag_used=19, bag_cap=20,
                )
            )
            self.assertIsNotNone(
                craft_rules.evaluate_self_supply(
                    rec_broth, char18, {"silverfin": 10, "moss_fibre": 10, "silverfin_chowder": 14},
                    self.catalog, bot.config.economy, bag_used=15, bag_cap=20,
                )
            )

    def test_v24_market_too_far_stale_bank_pos_fix_and_silent_cache_fallback(self) -> None:
        """Moving to Bank with 0 deposits refreshes char position so Market re-moves properly; MARKET_TOO_FAR falls back silently without WARN spam."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.economy.enable_craft_arbitrage = False
            # Reproduce exact live bug: char starts at Market (8,6), bag 20/20, Bank full (18/20).
            # Step (c3) walks to Bank (6,18) and deposits 0 items -> MUST refresh pos to (6,18) so step (e) walks back to (8,6)!
            inv20 = [{"id": "mf-1", "definitionId": "moss_fibre", "quantity": 20, "equipped": False}] + [
                {"id": f"p-{k}", "definitionId": "glass_dust", "quantity": 1, "equipped": False} for k in range(19)
            ]
            state = {"pos": {"x": 8, "y": 6}, "moves": []}

            def get_char(cid: str) -> dict[str, Any]:
                return self._char(cid=cid, inv=list(inv20), pos=dict(state["pos"]))

            def move_to_pos(cid: str, pos: dict[str, Any], **kw: Any) -> dict[str, Any]:
                cur = kw.get("current_pos")
                force = bool(kw.get("force_move"))
                # Simulate DawnGlassClient.move_to_position early-return when current_pos == pos and not force!
                if not force and isinstance(cur, dict) and cur.get("x") == pos.get("x") and cur.get("y") == pos.get("y"):
                    return {"character": {"position": dict(cur)}}
                state["pos"] = {"x": int(pos["x"]), "y": int(pos["y"])}
                state["moves"].append((state["pos"]["x"], state["pos"]["y"]))
                return {"character": get_char(cid)}

            def market_def_strict(cid: str, did: str) -> dict[str, Any]:
                if state["pos"] != {"x": 8, "y": 6}:
                    raise ApiHttpError(
                        422, "GET", f"/v1/market/{cid}?definition={did}",
                        '{"error":{"code":"MARKET_TOO_FAR","message":"Visit Dawnglass Market to trade with other Tracebearers."}}',
                        code="MARKET_TOO_FAR",
                    )
                return {"catalog": [], "equipment": []}

            bot.client.get_character = get_char  # type: ignore[method-assign]
            bot.client.move_to_position = move_to_pos  # type: ignore[method-assign]
            bot.client.get_bank = lambda cid: {"capacity": 20, "gold": 5000, "items": [{"id": f"b-{k}", "definitionId": "iron_ore", "quantity": 5} for k in range(18)]}  # type: ignore[method-assign]
            bot.client.market_events = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_recoveries = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_listings = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_prices = lambda cid, did: {"lowest": 1.3, "week": 1.7, "volume": 500}  # type: ignore[method-assign]
            bot.client.market_definition = market_def_strict  # type: ignore[method-assign]
            bot.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}  # type: ignore[method-assign]

            res = bot._town_hub_routine(get_char("main-1"), "air", proactive_trip=False)
            self.assertEqual(res["status"], "ok")
            # Walked to Bank (6,18) AND walked back to Market (8,6) — ZERO MARKET_TOO_FAR errors!
            self.assertIn((6, 18), state["moves"])
            self.assertEqual(state["pos"], {"x": 8, "y": 6})
            evs = self._read_events(bot)
            self.assertEqual([e for e in evs if e.get("event") == "market_price_fetch_failed"], [])

            # Part B: Even if server ALWAYS raises 422 MARKET_TOO_FAR -> 0 WARN spam, single throttled INFO + cache reuse!
            bot2 = self._make_bot(Path(td) / "b2")
            bot2.market_state.update(price_cache={
                "oak_log": {"fetched_at": 1, "lowest": 1.0, "week": 1.2, "month": 1.2, "volume": 100}
            })

            def always_too_far(*a: Any, **kw: Any) -> Any:
                raise ApiHttpError(
                    422, "GET", "/v1/market/main-1?definition=moss_fibre",
                    '{"error":{"code":"MARKET_TOO_FAR","message":"Visit Dawnglass Market to trade with other Tracebearers."}}',
                    code="MARKET_TOO_FAR",
                )

            c2 = self._char(inv=[
                {"id": "mf-1", "definitionId": "moss_fibre", "quantity": 20, "equipped": False},
                {"id": "gd-1", "definitionId": "glass_dust", "quantity": 20, "equipped": False},
            ])
            bot2.client.get_character = lambda cid: c2  # type: ignore[method-assign]
            bot2.client.move_to_position = lambda cid, pos, **kw: {"character": c2}  # type: ignore[method-assign]
            bot2.client.market_events = lambda cid: []  # type: ignore[method-assign]
            bot2.client.market_recoveries = lambda cid: []  # type: ignore[method-assign]
            bot2.client.market_listings = lambda cid: []  # type: ignore[method-assign]
            bot2.client.market_prices = always_too_far  # type: ignore[method-assign]
            bot2.client.market_definition = always_too_far  # type: ignore[method-assign]
            bot2.client.market_report = always_too_far  # type: ignore[method-assign]

            bot2._market_sync_and_sell(c2, "air")
            # _price_cached falls back to stale cache silently on MARKET_TOO_FAR
            stale = bot2._price_cached("main-1", "oak_log", persist=False)
            self.assertIsNotNone(stale)
            self.assertEqual(stale["volume"], 100)
            evs2 = self._read_events(bot2)
            self.assertEqual([e for e in evs2 if e.get("event") in ("market_price_fetch_failed", "market_report_failed")], [])
            info_far = [e for e in evs2 if e.get("event") == "market_sync_skipped_too_far"]
            self.assertEqual(len(info_far), 1)
            self.assertEqual(info_far[0]["level"], "INFO")

    def test_v24_free_bag_energy_meal_and_bank_consolidation_preserve_guardrails(self) -> None:
        """Consumes silverfin_broth (never chowder) when bag tight; consolidates tight Bank stacks while protecting Boss Cards/keys/valuable items."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            # Part A: Out-of-combat energy meal frees 1 slot from 20/20 -> 19/20, never touches silverfin_chowder
            inv = [
                {"id": "broth-1", "definitionId": "silverfin_broth", "quantity": 2, "equipped": False},
                {"id": "chowder-1", "definitionId": "silverfin_chowder", "quantity": 2, "equipped": False},
            ] + [{"id": f"x-{k}", "definitionId": "glass_dust", "quantity": 1, "equipped": False} for k in range(18)]
            state_e = {"inv": list(inv), "energy": 840, "used_ids": []}

            def use_cons(cid: str, iid: str) -> dict[str, Any]:
                state_e["used_ids"].append(iid)
                state_e["energy"] += 50
                for it in list(state_e["inv"]):
                    if it["id"] == iid:
                        it["quantity"] -= 1
                        if it["quantity"] <= 0:
                            state_e["inv"].remove(it)
                return self._char(cid=cid, inv=list(state_e["inv"]), energy=state_e["energy"])

            bot.client.use_consumable = use_cons  # type: ignore[method-assign]
            char_after, freed = bot._consume_energy_meal_for_bag_space(
                self._char(inv=list(state_e["inv"]), energy=840), "main-1"
            )
            self.assertTrue(freed)
            self.assertEqual(state_e["used_ids"], ["broth-1", "broth-1"])
            self.assertEqual(bot._bag_used_and_cap(char_after), (19, 20))
            self.assertTrue(any(i["id"] == "chowder-1" for i in char_after["inventory"]))

            # Part B: Bank consolidation withdrawals protect Boss Cards, dungeon keys, cards, equipment, dust, bound, epic
            alt_inv = [
                {"id": "a-ore", "definitionId": "iron_ore", "quantity": 16, "equipped": False},
                {"id": "a-cloth", "definitionId": "rough_mosscloth", "quantity": 5, "equipped": False},
            ] + [{"id": f"a-p-{k}", "definitionId": "glass_dust", "quantity": 1, "equipped": False} for k in range(14)]
            alt_char = self._char(cid="alt-2", level=12, inv=alt_inv)  # 16/20 -> 4 free slots
            bank_items = [
                {"id": "b-boss", "definitionId": "broodmother_vitralis_card", "quantity": 1},
                {"id": "b-key1", "definitionId": "amberheart_vault_key", "quantity": 1},
                {"id": "b-key2", "definitionId": "rootglass_burrow_key", "quantity": 2},
                {"id": "b-dust", "definitionId": "memory_dust", "quantity": 50},
                {"id": "b-eq", "definitionId": "glasswing_charm", "slot": "amulet", "rarity": "rare", "quantity": 1},
                {"id": "b-bound", "definitionId": "iron_ore", "bound": True, "quantity": 5},
                {"id": "b-epic", "definitionId": "moss_fibre", "rarity": "epic", "quantity": 5},
                {"id": "b-ore", "definitionId": "iron_ore", "quantity": 39},
                {"id": "b-cloth", "definitionId": "rough_mosscloth", "quantity": 17},
                {"id": "b-oak", "definitionId": "oak_log", "quantity": 134},
            ]
            price_cache = {
                "oak_log": {"prices": {"lowest": 0.9, "week": 1.22, "volume": 4520}},
                "rough_mosscloth": {"prices": {"lowest": 99, "week": 100, "volume": 1}},
            }
            plan = market_rules.select_bank_consolidation_withdrawals(
                alt_char,
                bank_items,
                self.catalog.items,
                bot.config.economy,
                bag_used=16,
                bag_cap=20,
                price_cache=price_cache,
                active_counts_by_def={},
            )
            chosen_ids = {s["item_id"] for s in plan}
            # Zero-bag-slot merges chosen first (iron_ore & rough_mosscloth), plus liquid 100x oak_log!
            self.assertIn("b-ore", chosen_ids)
            self.assertIn("b-cloth", chosen_ids)
            self.assertIn("b-oak", chosen_ids)
            oak_step = next(s for s in plan if s["item_id"] == "b-oak")
            self.assertEqual(oak_step["quantity"], 100)
            # Every protected item untouched
            for prot in ("b-boss", "b-key1", "b-key2", "b-dust", "b-eq", "b-bound", "b-epic"):
                self.assertNotIn(prot, chosen_ids)

    def test_v24_proactive_cancel_protects_last_bag_slot_and_handles_market_too_far(self) -> None:
        """Proactive cancel never eats the last free bag slot for a new stack, merges cleanly when stack exists, and aborts softly on MARKET_TOO_FAR."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            now = int(time.time())
            bot.market_state.update(listing_meta={
                "L-sap-1": {"char_id": "main-1", "def_id": "singing_sap", "item_id": "sap-1", "qty": 10, "total_price": 1169, "listed_at": now - 30 * 3600, "reprice_count": 0},
            })
            listings = [{"id": "L-sap-1", "status": "ACTIVE", "quantity": 10, "totalPrice": 1169, "item": {"definitionId": "singing_sap"}}]
            canceled: list[str] = []
            bot.client.market_cancel_listing = lambda cid, lid: canceled.append(lid) or {}  # type: ignore[method-assign]
            bot.client.market_prices = lambda cid, did: {"lowest": 95, "week": 75.15, "volume": 10}  # type: ignore[method-assign]
            bot.client.market_definition = lambda cid, did: {"catalog": [], "equipment": []}  # type: ignore[method-assign]

            # 19/20 bag WITHOUT singing_sap -> proactive cancel skipped to protect last reserve slot!
            inv19_no_sap = [{"id": f"x-{k}", "definitionId": "glass_dust", "quantity": 1, "equipped": False} for k in range(19)]
            self.assertFalse(
                bot._maybe_cancel_overpriced_listing(self._char(inv=inv19_no_sap), "main-1", listings, proactive_stale_only=True)
            )
            self.assertEqual(canceled, [])

            # 19/20 bag WITH singing_sap -> merges into existing stack (0 new slots!) -> cancels cleanly!
            inv19_with_sap = inv19_no_sap[:18] + [{"id": "s-1", "definitionId": "singing_sap", "quantity": 3, "equipped": False}]
            self.assertTrue(
                bot._maybe_cancel_overpriced_listing(self._char(inv=inv19_with_sap), "main-1", listings, proactive_stale_only=True)
            )
            self.assertEqual(canceled, ["L-sap-1"])


class TestV25DismantleRareAndQuestProtection(unittest.TestCase):
    """V2.5: Never auto-dismantle rarity >= rare or special quest-reward items (incl. rootglass_mask),
    and emit traceable item metadata on dismantle_batch_done / dismantle_batch_failed."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def _make_bot(self, tmp: Path) -> DawnGlassBot:
        cfg = BotConfig(
            session_path=tmp / "session.json",
            state_dir=tmp / "state",
            logs_dir=tmp / "logs",
            economy=EconomyPolicy(
                dismantle_batch_min_items=1,
                town_hub_min_interval_s=0,
                enable_market_selling=False,
            ),
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0  # type: ignore[assignment]
        return bot

    def _char(self, inv: list[dict], *, map_id: str = "LW-H0", level: int = 26) -> dict:
        return {
            "id": "char-v25",
            "name": "HeroMain",
            "level": level,
            "hp": 291,
            "maxHp": 291,
            "energy": 900,
            "maxEnergy": 1000,
            "gold": 100,
            "currentMapId": map_id,
            "position": {"x": 17, "y": 17},
            "inventory": inv,
        }

    def test_v25_rare_epic_legendary_mythic_never_dismantled_while_common_uncommon_dismantle(self) -> None:
        # 0-slot, no T3/T4 affixes, low off-element score vs equipped score=50 -> MUST NEVER dismantle for rare+
        for r in ("rare", "epic", "legendary", "mythic", "unique"):
            item = {
                "id": f"eq-{r}",
                "definitionId": "glasswing_charm",
                "slot": "amulet",
                "rarity": r,
                "level": 10,
                "cardSlots": 0,
                "insertedCards": [],
                "equipped": False,
                "bonuses": {"water": 1},
            }
            dec = self.engine.evaluate_equipment(
                item, primary_element="earth", current_equipped_score=50.0, current_dust=0, player_level=26
            )
            self.assertEqual(dec.action, "keep_protected", f"rarity={r} must be keep_protected, got {dec}")
            self.assertEqual(dec.expected_dust, 0)

        # Common & uncommon ordinary junk equipment STILL dismantles normally
        for r, expected_dust in (("common", 2), ("uncommon", 5)):
            junk = {
                "id": f"eq-{r}",
                "definitionId": "mossbound_ring",
                "slot": "ring",
                "rarity": r,
                "level": 5,
                "cardSlots": 0,
                "insertedCards": [],
                "equipped": False,
                "bonuses": {"water": 1},
            }
            dec = self.engine.evaluate_equipment(
                junk, primary_element="earth", current_equipped_score=50.0, current_dust=0, player_level=26
            )
            self.assertEqual(dec.action, "dismantle", f"rarity={r} junk should still dismantle")
            self.assertEqual(dec.expected_dust, expected_dust)

        # Rare stat upgrade is still equipped; Rare 2-slot still keep_sell_market
        rare_upgrade = {
            "id": "eq-rare-up",
            "definitionId": "glasswing_charm",
            "slot": "amulet",
            "rarity": "rare",
            "level": 10,
            "cardSlots": 0,
            "insertedCards": [],
            "equipped": False,
            "bonuses": {"earth": 20},
        }
        d_up = self.engine.evaluate_equipment(
            rare_upgrade, primary_element="earth", current_equipped_score=5.0, current_dust=0, player_level=26
        )
        self.assertEqual(d_up.action, "keep_equip")

        rare_2slot = {
            "id": "eq-rare-2s",
            "definitionId": "glasswing_charm",
            "slot": "amulet",
            "rarity": "rare",
            "level": 10,
            "cardSlots": 2,
            "insertedCards": [],
            "equipped": False,
            "bonuses": {"water": 1},
        }
        d_2s = self.engine.evaluate_equipment(
            rare_2slot, primary_element="earth", current_equipped_score=50.0, current_dust=0, player_level=26
        )
        self.assertEqual(d_2s.action, "keep_sell_market")

    def test_v25_rootglass_mask_and_quest_rewards_protected_on_real_game_data(self) -> None:
        # Real game_data.json quest reward sets contain rootglass_mask and expedition rewards
        self.assertIn("rootglass_mask", self.catalog.quest_reward_item_ids)
        self.assertIn("rootglass_mask", self.catalog.protected_quest_reward_ids)
        self.assertIn("amberheart_signet", self.catalog.protected_quest_reward_ids)
        self.assertIn("crownless_loop", self.catalog.protected_quest_reward_ids)
        self.assertIn("patient_lantern_charm", self.catalog.protected_quest_reward_ids)

        # Reproduce exact 01:18 VN incident: Earth build wearing mosswake_hood + rootglass_mask in bag
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            inv = [
                {
                    "id": "eq-hood",
                    "definitionId": "mosswake_hood",
                    "slot": "head",
                    "rarity": "uncommon",
                    "bonuses": {"vitality": 6, "earth": 1},
                    "equipped": True,
                },
                {
                    "id": "018185f5-mask",
                    "definitionId": "rootglass_mask",
                    "slot": "head",
                    "rarity": "rare",
                    "itemLevel": 10,
                    "bonuses": {"air": 4, "power": 2},
                    "cardSlots": 0,
                    "insertedCards": [],
                    "equipped": False,
                },
                # Even if an API payload omits or downgrades rarity to common/uncommon, quest-reward guard still protects it!
                {
                    "id": "mask-downgraded",
                    "definitionId": "rootglass_mask",
                    "slot": "head",
                    "rarity": "common",
                    "itemLevel": 10,
                    "bonuses": {"air": 1},
                    "cardSlots": 0,
                    "insertedCards": [],
                    "equipped": False,
                },
                {
                    "id": "signet-1",
                    "definitionId": "amberheart_signet",
                    "slot": "ring",
                    "rarity": "uncommon",
                    "bonuses": {"fire": 1},
                    "cardSlots": 0,
                    "insertedCards": [],
                    "equipped": False,
                },
                {
                    "id": "loop-1",
                    "definitionId": "crownless_loop",
                    "slot": "ring",
                    "rarity": "rare",
                    "bonuses": {"water": 1},
                    "cardSlots": 0,
                    "insertedCards": [],
                    "equipped": False,
                },
                {
                    "id": "charm-1",
                    "definitionId": "patient_lantern_charm",
                    "slot": "amulet",
                    "rarity": "uncommon",
                    "bonuses": {"water": 1},
                    "cardSlots": 0,
                    "insertedCards": [],
                    "equipped": False,
                },
                # Guardrails for keys, boss cards, and ordinary common junk
                {
                    "id": "key-1",
                    "definitionId": "amberheart_vault_key",
                    "quantity": 2,
                    "equipped": False,
                },
                {
                    "id": "boss-card-1",
                    "definitionId": "broodmother_vitralis_card",
                    "quantity": 1,
                    "equipped": False,
                },
                {
                    "id": "eq-ring",
                    "definitionId": "mossbound_ring",
                    "slot": "ring",
                    "rarity": "common",
                    "bonuses": {"earth": 30},
                    "equipped": True,
                },
                {
                    "id": "junk-common-1",
                    "definitionId": "mossbound_ring",
                    "slot": "ring",
                    "rarity": "common",
                    "bonuses": {"water": 1},
                    "cardSlots": 0,
                    "insertedCards": [],
                    "equipped": False,
                },
            ]
            char = self._char(inv)
            cands = bot._pending_dismantle(char, "earth")
            cand_ids = [d.item_id for d, _ in cands]
            self.assertEqual(cand_ids, ["junk-common-1"])

            # Verify throttled INFO log `dismantle_skipped_protected` emitted once (no WARN, no spam on repeat call)
            bot._pending_dismantle(char, "earth")
            recs = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines()]
            skip_recs = [r for r in recs if r.get("event") == "dismantle_skipped_protected"]
            self.assertEqual(len(skip_recs), 1)
            self.assertEqual(skip_recs[0]["level"], "INFO")
            logged_defs = {x["def_id"] for x in skip_recs[0]["items"]}
            self.assertIn("rootglass_mask", logged_defs)
            self.assertIn("amberheart_signet", logged_defs)
            self.assertIn("crownless_loop", logged_defs)

        # Dynamic discovery: custom unique uncommon quest-reward equipment in GameCatalog is also protected
        custom_data = {
            "fountain": {},
            "classes": {},
            "spells": {},
            "monsters": {},
            "challenges": {},
            "recipes": {},
            "maps": {},
            "items": {
                "unique_story_cloak": {
                    "id": "unique_story_cloak",
                    "name": "Unique Story Cloak",
                    "type": "equipment",
                    "slot": "cloak",
                    "rarity": "uncommon",
                    "itemLevel": 10,
                    "bonuses": {"water": 1},
                }
            },
            "quests": {
                "story_finale": {
                    "id": "story_finale",
                    "rewards": {"items": [{"itemId": "unique_story_cloak", "quantity": 1}]},
                }
            },
        }
        custom_cat = GameCatalog(custom_data)
        self.assertTrue(custom_cat.is_protected_quest_reward("unique_story_cloak"))
        custom_engine = StrategyEngine(custom_cat, CombatPolicy(), EconomyPolicy())
        d_custom = custom_engine.evaluate_equipment(
            {
                "id": "u-cloak-1",
                "definitionId": "unique_story_cloak",
                "slot": "cloak",
                "rarity": "uncommon",
                "bonuses": {"water": 1},
                "cardSlots": 0,
                "equipped": False,
            },
            primary_element="earth",
            current_equipped_score=50.0,
        )
        self.assertEqual(d_custom.action, "keep_protected")

    def test_v25_dismantle_batch_done_and_failed_log_item_metadata_and_hard_barrier(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            inv = [
                {
                    "id": "eq-ring",
                    "definitionId": "mossbound_ring",
                    "slot": "ring",
                    "rarity": "common",
                    "bonuses": {"earth": 50},
                    "equipped": True,
                },
                {
                    "id": "eq-boots",
                    "definitionId": "mosswake_boots",
                    "slot": "boots",
                    "rarity": "uncommon",
                    "bonuses": {"earth": 50},
                    "equipped": True,
                },
                {
                    "id": "j-common",
                    "definitionId": "mossbound_ring",
                    "slot": "ring",
                    "rarity": "common",
                    "bonuses": {"water": 1},
                    "cardSlots": 0,
                    "insertedCards": [],
                    "equipped": False,
                    "level": 1,
                },
                {
                    "id": "j-uncommon",
                    "definitionId": "mosswake_boots",
                    "slot": "boots",
                    "rarity": "uncommon",
                    "bonuses": {"water": 1},
                    "cardSlots": 0,
                    "insertedCards": [],
                    "equipped": False,
                    "level": 7,
                },
                {
                    "id": "rare-sneak",
                    "definitionId": "rootglass_mask",
                    "slot": "head",
                    "rarity": "rare",
                    "bonuses": {"air": 4, "power": 2},
                    "cardSlots": 0,
                    "insertedCards": [],
                    "equipped": False,
                    "level": 10,
                },
            ]
            char = self._char(inv)
            forge_sent: list[list[str]] = []
            bot.client.move_to_position = lambda *a, **k: {"position": {"x": 17, "y": 17}}  # type: ignore[method-assign]
            bot.client.forge_dismantle = lambda cid, ids: forge_sent.append(list(ids)) or {"dust": 7}  # type: ignore[method-assign]

            # Even if a caller injects a rare/rootglass_mask candidate directly into _dismantle_batch_at_smithy,
            # the final hard barrier strips it out before calling forge_dismantle!
            cands = bot._pending_dismantle(char, "earth")
            fake_rare_dec = type("D", (), {"item_id": "rare-sneak", "expected_dust": 10})()
            res = bot._dismantle_batch_at_smithy(char, cands + [(fake_rare_dec, inv[-1])])
            self.assertTrue(res["done"])
            self.assertEqual(forge_sent, [["j-common", "j-uncommon"]])

            recs = [json.loads(l) for l in (bot.config.logs_dir / "bot_events.jsonl").read_text().splitlines()]
            done_recs = [r for r in recs if r.get("event") == "dismantle_batch_done"]
            self.assertEqual(len(done_recs), 1)
            done = done_recs[0]
            # Legacy fields preserved
            self.assertEqual(done["item_ids"], ["j-common", "j-uncommon"])
            self.assertEqual(done["count"], 2)
            self.assertEqual(done["expected_dust"], 7)
            self.assertEqual(done["dust"], 7)
            # New V2.5 traceability field `items`
            self.assertEqual(
                done["items"],
                [
                    {"item_id": "j-common", "def_id": "mossbound_ring", "name": "Mossbound Ring", "rarity": "common"},
                    {"item_id": "j-uncommon", "def_id": "mosswake_boots", "name": "Mosswake Boots", "rarity": "uncommon"},
                ],
            )

            # Failure log also records item metadata
            bot2 = self._make_bot(Path(td) / "fail")
            bot2.client.move_to_position = lambda *a, **k: {"position": {"x": 17, "y": 17}}  # type: ignore[method-assign]
            bot2.client.forge_dismantle = lambda cid, ids: (_ for _ in ()).throw(  # type: ignore[method-assign]
                ApiHttpError(422, "POST", "/v1/characters/char-v25/forge", '{"error":{"code":"DUST_CAP"}}', code="DUST_CAP")
            )
            cands2 = bot2._pending_dismantle(char, "earth")
            res2 = bot2._dismantle_batch_at_smithy(char, cands2)
            self.assertFalse(res2["done"])
            recs2 = [json.loads(l) for l in (bot2.config.logs_dir / "bot_events.jsonl").read_text().splitlines()]
            fail_recs = [r for r in recs2 if r.get("event") == "dismantle_batch_failed"]
            self.assertEqual(len(fail_recs), 1)
            self.assertEqual(fail_recs[0]["item_ids"], ["j-common", "j-uncommon"])
            self.assertEqual(fail_recs[0]["count"], 2)
            self.assertEqual(len(fail_recs[0]["items"]), 2)
            self.assertEqual(fail_recs[0]["items"][0]["def_id"], "mossbound_ring")
            self.assertEqual(fail_recs[0]["items"][1]["rarity"], "uncommon")


class TestV26FallbackGatherBagCapacitySync(unittest.TestCase):
    """V2.6: Unified bag capacity helper (20 + 10*bagUpgrades, max 60) across strategy & bot."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def _make_bot(self, tmp: Path) -> DawnGlassBot:
        cfg = BotConfig(
            session_path=tmp / "session.json",
            state_dir=tmp / "state",
            logs_dir=tmp / "logs",
        )
        return DawnGlassBot(cfg)

    def _make_inv(self, count: int, *, include_def: Optional[str] = None, zero_qty_extra: int = 0) -> list[dict]:
        inv: list[dict] = [
            {"id": "eq-1", "definitionId": "mossbound_ring", "equipped": True, "quantity": 1},
        ]
        for idx in range(count):
            def_id = include_def if (include_def and idx == 0) else f"placeholder_item_{idx}"
            inv.append({
                "id": f"slot-{idx}",
                "definitionId": def_id,
                "quantity": 2 if (include_def and idx == 0) else 1,
                "equipped": False,
            })
        for z in range(zero_qty_extra):
            inv.append({
                "id": f"zero-{z}",
                "definitionId": "moss_fibre",
                "quantity": 0,
                "equipped": False,
            })
        return inv

    def test_shared_bag_used_and_cap_matches_bot_and_strategy(self) -> None:
        """bag_used_and_cap and bot._bag_used_and_cap return identical (used, cap) across all upgrade shapes."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            inv = self._make_inv(5, zero_qty_extra=2)
            cases = [
                (0, (5, 20)),
                (1, (5, 30)),
                (2, (5, 40)),
                (4, (5, 60)),
                (99, (5, 60)),
                (-3, (5, 20)),
                (None, (5, 20)),
                (True, (5, 20)),
                ("1", (5, 30)),
                ([1, 2, 3], (5, 50)),
            ]
            for bu, expected in cases:
                char = {"inventory": inv, "bagUpgrades": bu}
                self.assertEqual(bag_used_and_cap(char, base_capacity=20), expected, msg=f"bu={bu!r}")
                self.assertEqual(bot._bag_used_and_cap(char), expected, msg=f"bot bu={bu!r}")

    def test_fallback_gather_uses_30_slot_cap_for_bag_upgrades_1_and_20_for_0(self) -> None:
        """_plan_fallback_gather allows new resource at 25..29/30 (bagUpgrades=1), blocks at 30/30, and respects 20/20 (bagUpgrades=0)."""
        sf = next(r for r in self.catalog.maps["MW-04"]["resources"] if r["resourceId"] == "silverfin")
        world = {
            "adventureEntities": [
                {
                    "id": sf["id"],
                    "kind": "resource",
                    "name": "Silverfin",
                    "x": sf["position"]["x"],
                    "y": sf["position"]["y"],
                    "available": True,
                }
            ]
        }
        base_char = {
            "id": "main-lumen",
            "level": 27,
            "currentMapId": "MW-04",
            "position": {"x": sf["position"]["x"], "y": sf["position"]["y"] + 1},
            "professions": {"hunter_fisher": {"level": 10}, "woodworker": {"level": 9}, "miner": {"level": 5}},
        }

        # bagUpgrades=1 -> bag_cap=30: at 25..29 slots used (previously falsely blocked at 25 with *5!), new resource MUST be allowed
        for used_n in (25, 26, 28, 29):
            c_up1 = {**base_char, "bagUpgrades": 1, "inventory": self._make_inv(used_n, zero_qty_extra=2)}
            plan = self.engine._plan_fallback_gather(c_up1, world, "MW-04", now_ms=1000)
            self.assertIsNotNone(plan, msg=f"Expected fallback gather at {used_n}/30")
            self.assertEqual(plan.kind, "gather")
            self.assertEqual(plan.resource_id, "silverfin")

        # bagUpgrades=1 -> bag_cap=30: at 30/30 full without existing silverfin stack -> blocked
        c_full_30 = {**base_char, "bagUpgrades": 1, "inventory": self._make_inv(30)}
        self.assertIsNone(self.engine._plan_fallback_gather(c_full_30, world, "MW-04", now_ms=1000))

        # bagUpgrades=1 -> bag_cap=30: at 30/30 full WITH existing silverfin stack (<990) -> still allowed (0 new slots)
        c_full_30_merge = {**base_char, "bagUpgrades": 1, "inventory": self._make_inv(30, include_def="silverfin")}
        plan_merge = self.engine._plan_fallback_gather(c_full_30_merge, world, "MW-04", now_ms=1000)
        self.assertIsNotNone(plan_merge)
        self.assertEqual(plan_merge.resource_id, "silverfin")

        # bagUpgrades=0 -> bag_cap=20: 19/20 allowed, 20/20 blocked for new resource, 20/20 allowed for existing stack
        c_19_20 = {**base_char, "bagUpgrades": 0, "inventory": self._make_inv(19)}
        self.assertIsNotNone(self.engine._plan_fallback_gather(c_19_20, world, "MW-04", now_ms=1000))
        c_20_20 = {**base_char, "bagUpgrades": 0, "inventory": self._make_inv(20)}
        self.assertIsNone(self.engine._plan_fallback_gather(c_20_20, world, "MW-04", now_ms=1000))
        c_20_20_merge = {**base_char, "bagUpgrades": 0, "inventory": self._make_inv(20, include_def="silverfin")}
        self.assertIsNotNone(self.engine._plan_fallback_gather(c_20_20_merge, world, "MW-04", now_ms=1000))

    def test_bank_consolidation_cache_respects_expanded_30_slot_bank(self) -> None:
        """_consolidate_bank_slots_if_tight uses cached bank capacity (30) instead of hardcoded 20."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = {
                "id": "main-lumen",
                "currentMapId": "LW-H0",
                "position": {"x": 12, "y": 12},
                "bagUpgrades": 1,
                "inventory": self._make_inv(20),
            }
            bank_items_20 = [{"id": f"b-{i}", "definitionId": f"res_{i}", "quantity": 5} for i in range(20)]
            bot._update_bank_snapshot({"capacity": 30, "items": bank_items_20})
            self.assertEqual(bot._bank_capacity_cache, 30)

            move_calls = []
            bot.client.move_to_position = lambda *a, **k: move_calls.append(a)  # type: ignore[method-assign]
            bot.client.get_bank = lambda cid: (_ for _ in ()).throw(AssertionError("should not fetch bank when 20/30"))  # type: ignore[method-assign]

            _c, withdrawn, moved = bot._consolidate_bank_slots_if_tight(char, "main-lumen", already_at_bank=False)
            self.assertEqual(withdrawn, 0)
            self.assertFalse(moved)
            self.assertEqual(move_calls, [])


class TestV27BossAIAndSurrenderReconcile(unittest.TestCase):
    """V2.7: RB-05 boss AI (`versatile`/telegraph/Moving Sight) + NOT_YOUR_TURN surrender & active-battle reconciliation."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.game_data_path = BotConfig().game_data_path
        cls.catalog = GameCatalog.load(cls.game_data_path)

    def _make_bot(self, td_path: Path) -> DawnGlassBot:
        td_path.mkdir(parents=True, exist_ok=True)
        sec = td_path / "account.json"
        sec.write_text(json.dumps({"email": "test@example.com", "password": "dummy"}), encoding="utf-8")
        os.chmod(sec, 0o600)
        cfg = BotConfig(
            game_data_path=self.game_data_path,
            state_dir=td_path / "state",
            logs_dir=td_path / "logs",
            secrets_path=sec,
            session_path=td_path / "session.json",
            schedule=ScheduleConfig(
                active_start_hour=0,
                active_end_hour=24,
                min_session_minutes=20,
                max_session_minutes=40,
                min_break_minutes=5,
                max_break_minutes=10,
                action_delay_min_s=0.0,
                action_delay_max_s=0.0,
                micro_pause_prob=0.0,
                random_side_action_prob=0.0,
                skip_tick_prob=0.0,
            ),
        )
        cfg.combat.battle_surrender_max_retries = 3
        cfg.combat.battle_surrender_wait_polls = 5
        cfg.combat.battle_reconcile_max_attempts = 2
        cfg.combat.battle_reconcile_backoff_s = 1.0
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda *a, **kw: None  # type: ignore[method-assign]
        return bot

    @staticmethod
    def _read_events(bot: DawnGlassBot) -> list[dict[str, Any]]:
        p = bot.config.logs_dir / "bot_events.jsonl"
        if not p.exists():
            return []
        return [json.loads(line) for line in p.read_text(encoding="utf-8").splitlines() if line.strip()]

    @staticmethod
    def _rb05_char(cid: str = "main-lumen", map_id: str = "RB-05", hp: int = 291, max_hp: int = 291) -> dict[str, Any]:
        return {
            "id": cid,
            "name": "HeroMain",
            "classId": "farstrider",
            "level": 28,
            "hp": hp,
            "maxHp": max_hp,
            "energy": 850,
            "gold": 120,
            "currentMapId": map_id,
            "position": {"x": 12, "y": 9},
            "attributes": {"earth": 0, "fire": 0, "air": 94, "water": 0, "vitality": 36},
            "derivedStats": {"air": 100, "earth": 0, "power": 10, "maxHp": max_hp},
            "knownSpellIds": ["farstrider_fleet_arrow", "farstrider_briar_pin", "farstrider_thorn_volley"],
            "spellRanks": {"farstrider_fleet_arrow": 5, "farstrider_briar_pin": 3, "farstrider_thorn_volley": 4},
            "inventory": [
                {"id": "meal-1", "definitionId": "silverfin_chowder", "quantity": 10, "equipped": False},
                {"id": "eq-1", "definitionId": "mossbound_ring", "slot": "ring", "equipped": True},
                {"id": "eq-2", "definitionId": "moss_cap", "slot": "head", "equipped": True},
                {"id": "eq-3", "definitionId": "rough_iron_sword", "slot": "weapon", "equipped": True},
                {"id": "eq-4", "definitionId": "rootglass_mask", "slot": "amulet", "equipped": True},
            ],
            "questProgress": [],
            "adventureQuest": {"encounterGroups": []},
        }

    def test_v27_rb05_versatile_challenge_does_not_cripple_air_boss_dps_and_measured_steps_telegraph_dodge(self) -> None:
        engine = StrategyEngine(self.catalog, CombatPolicy(), EconomyPolicy())
        prio = dungeon_rules.target_priority_order(["broodmother_vitralis", "glasswing_nibbler", "dewcap"])

        # 1) Exact RB-05 regression: Air build with `versatile` challenge AFTER popping Glass Egg with Fleet Arrow (1 cast).
        #    Must NOT lock out Fleet Arrow into 0-Earth Thorn Volley; must cast Fleet Arrow again on cracked Vitralis!
        battle_versatile_boss = {
            "phase": "ACTIVE",
            "arenaId": "dungeon-rb-05-v1",
            "activeUnitId": "player",
            "challenge": {"id": "versatile", "status": "active"},
            "barriers": [],
            "units": {
                "player": {
                    "id": "player",
                    "team": "player",
                    "alive": True,
                    "position": {"x": 5, "y": 3},
                    "ap": 4,
                    "mp": 0,
                    "walkedThisTurn": 2,
                    "castsThisTurn": {"farstrider_fleet_arrow": 1},
                    "castsOnTarget": {"farstrider_fleet_arrow:boss:egg:1": 1},
                    "knownSpellIds": ["farstrider_fleet_arrow", "farstrider_briar_pin", "farstrider_thorn_volley"],
                    "spellRanks": {"farstrider_fleet_arrow": 5, "farstrider_thorn_volley": 4, "farstrider_briar_pin": 3},
                },
                "boss": {
                    "id": "boss",
                    "team": "enemy",
                    "alive": True,
                    "encounterType": "broodmother_vitralis",
                    "position": {"x": 5, "y": 7},
                    "hp": 460,
                    "maxHp": 520,
                    "turnsStarted": 2,
                    "vitralis": {"fissuredUntil": 3},
                },
            },
        }
        cmd_boss = engine.choose_battle_action(
            battle_versatile_boss, "air", {"air": 94, "earth": 0, "power": 10}, priority_monster_ids=prio
        )
        self.assertEqual(cmd_boss["type"], "battle.cast")
        self.assertEqual(cmd_boss["spellId"], "farstrider_fleet_arrow")
        self.assertEqual(cmd_boss["targetUnitId"], "boss")

        # 2) Non-boss Earth build (has >=2 Earth spells: Thorn Volley + Briar Pin) STILL respects `versatile` for +35% bonus!
        battle_versatile_overland = {
            "phase": "ACTIVE",
            "activeUnitId": "player",
            "challenge": {"id": "versatile", "status": "active"},
            "barriers": [],
            "units": {
                "player": {
                    "id": "player",
                    "team": "player",
                    "alive": True,
                    "position": {"x": 5, "y": 3},
                    "ap": 3,
                    "mp": 0,
                    "walkedThisTurn": 0,
                    "castsThisTurn": {"farstrider_thorn_volley": 1},
                    "castsOnTarget": {},
                    "knownSpellIds": ["farstrider_thorn_volley", "farstrider_briar_pin", "farstrider_fleet_arrow"],
                    "spellRanks": {"farstrider_thorn_volley": 5, "farstrider_briar_pin": 4},
                },
                "mob1": {
                    "id": "mob1",
                    "team": "enemy",
                    "alive": True,
                    "encounterType": "pale_witness",
                    "position": {"x": 5, "y": 6},
                    "hp": 110,
                    "maxHp": 130,
                },
            },
        }
        cmd_ov = engine.choose_battle_action(
            battle_versatile_overland, "earth", {"earth": 90, "air": 0, "power": 10}
        )
        self.assertEqual(cmd_ov["type"], "battle.cast")
        self.assertEqual(cmd_ov["spellId"], "farstrider_briar_pin")

        # 3) Boss Shattering Brood 5-cell cross under `measured_steps` (1 MP cannot escape cross) -> uses full MP to dodge!
        danger = [
            {"x": 5, "y": 5}, {"x": 6, "y": 5}, {"x": 4, "y": 5}, {"x": 5, "y": 6}, {"x": 5, "y": 4}
        ]
        danger_set = {(c["x"], c["y"]) for c in danger}
        battle_ms_brood = {
            "phase": "ACTIVE",
            "arenaId": "dungeon-rb-05-v1",
            "activeUnitId": "player",
            "challenge": {"id": "measured_steps", "status": "active"},
            "barriers": [],
            "units": {
                "player": {
                    "id": "player",
                    "team": "player",
                    "alive": True,
                    "position": {"x": 5, "y": 5},
                    "ap": 6,
                    "mp": 3,
                    "walkedThisTurn": 0,
                    "knownSpellIds": ["farstrider_fleet_arrow"],
                    "spellRanks": {"farstrider_fleet_arrow": 5},
                },
                "boss": {
                    "id": "boss",
                    "team": "enemy",
                    "alive": True,
                    "encounterType": "broodmother_vitralis",
                    "position": {"x": 5, "y": 8},
                    "hp": 450,
                    "maxHp": 520,
                    "turnsStarted": 1,
                    "vitralis": {"fissuredUntil": 0, "warning": {"cells": danger, "resolvesOnTurn": 2}},
                },
            },
        }
        cmd_dodge = engine.choose_battle_action(
            battle_ms_brood, "air", {"air": 94, "power": 10}, priority_monster_ids=prio
        )
        self.assertEqual(cmd_dodge["type"], "battle.move")
        dest = (cmd_dodge["destination"]["x"], cmd_dodge["destination"]["y"])
        self.assertNotIn(dest, danger_set)
        self.assertGreaterEqual(abs(dest[0] - 5) + abs(dest[1] - 5), 2)

    def test_v27_stall_guard_surrender_not_your_turn_waits_and_retries_before_abort(self) -> None:
        """Stall guard triggers right after end_turn (enemy turn) + 422 NOT_YOUR_TURN -> waits for own turn, retries, then aborts/fails cleanly."""
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.combat.battle_turn_limit = 2
            bot.config.combat.battle_stall_rounds = 50
            cid = "main-lumen"
            puid = f"player:{cid}"
            bot._activate_character(cid, {"id": cid, "name": "HeroMain"})

            b_state = {
                "battleId": "b-rb05-nyt-1",
                "originMapId": "RB-05",
                "arenaId": "dungeon-rb-05-v1",
                "encounterType": "broodmother_vitralis",
                "phase": "ACTIVE",
                "round": 30,
                "activeUnitId": puid,
                "barriers": [],
                "units": {
                    puid: {
                        "id": puid,
                        "ownerCharacterId": cid,
                        "team": "player",
                        "alive": True,
                        "hp": 200,
                        "ap": 0,
                        "mp": 0,
                        "position": {"x": 2, "y": 5},
                        "walkedThisTurn": 0,
                        "knownSpellIds": ["farstrider_fleet_arrow"],
                    },
                    "mossmite": {
                        "id": "mossmite",
                        "team": "enemy",
                        "alive": True,
                        "hp": 300,
                        "maxHp": 520,
                        "encounterType": "broodmother_vitralis",
                        "position": {"x": 10, "y": 5},
                        "vitralis": {"fissuredUntil": 0},
                    },
                },
            }
            polls = {"n": 0}
            surrender_calls = {"n": 0}

            def fake_get_battle(_cid: str) -> dict[str, Any]:
                polls["n"] += 1
                # Wait 2 polls on enemy turn, then hand turn back to player!
                if polls["n"] >= 2 and b_state["phase"] != "COMPLETED":
                    b_state["activeUnitId"] = puid
                    b_state["round"] += 1
                return json.loads(json.dumps(b_state))

            def fake_cmd(_cid: str, cmd: dict[str, Any]) -> dict[str, Any]:
                if cmd.get("type") == "battle.end_turn":
                    # Immediately switches activeUnitId to boss (exact 01:01:11Z scenario!)
                    b_state["activeUnitId"] = "mossmite"
                    return json.loads(json.dumps(b_state))
                if cmd.get("type") == "battle.surrender":
                    surrender_calls["n"] += 1
                    if surrender_calls["n"] == 1:
                        # First surrender races with server turn -> 422 NOT_YOUR_TURN!
                        b_state["activeUnitId"] = "mossmite"
                        raise ApiHttpError(
                            422,
                            "POST",
                            f"/v1/battles/{cid}/commands",
                            '{"error":{"code":"NOT_YOUR_TURN","message":"The battle command is not allowed.","retryable":false}}',
                        )
                    b_state["phase"] = "COMPLETED"
                    b_state["winner"] = "enemy"
                    return json.loads(json.dumps(b_state))
                return json.loads(json.dumps(b_state))

            bot.client.get_battle = fake_get_battle  # type: ignore[method-assign]
            bot.client.battle_command = fake_cmd  # type: ignore[method-assign]

            with mock.patch("bot.bot.time.sleep", return_value=None):
                res = bot._run_battle_to_completion(cid, "air", {"air": 94}, initial_battle=json.loads(json.dumps(b_state)))

            self.assertTrue(res.get("aborted"))
            self.assertTrue(res.get("surrendered"))
            self.assertTrue(res.get("server_completed"))
            self.assertEqual(res.get("phase"), "COMPLETED")
            self.assertEqual(res.get("winner"), "enemy")
            self.assertEqual(surrender_calls["n"], 2)
            self.assertGreaterEqual(polls["n"], 2)

            events = self._read_events(bot)
            retries = [e for e in events if e.get("event") == "battle_surrender_retry"]
            self.assertEqual(len(retries), 1)
            self.assertEqual(retries[0]["level"], "INFO")
            self.assertEqual(sum(1 for e in events if e.get("event") == "battle_surrendered"), 1)
            self.assertEqual(sum(1 for e in events if e.get("event") == "battle_aborted"), 1)

    def test_v27_surrender_422_still_active_no_false_abort_no_cooldown_no_leave_and_reconciles_to_win(self) -> None:
        """When NOT_YOUR_TURN persists and server stays ACTIVE: no battle_aborted, no dungeon fail/cooldown, no leave_dungeon, reconciles cleanly."""
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.combat.battle_turn_limit = 2
            bot.config.combat.battle_stall_rounds = 50
            cid = "main-lumen"
            puid = f"player:{cid}"
            bot._activate_character(cid, {"id": cid, "name": "HeroMain"})

            char_state = {"char": self._rb05_char(cid=cid, map_id="RB-05")}
            b_state = {
                "battleId": "b-rb05-active-1",
                "originMapId": "RB-05",
                "arenaId": "dungeon-rb-05-v1",
                "encounterType": "broodmother_vitralis",
                "phase": "ACTIVE",
                "round": 30,
                "activeUnitId": puid,
                "barriers": [],
                "units": {
                    puid: {
                        "id": puid,
                        "ownerCharacterId": cid,
                        "team": "player",
                        "alive": True,
                        "hp": 250,
                        "ap": 0,
                        "mp": 0,
                        "position": {"x": 2, "y": 5},
                        "walkedThisTurn": 0,
                        "knownSpellIds": ["farstrider_fleet_arrow"],
                    },
                    "mossmite": {
                        "id": "mossmite",
                        "team": "enemy",
                        "alive": True,
                        "hp": 20,
                        "maxHp": 520,
                        "encounterType": "broodmother_vitralis",
                        "position": {"x": 5, "y": 5},
                        "vitralis": {"fissuredUntil": 99},
                    },
                },
            }
            calls = {"leave": 0, "start": 0, "reconcile_round": 0}

            def fake_get_battle(_cid: str) -> dict[str, Any]:
                return json.loads(json.dumps(b_state))

            def fake_cmd(_cid: str, cmd: dict[str, Any]) -> dict[str, Any]:
                if cmd.get("type") == "battle.surrender":
                    raise ApiHttpError(
                        422,
                        "POST",
                        f"/v1/battles/{cid}/commands",
                        '{"error":{"code":"NOT_YOUR_TURN","message":"The battle command is not allowed.","retryable":false}}',
                    )
                if calls["reconcile_round"] == 0:
                    # Cycle 1: hits turn_limit while still active
                    b_state["round"] += 1
                    return json.loads(json.dumps(b_state))
                # Cycle 2 (reconcile): battle finishes with player victory!
                b_state["phase"] = "COMPLETED"
                b_state["winner"] = "player"
                char_state["char"] = dict(char_state["char"], currentMapId="MW-06")
                return json.loads(json.dumps(b_state))

            bot.client.get_character = lambda _cid: dict(char_state["char"])  # type: ignore[method-assign]
            bot.client.get_battle = fake_get_battle  # type: ignore[method-assign]
            bot.client.battle_command = fake_cmd  # type: ignore[method-assign]
            bot.client.leave_dungeon = lambda _cid: calls.__setitem__("leave", calls["leave"] + 1) or {}  # type: ignore[method-assign]
            bot.client.start_battle = lambda *a, **kw: calls.__setitem__("start", calls["start"] + 1) or json.loads(json.dumps(b_state))  # type: ignore[method-assign]
            bot.client.approach_and_interact = lambda *a, **kw: {"character": dict(char_state["char"])}  # type: ignore[method-assign]
            bot.client.wait_movement_ready = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.client.get_latest_encounter_group = lambda *a, **kw: None  # type: ignore[method-assign]

            plan = ActionPlan(kind="dungeon_room", target_map_id="RB-05", reason="Clear RB-05")
            with mock.patch("bot.bot.time.sleep", return_value=None):
                # Phase 1: _execute_dungeon_room sees active battle -> tries to finish -> surrender 422 -> stays active!
                out1 = bot._execute_dungeon_room(dict(char_state["char"]), plan, "air", char_state["char"]["attributes"])

            self.assertEqual(out1["status"], "active_battle_pending")
            self.assertTrue(out1.get("server_active"))
            self.assertEqual(calls["leave"], 0, "Must NEVER call leave_dungeon while server battle is active")
            self.assertEqual(calls["start"], 0, "Must NEVER call start_battle while server battle is active")
            self.assertEqual(bot.state.data.get("dungeon_runs_failed", 0), 0)
            self.assertEqual(bot.state.data.get("dungeon_cooldown_until", {}), {})
            self.assertEqual(bot.state.data.get("aborted_battles_until", {}), {})
            self.assertEqual(bot.state.data.get("consecutive_errors", 0), 0)

            events1 = self._read_events(bot)
            self.assertEqual(sum(1 for e in events1 if e.get("event") == "battle_aborted"), 0)
            self.assertEqual(sum(1 for e in events1 if e.get("event") == "dungeon_room_failed"), 0)
            self.assertEqual(sum(1 for e in events1 if e.get("event") == "dungeon_leave_failed"), 0)

            # Phase 2: Reconcile on next cycle finishes battle with player victory -> RB-05 cleared!
            calls["reconcile_round"] = 1
            b_state["units"][puid]["ap"] = 6
            with mock.patch("bot.bot.time.sleep", return_value=None):
                out2 = bot._execute_dungeon_room(dict(char_state["char"]), plan, "air", char_state["char"]["attributes"])

            self.assertEqual(out2["status"], "cleared")
            self.assertEqual(bot.state.data.get("dungeon_rooms_cleared"), 1)
            self.assertEqual(bot.state.data.get("dungeon_runs_completed"), 1)
            self.assertEqual(bot.state.data.get("dungeon_runs_failed", 0), 0)
            self.assertEqual(bot.state.data.get("dungeon_cooldown_until", {}), {})
            self.assertEqual(calls["leave"], 0)
            self.assertEqual(calls["start"], 0)

    def test_v27_unreconcilable_active_battle_bounded_backoff_no_consecutive_errors_no_transient_crash(self) -> None:
        """If active server battle cannot reconcile after N attempts -> bounded backoff, consecutive_errors==0, no transient_error_threshold."""
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            bot.config.combat.battle_turn_limit = 2
            bot.config.combat.battle_stall_rounds = 50
            bot.config.combat.battle_reconcile_max_attempts = 2
            bot.config.combat.battle_reconcile_backoff_s = 5.0
            cid = "main-lumen"
            puid = f"player:{cid}"
            char = self._rb05_char(cid=cid, map_id="RB-05")
            bot._activate_character(cid, {"id": cid, "name": "HeroMain"})

            stuck_battle = {
                "battleId": "b-rb05-stuck-1",
                "originMapId": "RB-05",
                "arenaId": "dungeon-rb-05-v1",
                "encounterType": "broodmother_vitralis",
                "phase": "ACTIVE",
                "round": 31,
                "activeUnitId": puid,
                "barriers": [],
                "units": {
                    puid: {
                        "id": puid,
                        "ownerCharacterId": cid,
                        "team": "player",
                        "alive": True,
                        "hp": 250,
                        "ap": 0,
                        "mp": 0,
                        "position": {"x": 2, "y": 5},
                        "walkedThisTurn": 0,
                        "knownSpellIds": ["farstrider_fleet_arrow"],
                    },
                    "mossmite": {
                        "id": "mossmite",
                        "team": "enemy",
                        "alive": True,
                        "hp": 200,
                        "maxHp": 520,
                        "encounterType": "broodmother_vitralis",
                        "position": {"x": 10, "y": 5},
                        "vitralis": {"fissuredUntil": 0},
                    },
                },
            }
            # Even if a stale pre-V2.7 aborted_battles_until entry exists for this dungeon battle,
            # V2.7 must reconcile it instead of skipping into "Finish your current battle..."!
            bot._record_aborted_battle(cid, stuck_battle, reason="turn_limit")

            forbidden_calls = {"leave": 0, "start": 0}
            bot.client.login = lambda prefer_browser=True: None  # type: ignore[method-assign]
            bot.client.list_characters = lambda: [dict(char)]  # type: ignore[method-assign]
            bot.client.get_character = lambda _cid: dict(char)  # type: ignore[method-assign]
            bot.client.get_battle = lambda _cid: json.loads(json.dumps(stuck_battle))  # type: ignore[method-assign]
            bot.client.leave_dungeon = lambda _cid: forbidden_calls.__setitem__("leave", forbidden_calls["leave"] + 1) or {}  # type: ignore[method-assign]
            bot.client.start_battle = lambda *a, **kw: forbidden_calls.__setitem__("start", forbidden_calls["start"] + 1) or {}  # type: ignore[method-assign]

            def always_422_surrender(_cid: str, cmd: dict[str, Any]) -> dict[str, Any]:
                if cmd.get("type") == "battle.surrender":
                    raise ApiHttpError(
                        422,
                        "POST",
                        f"/v1/battles/{cid}/commands",
                        '{"error":{"code":"NOT_YOUR_TURN","message":"The battle command is not allowed.","retryable":false}}',
                    )
                stuck_battle["round"] += 1
                return json.loads(json.dumps(stuck_battle))

            bot.client.battle_command = always_422_surrender  # type: ignore[method-assign]
            sleeps: list[float] = []

            with mock.patch("bot.bot.time.sleep", return_value=None):
                rc, payload = bot.run_session_loop(
                    allow_idle_skip=False,
                    max_transient_errors=3,
                    sleeper=lambda s: sleeps.append(float(s)),
                )

            self.assertEqual(rc, 0)
            self.assertEqual(payload.get("reason"), "active_battle_backoff")
            self.assertEqual(forbidden_calls["leave"], 0)
            self.assertEqual(forbidden_calls["start"], 0)
            self.assertEqual(bot.state.data.get("consecutive_errors", 0), 0)
            self.assertEqual(bot.state.data.get("dungeon_runs_failed", 0), 0)
            self.assertEqual(bot.state.data.get("dungeon_cooldown_until", {}), {})
            self.assertGreaterEqual(len(sleeps), 2)

            events = self._read_events(bot)
            self.assertEqual(sum(1 for e in events if e.get("event") == "session_transient_error"), 0)
            self.assertEqual(sum(1 for e in events if e.get("event") == "aborted_battle_skipped"), 0)
            self.assertEqual(sum(1 for e in events if e.get("event") == "dungeon_room_failed"), 0)
            self.assertGreaterEqual(sum(1 for e in events if e.get("event") == "dungeon_aborted_battle_reconciling"), 1)
            # Exhausted WARN emitted at most once (subsequent backoff is INFO) -> no WARN spam!
            exhausted_warns = [
                e for e in events
                if e.get("event") in ("active_battle_reconcile_exhausted", "active_battle_reconcile_backoff")
                and e.get("level") == "WARN"
            ]
            self.assertEqual(len(exhausted_warns), 1)

    def test_v27_dungeon_enter_and_leave_guards_block_when_server_battle_active_and_cooldown_on_real_defeat(self) -> None:
        """_execute_dungeon_enter & _safe_leave_dungeon block while server battle active; real confirmed defeat sets cooldown."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "main-lumen"
            bot._activate_character(cid, {"id": cid, "name": "HeroMain"})
            active_b = {"battleId": "b-active-guard", "phase": "ACTIVE", "units": {}}

            calls = {"enter": 0, "leave": 0}
            bot.client.get_battle = lambda _cid: dict(active_b)  # type: ignore[method-assign]
            bot.client.enter_dungeon = lambda *a, **kw: calls.__setitem__("enter", calls["enter"] + 1) or {}  # type: ignore[method-assign]
            bot.client.leave_dungeon = lambda *a, **kw: calls.__setitem__("leave", calls["leave"] + 1) or {}  # type: ignore[method-assign]

            # 1) _execute_dungeon_enter must NOT call enter_dungeon or set cooldown when active battle exists
            char_mw06 = self._rb05_char(cid=cid, map_id="MW-06")
            char_mw06["inventory"].append(
                {"id": "k1", "definitionId": "rootglass_burrow_key", "quantity": 1, "equipped": False}
            )
            out_enter = bot._execute_dungeon_enter(
                char_mw06,
                ActionPlan(kind="dungeon_enter", target_map_id="MW-06", dungeon_id="rootglass", reason="enter"),
                "air",
                char_mw06["attributes"],
            )
            self.assertEqual(out_enter["status"], "active_battle_pending")
            self.assertEqual(calls["enter"], 0)
            self.assertEqual(bot.state.data.get("dungeon_cooldown_until", {}), {})

            # 2) _safe_leave_dungeon must NOT call leave_dungeon when active battle exists
            left_ok, reason = bot._safe_leave_dungeon(cid, "rootglass", map_id="RB-05")
            self.assertFalse(left_ok)
            self.assertEqual(reason, "active_battle")
            self.assertEqual(calls["leave"], 0)

            # 3) Once server confirms battle is COMPLETED (defeat) -> _finalize_dungeon_battle_outcome sets 24h cooldown & leaves!
            bot.client.get_battle = lambda _cid: {"battleId": "b-active-guard", "phase": "COMPLETED", "winner": "enemy"}  # type: ignore[method-assign]
            char_rb05 = self._rb05_char(cid=cid, map_id="RB-05")
            bot.client.get_character = lambda _cid: dict(char_rb05, currentMapId="RB-05" if calls["leave"] == 0 else "MW-06")  # type: ignore[method-assign]
            did, cfg = bot._find_dungeon_by_map("RB-05")
            assert did and cfg
            out_defeat = bot._finalize_dungeon_battle_outcome(
                cid, did, cfg, "RB-05", "rootglass-rb-05", {"phase": "COMPLETED", "winner": "enemy"}
            )
            self.assertEqual(out_defeat["status"], "failed")
            self.assertEqual(bot.state.data.get("dungeon_runs_failed"), 1)
            self.assertGreater(int((bot.state.data.get("dungeon_cooldown_until") or {}).get("rootglass") or 0), int(time.time()))
            self.assertEqual(calls["leave"], 1)


class TestV30MarketSalesHistory(unittest.TestCase):
    """V3.0: Persistent market sales_history tracking, dedupe, fallback mapping, limits, and legacy state migration."""

    def _make_bot(self, tmp: Path) -> DawnGlassBot:
        cfg = BotConfig(state_dir=tmp / "state", logs_dir=tmp / "logs", session_path=tmp / "session.json")
        cfg.schedule.jitter_min_s = 0.0
        cfg.schedule.jitter_max_s = 0.0
        return DawnGlassBot(cfg)

    def _char(self, cid: str = "char-v30", name: str = "HeroMain") -> dict[str, Any]:
        return {
            "id": cid,
            "name": name,
            "level": 28,
            "gold": 200,
            "energy": 900,
            "currentMapId": "LW-H0",
            "position": {"x": 10, "y": 10},
            "inventory": [],
            "quests": [],
            "stats": {"hp": 291, "maxHp": 291},
            "attributes": {"air": 90, "vitality": 36},
        }

    def _stub_market_io(self, bot: DawnGlassBot, char: dict[str, Any], events_fn) -> dict[str, Any]:
        calls: dict[str, Any] = {"ack": []}
        bot.client.get_character = lambda cid: dict(char)  # type: ignore[method-assign]
        bot.client.move_to_position = lambda cid, pos, **kw: {"character": {"position": pos}}  # type: ignore[method-assign]
        bot.client.market_events = events_fn  # type: ignore[method-assign]

        def ack(cid, ids):
            calls["ack"].append(list(ids))
            return {}

        bot.client.market_ack_events = ack  # type: ignore[method-assign]
        bot.client.market_recoveries = lambda cid: []  # type: ignore[method-assign]
        bot.client.market_listings = lambda cid: []  # type: ignore[method-assign]
        bot.client.market_report = lambda cid, page=0: {"today": 0, "week": 0, "month": 0, "count": 0}  # type: ignore[method-assign]
        return calls

    def _read_events(self, bot: DawnGlassBot) -> list[dict[str, Any]]:
        if not bot.logger.log_path.exists():
            return []
        return [
            json.loads(line)
            for line in bot.logger.log_path.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]

    def test_v30_sold_event_full_fields_records_history_and_logs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._char()
            calls = self._stub_market_io(
                bot,
                char,
                lambda cid: [
                    {
                        "id": "ev-full-1",
                        "status": "SOLD",
                        "listingId": "lst-full-1",
                        "itemId": "itm-full-1",
                        "definitionId": "singing_sap",
                        "quantity": 10,
                        "gold": 849,
                        "buyerName": "MarketBuyer",
                        "soldAt": "2026-12-31T03:00:00Z",
                    }
                ],
            )
            res = bot._market_sync_and_sell(char, "air")
            self.assertTrue(res["ok"])
            self.assertEqual(res["events_acked"], 1)
            self.assertEqual(res["sales_gold"], 849)
            self.assertEqual(res["sales_recorded"], 1)
            self.assertEqual(calls["ack"], [["ev-full-1"]])

            ms = bot.market_state.data
            self.assertEqual(ms["sales_total_gold"], 849)
            self.assertEqual(ms["sales_history_total"], 1)
            self.assertEqual(ms["acked_market_event_ids"], ["ev-full-1"])
            self.assertEqual(len(ms["sales_history"]), 1)
            entry = ms["sales_history"][0]
            self.assertEqual(entry["event_id"], "ev-full-1")
            self.assertEqual(entry["listing_id"], "lst-full-1")
            self.assertEqual(entry["item_id"], "itm-full-1")
            self.assertEqual(entry["def_id"], "singing_sap")
            self.assertEqual(entry["name"], "Singing Sap")
            self.assertEqual(entry["qty"], 10)
            self.assertEqual(entry["total_gold"], 849)
            self.assertAlmostEqual(entry["unit_price"], 84.9)
            self.assertEqual(entry["buyer"], "MarketBuyer")
            self.assertEqual(entry["char_id"], "char-v30")
            self.assertEqual(entry["char_name"], "HeroMain")
            self.assertEqual(entry["time"], "2026-12-31T03:00:00+00:00")
            self.assertGreater(entry["ts"], 0)

            logs = self._read_events(bot)
            sold_logs = [e for e in logs if e.get("event") == "market_listing_sold"]
            acked_logs = [e for e in logs if e.get("event") == "market_events_acked"]
            self.assertEqual(len(sold_logs), 1)
            self.assertEqual(sold_logs[0]["level"], "INFO")
            self.assertEqual(sold_logs[0]["def_id"], "singing_sap")
            self.assertEqual(sold_logs[0]["name"], "Singing Sap")
            self.assertEqual(sold_logs[0]["qty"], 10)
            self.assertEqual(sold_logs[0]["gold"], 849)
            self.assertEqual(sold_logs[0]["buyer"], "MarketBuyer")
            self.assertEqual(len(acked_logs), 1)
            self.assertEqual(acked_logs[0]["sold_gold"], 849)
            self.assertEqual(acked_logs[0]["event_ids"], 1)

    def test_v30_sold_event_dedupe_on_redelivery_and_ack_failure_recovery(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._char()
            ev1 = {"id": "ev-dup-1", "status": "SOLD", "quantity": 10, "name": "Iron Ore", "gold": 25}
            ev2 = {"id": "ev-dup-2", "status": "SOLD", "quantity": 1, "name": "Glasswing Charm", "gold": 270}
            current_evs = [ev1]
            ack_calls: list[list[str]] = []
            fail_first_ack = {"flag": True}

            self._stub_market_io(bot, char, lambda cid: list(current_evs))

            def flaky_ack(cid, ids):
                ack_calls.append(list(ids))
                if fail_first_ack["flag"]:
                    fail_first_ack["flag"] = False
                    raise RuntimeError("transient ack timeout")
                return {}

            bot.client.market_ack_events = flaky_ack  # type: ignore[method-assign]

            # 1) Ack fails -> sale is already safely recorded once; WARN emitted
            bot._market_sync_and_sell(char, "air")
            self.assertEqual(ack_calls, [["ev-dup-1"]])
            self.assertEqual(bot.market_state.data["sales_total_gold"], 25)
            self.assertEqual(len(bot.market_state.data["sales_history"]), 1)
            self.assertEqual(bot.market_state.data["sales_history_total"], 1)

            # 2) Next sync redelivers ev-dup-1 alongside new ev-dup-2 -> both acked, ONLY ev-dup-2 recorded
            current_evs[:] = [ev1, ev2]
            res2 = bot._market_sync_and_sell(char, "air")
            self.assertEqual(ack_calls[-1], ["ev-dup-1", "ev-dup-2"])
            self.assertEqual(res2["events_acked"], 2)
            self.assertEqual(res2["sales_gold"], 270)
            self.assertEqual(res2["sales_recorded"], 1)
            self.assertEqual(bot.market_state.data["sales_total_gold"], 295)
            self.assertEqual(bot.market_state.data["sales_history_total"], 2)
            self.assertEqual([x["event_id"] for x in bot.market_state.data["sales_history"]], ["ev-dup-2", "ev-dup-1"])

            # 3) Third sync redelivers ev-dup-1 alone -> acked to clear server, zero double count, zero extra log
            current_evs[:] = [ev1]
            res3 = bot._market_sync_and_sell(char, "air")
            self.assertEqual(ack_calls[-1], ["ev-dup-1"])
            self.assertEqual(res3["sales_gold"], 0)
            self.assertEqual(res3["sales_recorded"], 0)
            self.assertEqual(bot.market_state.data["sales_total_gold"], 295)
            self.assertEqual(len(bot.market_state.data["sales_history"]), 2)
            sold_logs = [e for e in self._read_events(bot) if e.get("event") == "market_listing_sold"]
            self.assertEqual([e["event_id"] for e in sold_logs], ["ev-dup-1", "ev-dup-2"])

    def test_v30_sold_event_missing_metadata_maps_listing_meta_and_catalog_name(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._char()
            bot.market_state.update(
                listing_meta={
                    "lid-by-id": {
                        "char_id": "char-v30",
                        "def_id": "binding_root",
                        "item_id": "itm-root-1",
                        "qty": 10,
                        "total_price": 236,
                        "listed_at": int(time.time()) - 100,
                    },
                    "lid-by-item": {
                        "char_id": "char-v30",
                        "def_id": "capstalker_mantle",
                        "item_id": "itm-mantle-1",
                        "qty": 1,
                        "total_price": 145,
                        "listed_at": int(time.time()) - 100,
                    },
                    "lid-by-unique": {
                        "char_id": "char-v30",
                        "def_id": "singing_sap",
                        "item_id": "itm-sap-1",
                        "qty": 10,
                        "total_price": 839,
                        "listed_at": int(time.time()) - 100,
                    },
                }
            )
            self._stub_market_io(
                bot,
                char,
                lambda cid: [
                    # Missing def_id & name -> mapped via listing_meta[listing_id]
                    {"id": "ev-m1", "status": "SOLD", "listingId": "lid-by-id", "gold": 236},
                    # Missing listingId & def_id & name -> mapped via listing_meta item_id
                    {"id": "ev-m2", "status": "SOLD", "itemId": "itm-mantle-1", "gold": 145},
                    # Live /events shape: only {id, status, quantity, name, gold} -> catalog reverse lookup + unique meta
                    {"id": "ev-m3", "status": "SOLD", "quantity": 10, "name": "Singing Sap", "gold": 839},
                    # Bare minimal event -> no crash, still records & adds gold
                    {"id": "ev-m4", "status": "SOLD", "gold": 55},
                ],
            )
            res = bot._market_sync_and_sell(char, "air")
            self.assertTrue(res["ok"])
            self.assertEqual(res["sales_gold"], 236 + 145 + 839 + 55)
            self.assertEqual(bot.market_state.data["sales_total_gold"], 1275)

            by_eid = {x["event_id"]: x for x in bot.market_state.data["sales_history"]}
            self.assertEqual(by_eid["ev-m1"]["def_id"], "binding_root")
            self.assertEqual(by_eid["ev-m1"]["item_id"], "itm-root-1")
            self.assertEqual(by_eid["ev-m1"]["qty"], 10)
            self.assertEqual(by_eid["ev-m1"]["name"], bot.catalog.items["binding_root"]["name"])

            self.assertEqual(by_eid["ev-m2"]["def_id"], "capstalker_mantle")
            self.assertEqual(by_eid["ev-m2"]["listing_id"], "lid-by-item")
            self.assertEqual(by_eid["ev-m2"]["qty"], 1)
            self.assertEqual(by_eid["ev-m2"]["name"], bot.catalog.items["capstalker_mantle"]["name"])

            self.assertEqual(by_eid["ev-m3"]["def_id"], "singing_sap")
            self.assertEqual(by_eid["ev-m3"]["listing_id"], "lid-by-unique")
            self.assertEqual(by_eid["ev-m3"]["item_id"], "itm-sap-1")
            self.assertEqual(by_eid["ev-m3"]["name"], "Singing Sap")

            self.assertIsNone(by_eid["ev-m4"]["def_id"])
            self.assertEqual(by_eid["ev-m4"]["name"], "unknown")
            self.assertEqual(by_eid["ev-m4"]["qty"], 1)
            self.assertEqual(by_eid["ev-m4"]["total_gold"], 55)
            self.assertEqual(by_eid["ev-m4"]["unit_price"], 55)

    def test_v30_expired_events_not_recorded_in_sales_history(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._char()
            calls = self._stub_market_io(
                bot,
                char,
                lambda cid: [
                    {"id": "ev-exp-1", "status": "EXPIRED", "quantity": 10, "name": "Oak Log", "gold": 0},
                    {"id": "ev-exp-2", "status": "EXPIRED", "quantity": 1, "name": "Iron Ore", "gold": 0},
                ],
            )
            res = bot._market_sync_and_sell(char, "air")
            self.assertEqual(calls["ack"], [["ev-exp-1", "ev-exp-2"]])
            self.assertEqual(res["expired"], 2)
            self.assertEqual(res["sales_gold"], 0)
            self.assertEqual(bot.market_state.data["sales_history"], [])
            self.assertEqual(bot.market_state.data["sales_history_total"], 0)
            self.assertEqual(bot.market_state.data["acked_market_event_ids"], ["ev-exp-1", "ev-exp-2"])
            sold_logs = [e for e in self._read_events(bot) if e.get("event") == "market_listing_sold"]
            self.assertEqual(sold_logs, [])

    def test_v30_sales_history_capped_at_100_and_acked_ids_capped_at_500(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._char()
            # Pre-seed 495 acked IDs + 98 sales entries
            bot.market_state.update(
                acked_market_event_ids=[f"old-ev-{i}" for i in range(495)],
                sales_history=[
                    {
                        "ts": 1700000000 + (98 - i),
                        "time": "2026-12-30T00:00:00+00:00",
                        "event_id": f"old-sale-{98 - i}",
                        "def_id": "iron_ore",
                        "name": "Iron Ore",
                        "qty": 10,
                        "total_gold": 20,
                        "unit_price": 2,
                    }
                    for i in range(98)
                ],
                sales_history_total=98,
                sales_total_gold=1960,
            )
            # Deliver 7 new SOLD + 5 EXPIRED events (total 12 new IDs -> 507 -> trimmed to 500; sales 98+7=105 -> trimmed to 100)
            batch = [
                {
                    "id": f"new-sale-{i}",
                    "status": "SOLD",
                    "quantity": 10,
                    "name": "Moss Fibre",
                    "gold": 30 + i,
                    "soldAt": 1798686000 + i,
                }
                for i in range(1, 8)
            ] + [
                {"id": f"new-exp-{i}", "status": "EXPIRED", "quantity": 10, "name": "Oak Log", "gold": 0}
                for i in range(1, 6)
            ]
            self._stub_market_io(bot, char, lambda cid: batch)
            bot._market_sync_and_sell(char, "air")

            ms = bot.market_state.data
            self.assertEqual(len(ms["sales_history"]), 100)
            self.assertEqual(ms["sales_history_total"], 105)
            # Newest-first ordering verified
            self.assertEqual(ms["sales_history"][0]["event_id"], "new-sale-7")
            self.assertEqual(ms["sales_history"][6]["event_id"], "new-sale-1")
            self.assertEqual(len(ms["acked_market_event_ids"]), 500)
            self.assertEqual(ms["acked_market_event_ids"][-1], "new-exp-5")
            self.assertNotIn("old-ev-0", ms["acked_market_event_ids"])

    def test_v30_legacy_market_state_migration_loads_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            state_dir = tmp / "state"
            state_dir.mkdir(parents=True, exist_ok=True)
            # Write legacy market_state.json without sales_history / sales_history_total / acked_market_event_ids
            legacy = {
                "price_cache": {},
                "listing_meta": {},
                "item_reprice_counts": {},
                "sales_total_gold": 2467,
                "fees_total_gold": 166,
                "expected_sales_gold": 5754,
                "last_market_sync_at": 1798685331,
            }
            (state_dir / "market_state.json").write_text(json.dumps(legacy), encoding="utf-8")

            bot = self._make_bot(tmp)
            self.assertEqual(bot.market_state.data["sales_total_gold"], 2467)
            self.assertEqual(bot.market_state.data["fees_total_gold"], 166)
            self.assertEqual(bot.market_state.data["sales_history"], [])
            self.assertEqual(bot.market_state.data["sales_history_total"], 0)
            self.assertEqual(bot.market_state.data["acked_market_event_ids"], [])

            char = self._char()
            self._stub_market_io(
                bot,
                char,
                lambda cid: [{"id": "ev-after-mig", "status": "SOLD", "quantity": 10, "name": "Oak Log", "gold": 100}],
            )
            bot._market_sync_and_sell(char, "air")
            self.assertEqual(bot.market_state.data["sales_total_gold"], 2567)
            self.assertEqual(bot.market_state.data["sales_history_total"], 1)
            self.assertEqual(len(bot.market_state.data["sales_history"]), 1)
            self.assertEqual(bot.market_state.data["sales_history"][0]["def_id"], "oak_log")


class TestV31IdleNoSafeActionFallback(unittest.TestCase):
    """V3.1: Anti-early-idle fallback chain (deferred side quests, safe lower-tier hunt, cross-map gather, contested retry, short idle break)."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.engine = StrategyEngine(cls.catalog, CombatPolicy(), EconomyPolicy())

    def _make_bot(self, tmp: Path, *, min_break_m: float = 5.0, max_break_m: float = 15.0) -> DawnGlassBot:
        secrets = tmp / "account.json"
        secrets.write_text(
            json.dumps(
                {
                    "email": "test@example.com",
                    "password": "secret",
                    "registration_status": "wallet_registered",
                    "turnstile_site_key": "k",
                }
            ),
            encoding="utf-8",
        )
        os.chmod(secrets, 0o600)
        cfg = BotConfig(
            auth_mode="wallet",
            secrets_path=secrets,
            wallet_key_path=tmp / "wallet.json",
            session_path=tmp / "session.json",
            logs_dir=tmp / "logs",
            state_dir=tmp / "state",
            chrome_profile_dir=tmp / "chrome",
            schedule=ScheduleConfig(
                active_start_hour=0,
                active_end_hour=24,
                min_session_minutes=20.0,
                max_session_minutes=40.0,
                min_break_minutes=min_break_m,
                max_break_minutes=max_break_m,
                action_delay_min_s=0.0,
                action_delay_max_s=0.0,
                micro_pause_prob=0.0,
                random_side_action_prob=0.0,
                skip_tick_prob=0.0,
            ),
        )
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda multiplier=1.0: 0.0  # type: ignore[method-assign]
        return bot

    @staticmethod
    def _read_events(bot: DawnGlassBot) -> list[dict[str, Any]]:
        p = bot.config.logs_dir / "bot_events.jsonl"
        if not p.exists():
            return []
        return [json.loads(line) for line in p.read_text(encoding="utf-8").splitlines() if line.strip()]

    def _lv28_main_char(
        self,
        *,
        cur_map: str = "LW-H0",
        groups: Optional[list[dict[str, Any]]] = None,
        quest_progress: Optional[list[Any]] = None,
        inventory: Optional[list[dict[str, Any]]] = None,
        bag_upgrades: int = 1,
    ) -> dict[str, Any]:
        qp = list(quest_progress) if quest_progress is not None else [["amber_broken_oath", "active", [1]]]
        return {
            "id": "11111111-1111-4111-8111-111111111111",
            "name": "HeroMain",
            "classId": "farstrider",
            "level": 28,
            "xp": 14588,
            "hp": 297,
            "maxHp": 297,
            "derivedStats": {"maxHp": 297},
            "energy": 1000,
            "gold": 114,
            "bagUpgrades": bag_upgrades,
            "currentMapId": cur_map,
            "position": {"x": 12, "y": 12},
            "attributes": {"earth": 99, "vitality": 36, "fire": 0, "air": 0, "water": 0},
            "characterPoints": 0,
            "spellPoints": 0,
            "spellRanks": {"farstrider_thorn_volley": 5, "farstrider_briar_pin": 5, "farstrider_fleet_arrow": 3},
            "knownSpellIds": ["farstrider_thorn_volley", "farstrider_briar_pin", "farstrider_fleet_arrow"],
            "professions": [
                {"id": "woodworker", "level": 10, "xp": 163},
                {"id": "miner", "level": 5, "xp": 36},
                {"id": "hunter_fisher", "level": 11, "xp": 167},
                {"id": "forgecrafter", "level": 1, "xp": 0},
            ],
            "inventory": list(inventory or []),
            "trackedQuestId": "amber_broken_oath",
            "questProgress": qp,
            "adventureQuest": {"encounterGroups": list(groups or [])},
        }

    def _all_pb_and_resin_unsafe_groups(self) -> list[dict[str, Any]]:
        """Build live encounter groups where every resin_warden map and every PB-* map is unsafe/blacklisted."""
        groups: list[dict[str, Any]] = []
        # All 3 resin_warden maps (AH-06, AH-11, AH-19): only dangerous multi-mob packs
        for mid in ("AH-06", "AH-11", "AH-19"):
            groups.append(
                {
                    "id": f"roaming-resin_warden-{mid.lower()}-1",
                    "mapId": mid,
                    "encounterType": "resin_warden",
                    "enemyEncounterTypes": ["resin_warden", "barkmaw_elder"],
                    "size": 2,
                    "position": {"x": 10, "y": 10},
                    "respawnAt": 0,
                }
            )
            groups.append(
                {
                    "id": f"roaming-barkmaw_elder-{mid.lower()}-2",
                    "mapId": mid,
                    "encounterType": "barkmaw_elder",
                    "enemyEncounterTypes": ["barkmaw_elder", "barkmaw_howler", "barkmaw_elder", "resin_warden"],
                    "size": 4,
                    "position": {"x": 14, "y": 12},
                    "respawnAt": 0,
                }
            )
        # Every PB-* map: only 3-4 mob packs (eff_hp >> 668) or boss-HP > 450
        for mid in sorted(m for m in self.catalog.maps if str(m).startswith("PB-")):
            spawns = list(self.catalog.maps[mid].get("spawns") or ["pale_witness"])
            m0 = spawns[0]
            m1 = spawns[-1]
            groups.append(
                {
                    "id": f"roaming-{m0}-{mid.lower()}-1",
                    "mapId": mid,
                    "encounterType": m0,
                    "enemyEncounterTypes": [m0, m1, m0, m1],
                    "size": 4,
                    "position": {"x": 11, "y": 11},
                    "respawnAt": 0,
                }
            )
        return groups

    def test_v31_amber_broken_oath_risk_blocks_dangerous_packs_and_allows_solo(self) -> None:
        """Main Lv28 risk model blocks dangerous 2-4 mob resin_warden/PB packs while allowing solo resin_warden & safe AH groups."""
        now_ms = 1_000_000
        bl = {
            "id:roaming-hushhorn_grazer-pb-08-2",
            "sig:PB-08|hushhorn_grazer,pale_witness",
        }
        g_ah06_4pack = {
            "id": "roaming-barkmaw_elder-ah-06-3",
            "mapId": "AH-06",
            "encounterType": "barkmaw_elder",
            "enemyEncounterTypes": ["barkmaw_elder", "barkmaw_howler", "barkmaw_elder", "resin_warden"],
            "size": 4,
            "respawnAt": 0,
        }
        g_ah06_2pack = {
            "id": "roaming-resin_warden-ah-06-1",
            "mapId": "AH-06",
            "encounterType": "resin_warden",
            "enemyEncounterTypes": ["resin_warden", "barkmaw_elder"],
            "size": 2,
            "respawnAt": 0,
        }
        g_ah11_3pack = {
            "id": "roaming-barkmaw_howler-ah-11-2",
            "mapId": "AH-11",
            "encounterType": "barkmaw_howler",
            "enemyEncounterTypes": ["barkmaw_howler", "resin_warden", "barkmaw_howler"],
            "size": 3,
            "respawnAt": 0,
        }
        g_ah06_solo = {
            "id": "roaming-resin_warden-ah-06-solo",
            "mapId": "AH-06",
            "encounterType": "resin_warden",
            "enemyEncounterTypes": ["resin_warden"],
            "size": 1,
            "respawnAt": 0,
        }
        g_pb08_bl = {
            "id": "roaming-hushhorn_grazer-pb-08-2",
            "mapId": "PB-08",
            "encounterType": "hushhorn_grazer",
            "enemyEncounterTypes": ["hushhorn_grazer", "pale_witness"],
            "size": 2,
            "respawnAt": 0,
        }
        g_ah04_solo_sap = {
            "id": "roaming-sapcaller-ah-04-1",
            "mapId": "AH-04",
            "encounterType": "sapcaller",
            "enemyEncounterTypes": ["sapcaller"],
            "size": 1,
            "respawnAt": 0,
        }

        self.assertFalse(
            self.engine.is_encounter_group_safe(g_ah06_4pack, 28, now_ms=now_ms, blacklisted_keys=bl, primary_element="earth", player_max_hp=297)
        )
        self.assertFalse(
            self.engine.is_encounter_group_safe(g_ah06_2pack, 28, now_ms=now_ms, blacklisted_keys=bl, primary_element="earth", player_max_hp=297)
        )
        self.assertFalse(
            self.engine.is_encounter_group_safe(g_ah11_3pack, 28, now_ms=now_ms, blacklisted_keys=bl, primary_element="earth", player_max_hp=297)
        )
        self.assertFalse(
            self.engine.is_encounter_group_safe(g_pb08_bl, 28, now_ms=now_ms, blacklisted_keys=bl, primary_element="earth", player_max_hp=297)
        )
        self.assertTrue(
            self.engine.is_encounter_group_safe(g_ah06_solo, 28, now_ms=now_ms, blacklisted_keys=bl, primary_element="earth", player_max_hp=297)
        )
        self.assertTrue(
            self.engine.is_encounter_group_safe(g_ah04_solo_sap, 28, now_ms=now_ms, blacklisted_keys=bl, primary_element="earth", player_max_hp=297)
        )

    def test_v31_lv28_blocked_quest_and_pb_unsafe_falls_back_to_side_quest_then_safe_lower_tier_hunt(self) -> None:
        """Main Lv28 with amber_broken_oath + PB all unsafe & LW-H0 depleted falls back to (a) side quest or (b) safe AH/MW hunt."""
        groups = self._all_pb_and_resin_unsafe_groups()
        # Add live safe lower-tier encounters in AH-04 (sapcaller solo) and MW-08 (glasswing solo)
        groups.extend(
            [
                {
                    "id": "roaming-sapcaller-ah-04-1",
                    "mapId": "AH-04",
                    "encounterType": "sapcaller",
                    "enemyEncounterTypes": ["sapcaller"],
                    "size": 1,
                    "position": {"x": 8, "y": 8},
                    "respawnAt": 0,
                },
                {
                    "id": "roaming-glasswing-mw-08-1",
                    "mapId": "MW-08",
                    "encounterType": "glasswing",
                    "enemyEncounterTypes": ["glasswing"],
                    "size": 1,
                    "position": {"x": 9, "y": 9},
                    "respawnAt": 0,
                },
            ]
        )
        # Depleted LW-H0 world snapshot (all oak_log nodes unavailable)
        depleted_lwh0_world = {
            "adventureEntities": [
                {
                    "id": r["id"],
                    "kind": "resource",
                    "name": "Oak Log",
                    "x": r["position"]["x"],
                    "y": r["position"]["y"],
                    "available": False,
                    "availableAt": 9_999_999,
                }
                for r in (self.catalog.maps["LW-H0"].get("resources") or [])
            ]
        }

        # (a) With available deferred side quests -> accepts nearest reachable side quest (chair_supper on DG-INN, 1 hop)
        char_with_side = self._lv28_main_char(
            groups=groups,
            quest_progress=[
                ["amber_broken_oath", "active", [1]],
                ["chair_supper", "available", [0]],
                ["loom_glass", "available", [0]],
            ],
        )
        blocked_out: list[dict[str, Any]] = []
        p_side = self.engine.plan_next_action(
            char_with_side,
            depleted_lwh0_world,
            primary_element="earth",
            now_ms=1000,
            blocked_quests_out=blocked_out,
        )
        self.assertEqual(p_side.kind, "accept_quest")
        self.assertEqual(p_side.quest_id, "chair_supper")
        self.assertEqual(p_side.target_map_id, "DG-INN")
        self.assertTrue(any(b["quest_id"] == "amber_broken_oath" for b in blocked_out))

        # (b) With NO available side quests -> falls back to safe lower-tier hunt (NOT idle, NOT PB, NOT unsafe AH-06/11/19!)
        char_no_side = self._lv28_main_char(
            groups=groups,
            quest_progress=[["amber_broken_oath", "active", [1]]],
        )
        p_hunt = self.engine.plan_next_action(
            char_no_side,
            depleted_lwh0_world,
            primary_element="earth",
            now_ms=1000,
        )
        self.assertEqual(p_hunt.kind, "hunt")
        self.assertFalse(p_hunt.target_map_id.startswith("PB-"))
        self.assertNotIn(p_hunt.target_map_id, ("AH-06", "AH-11", "AH-19"))
        self.assertIn("Lower-Tier Fallback", p_hunt.reason)

    def test_v31_lw_h0_depleted_and_all_hunts_blocked_expands_to_cross_map_gather(self) -> None:
        """When quest & all hunts are blocked and LW-H0 nodes are depleted/contested, fallback expands to nearby gather map."""
        groups = self._all_pb_and_resin_unsafe_groups()
        char = self._lv28_main_char(groups=groups, quest_progress=[["amber_broken_oath", "active", [1]]])
        lwh0_resources = list(self.catalog.maps["LW-H0"].get("resources") or [])
        # Mark all LW-H0 nodes unavailable or on contested cooldown
        world_lwh0_depleted = {
            "adventureEntities": [
                {
                    "id": r["id"],
                    "kind": "resource",
                    "name": "Oak Log",
                    "x": r["position"]["x"],
                    "y": r["position"]["y"],
                    "available": (idx == 0),
                    "availableAt": 0 if idx == 0 else 9_999_999,
                }
                for idx, r in enumerate(lwh0_resources)
            ]
        }
        contested_id = str(lwh0_resources[0]["id"])
        # Simulate every monster map blocked for hunting by passing blocked_maps only to hunt? Or via direct _plan_fallback_gather + plan_next_action
        # Put all combat maps into blocked_targets? Easier: test via _plan_fallback_gather(allow_cross_map=True) AND via plan_next_action with mocked choose_hunting_spot=None.
        p_cross = self.engine._plan_fallback_gather(
            char,
            world_lwh0_depleted,
            "LW-H0",
            now_ms=1000,
            excluded_entity_ids={contested_id},
            allow_cross_map=True,
        )
        self.assertIsNotNone(p_cross)
        assert p_cross is not None
        self.assertEqual(p_cross.kind, "gather")
        self.assertNotEqual(p_cross.target_map_id, "LW-H0")
        self.assertIn("Cross-map fallback gather", p_cross.reason)
        self.assertLessEqual(self.catalog.map_hops("LW-H0", p_cross.target_map_id), self.engine.economy.fallback_gather_max_hops)

        # Blocking that first cross-map gather target picks a different map instead of looping
        p_cross2 = self.engine._plan_fallback_gather(
            char,
            world_lwh0_depleted,
            "LW-H0",
            now_ms=1000,
            excluded_entity_ids={contested_id},
            blocked_maps={p_cross.target_map_id},
            allow_cross_map=True,
        )
        self.assertIsNotNone(p_cross2)
        assert p_cross2 is not None
        self.assertNotEqual(p_cross2.target_map_id, p_cross.target_map_id)
        self.assertNotEqual(p_cross2.target_map_id, "LW-H0")

    def test_v31_contested_gather_node_retries_alternate_node_in_cycle(self) -> None:
        """Contested node ('Another Tracebearer already gathered this node') retries next live node in-cycle without idling."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "11111111-1111-4111-8111-111111111111"
            bot._activate_character(cid)
            groups = self._all_pb_and_resin_unsafe_groups()
            char = self._lv28_main_char(groups=groups, quest_progress=[["amber_broken_oath", "active", [1]]])
            lwh0_res = list(self.catalog.maps["LW-H0"].get("resources") or [])
            self.assertGreaterEqual(len(lwh0_res), 2)
            node1, node2 = lwh0_res[0], lwh0_res[1]
            world_live = {
                "character": dict(char),
                "adventureEntities": [
                    {
                        "id": node1["id"],
                        "kind": "resource",
                        "name": "Oak Log",
                        "x": node1["position"]["x"],
                        "y": node1["position"]["y"],
                        "available": True,
                    },
                    {
                        "id": node2["id"],
                        "kind": "resource",
                        "name": "Oak Log",
                        "x": node2["position"]["x"],
                        "y": node2["position"]["y"],
                        "available": True,
                    },
                ],
            }

            bot.client.login = lambda prefer_browser=True: None  # type: ignore[method-assign]
            bot.client.list_characters = lambda: [dict(char)]  # type: ignore[method-assign]
            bot.client.get_character = lambda c: dict(char)  # type: ignore[method-assign]
            bot.client.get_battle = lambda c: (_ for _ in ()).throw(ApiHttpError(404, "GET", f"/v1/battles/{c}", "none"))  # type: ignore[method-assign]
            bot.client.get_world = lambda c: dict(world_live)  # type: ignore[method-assign]
            bot.client.get_latest_map_encounters = lambda *a, **kw: []  # type: ignore[method-assign]
            bot.client.get_latest_map_resources = lambda *a, **kw: {}  # type: ignore[method-assign]
            bot._maybe_town_hub = lambda *a, **kw: None  # type: ignore[method-assign]
            bot._optimize_inventory_and_gold = lambda *a, **kw: None  # type: ignore[method-assign]
            bot._claim_ready_achievements = lambda *a, **kw: []  # type: ignore[method-assign]
            # Force fallback gather path (no hunt)
            bot.strategy.choose_hunting_spot = lambda *a, **kw: None  # type: ignore[method-assign]

            attempted_nodes: list[str] = []

            def fake_execute(ch: dict[str, Any], plan: ActionPlan, *a: Any, **kw: Any) -> dict[str, Any]:
                attempted_nodes.append(str(plan.entity_id))
                if len(attempted_nodes) == 1:
                    bot._set_node_cooldown(str(plan.entity_id), plan.resource_id)
                    return {
                        "action": "gather",
                        "resource_id": plan.resource_id,
                        "entity_id": plan.entity_id,
                        "status": "node_unavailable",
                        "battle_fought": False,
                    }
                return {
                    "action": "gather",
                    "resource_id": plan.resource_id,
                    "entity_id": plan.entity_id,
                    "battle_fought": False,
                }

            bot._execute_action_plan = fake_execute  # type: ignore[method-assign]
            res = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(res["status"], "ok")
            self.assertEqual(res["plan_kind"], "gather")
            self.assertEqual(len(attempted_nodes), 2)
            self.assertNotEqual(attempted_nodes[0], attempted_nodes[1])

    def test_v31_true_exhaustion_emits_rich_idle_and_uses_short_idle_break(self) -> None:
        """When truly zero quests/hunts/gathers are available, emits rich idle_no_safe_action and schedules short 90-180s break."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td), min_break_m=5.0, max_break_m=15.0)
            cid = "11111111-1111-4111-8111-111111111111"
            bot._activate_character(cid)
            now = int(time.time())
            bot.state.update(
                lost_encounters_until={
                    "id:roaming-hushhorn_grazer-pb-08-2": now + 3600,
                    "sig:PB-08|hushhorn_grazer,pale_witness": now + 3600,
                }
            )
            bot._save_active_char_state()

            # Bag 30/30 full with unique non-gatherable items -> neither same-map nor cross-map gather can add a slot
            full_bag = [
                {"id": f"uniq-{i}", "definitionId": f"unique_drop_{i}", "quantity": 1, "equipped": False}
                for i in range(30)
            ]
            groups = self._all_pb_and_resin_unsafe_groups()
            char = self._lv28_main_char(
                groups=groups,
                quest_progress=[["amber_broken_oath", "active", [1]]],
                inventory=full_bag,
                bag_upgrades=1,
            )
            world_lwh0 = {
                "character": dict(char),
                "adventureEntities": [
                    {
                        "id": "forest-lw-h0-3-5",
                        "kind": "resource",
                        "name": "Oak Log",
                        "x": 3,
                        "y": 5,
                        "available": False,
                        "availableAt": 9_999_999,
                    }
                ],
            }

            bot.client.login = lambda prefer_browser=True: None  # type: ignore[method-assign]
            bot.client.list_characters = lambda: [dict(char)]  # type: ignore[method-assign]
            bot.client.get_character = lambda c: dict(char)  # type: ignore[method-assign]
            bot.client.get_battle = lambda c: (_ for _ in ()).throw(ApiHttpError(404, "GET", f"/v1/battles/{c}", "none"))  # type: ignore[method-assign]
            bot.client.get_world = lambda c: dict(world_lwh0)  # type: ignore[method-assign]
            bot.client.get_latest_map_encounters = lambda *a, **kw: []  # type: ignore[method-assign]
            bot.client.get_latest_map_resources = lambda *a, **kw: {}  # type: ignore[method-assign]
            bot._maybe_town_hub = lambda *a, **kw: None  # type: ignore[method-assign]
            bot.strategy.choose_hunting_spot = lambda *a, **kw: None  # type: ignore[method-assign]

            rc, payload = bot.run_session_loop(allow_idle_skip=False)
            self.assertEqual(rc, 0)
            self.assertEqual(payload["status"], "idle")
            self.assertEqual(payload["action"], "idle_no_safe_action")

            events = self._read_events(bot)
            idle_evs = [e for e in events if e.get("event") == "idle_no_safe_action"]
            ended_evs = [e for e in events if e.get("event") == "session_ended"]
            self.assertEqual(len(idle_evs), 1)
            self.assertEqual(idle_evs[0]["blocked_quests"], ["amber_broken_oath"])
            self.assertEqual(idle_evs[0]["active_blacklists"], 2)
            self.assertIn("fallback_tried", idle_evs[0])
            self.assertIn("blocked_gather_maps", idle_evs[0])
            self.assertEqual(len(ended_evs), 1)
            self.assertEqual(ended_evs[0]["reason"], "idle_no_safe_action")
            # Short idle break (90-180s) instead of full 5-15m (300-900s) break!
            self.assertGreaterEqual(ended_evs[0]["break_seconds"], 90)
            self.assertLessEqual(ended_evs[0]["break_seconds"], 180)


class TestV32AmberhollowRiskAndKeyCooldown(unittest.TestCase):
    """V3.2: Conditional high-level Amberhollow pack risk model + Bank key cooldown gate."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.cfg = BotConfig.from_env()
        cls.catalog = GameCatalog.load(cls.cfg.game_data_path)
        cls.engine = StrategyEngine(cls.catalog, cls.cfg.combat, cls.cfg.economy)

    def _make_bot(self, tmpdir: Path) -> DawnGlassBot:
        cfg = BotConfig.from_env()
        cfg.state_dir = tmpdir / "state"
        cfg.logs_dir = tmpdir / "logs"
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda *a, **kw: None  # type: ignore[method-assign]
        bot.scheduler.sleep_poll = lambda *a, **kw: None  # type: ignore[method-assign]
        bot.scheduler.is_within_active_hours = lambda *a, **kw: True  # type: ignore[method-assign]
        bot.scheduler.can_play = lambda *a, **kw: (True, "ok")  # type: ignore[method-assign]
        bot.client._record_movement_cooldown = lambda *a, **kw: None  # type: ignore[method-assign]
        bot.client.wait_movement_ready = lambda *a, **kw: None  # type: ignore[method-assign]
        return bot

    def _read_events(self, bot: DawnGlassBot) -> list[dict[str, Any]]:
        if not bot.logger.log_path.exists():
            return []
        return [json.loads(line) for line in bot.logger.log_path.read_text().splitlines() if line.strip()]

    def _lv29_main_char(
        self,
        *,
        level: int = 29,
        hp: int = 297,
        max_hp: int = 297,
        map_id: str = "AH-04",
        groups: Optional[list[dict[str, Any]]] = None,
        quest_progress: Optional[list[Any]] = None,
        inventory: Optional[list[dict[str, Any]]] = None,
        gold: int = 200,
    ) -> dict[str, Any]:
        return {
            "id": "11111111-1111-4111-8111-111111111111",
            "name": "HeroMain",
            "level": level,
            "hp": hp,
            "maxHp": max_hp,
            "derivedStats": {"maxHp": max_hp, "earth": 115, "vitality": 91},
            "energy": 1000,
            "gold": gold,
            "currentMapId": map_id,
            "position": {"x": 12, "y": 12},
            "attributes": {"earth": 104, "vitality": 36, "air": 0, "fire": 0, "water": 0},
            "inventory": list(inventory or []),
            "bagUpgrades": 1,
            "questProgress": list(quest_progress or []),
            "adventureQuest": {"encounterGroups": list(groups or [])},
        }

    def test_v32_conditional_group_size_and_eff_hp_thresholds(self) -> None:
        """Lv<24 stays capped at 3; Lv>=24 allows safe over-leveled size-4 & size-3 packs while blocking lethal/resistant/healer packs."""
        now_ms = 1_000_000

        # Level-based size caps: Lv<=3->1, Lv4..10->2, Lv11..23->3, Lv>=24->4; consecutive losses always tighten
        self.assertEqual(self.engine.max_safe_group_size(3), 1)
        self.assertEqual(self.engine.max_safe_group_size(10), 2)
        self.assertEqual(self.engine.max_safe_group_size(21), 3)
        self.assertEqual(self.engine.max_safe_group_size(23), 3)
        self.assertEqual(self.engine.max_safe_group_size(24), 4)
        self.assertEqual(self.engine.max_safe_group_size(29), 4)
        self.assertEqual(self.engine.max_safe_group_size(29, consecutive_losses=1), 2)
        self.assertEqual(self.engine.max_safe_group_size(29, consecutive_losses=2), 1)

        # Real audited live packs from 2026-12-31
        g_ah12_safe4 = {
            "id": "roaming-barkmaw_pup-ah-12-3",
            "mapId": "AH-12",
            "encounterType": "barkmaw_pup",
            "enemyEncounterTypes": ["barkmaw_pup", "amber_spitter", "barkmaw_pup", "amber_spitter"],
            "size": 4,
            "respawnAt": 0,
        }  # Lv13 all, res<=15%, 0 healers, eff(earth)=714.5 (2.41x)
        g_ah12_highres4 = {
            "id": "roaming-amber_spitter-ah-12-1",
            "mapId": "AH-12",
            "encounterType": "amber_spitter",
            "enemyEncounterTypes": ["amber_spitter", "sapling_husk", "sapling_husk", "barkmaw_pup"],
            "size": 4,
            "respawnAt": 0,
        }  # sapling_husk 20% earth res, eff=819.8 (2.76x)
        g_ah18_healer4 = {
            "id": "roaming-amber_spitter-ah-18-2",
            "mapId": "AH-18",
            "encounterType": "amber_spitter",
            "enemyEncounterTypes": ["amber_spitter", "barkmaw_howler", "barkmaw_howler", "sapcaller"],
            "size": 4,
            "respawnAt": 0,
        }  # healer + eff=874.9 (2.95x)
        g_ah18_high_eff4 = {
            "id": "roaming-barkmaw_howler-ah-18-3",
            "mapId": "AH-18",
            "encounterType": "barkmaw_howler",
            "enemyEncounterTypes": ["barkmaw_howler", "amber_spitter", "amber_spitter", "barkmaw_howler"],
            "size": 4,
            "respawnAt": 0,
        }  # eff=810.5 (2.73x) > 2.50x
        g_ah06_lethal4 = {
            "id": "roaming-resin_warden-ah-06-1",
            "mapId": "AH-06",
            "encounterType": "resin_warden",
            "enemyEncounterTypes": ["resin_warden", "barkmaw_elder", "resin_warden", "barkmaw_howler"],
            "size": 4,
            "respawnAt": 0,
        }  # eff=1599.2 (5.38x)
        g_ah08_safe3 = {
            "id": "roaming-barkmaw_stalker-ah-08-1",
            "mapId": "AH-08",
            "encounterType": "barkmaw_stalker",
            "enemyEncounterTypes": ["barkmaw_stalker", "barkmaw_howler", "barkmaw_stalker"],
            "size": 3,
            "respawnAt": 0,
        }  # eff=686.5 (2.31x)
        g_ah18_safe3 = {
            "id": "roaming-sapcaller-ah-18-1",
            "mapId": "AH-18",
            "encounterType": "sapcaller",
            "enemyEncounterTypes": ["sapcaller", "barkmaw_howler", "sapcaller"],
            "size": 3,
            "respawnAt": 0,
        }  # eff=697.1 (2.35x)
        g_ah19_heavy3 = {
            "id": "roaming-resin_warden-ah-19-1",
            "mapId": "AH-19",
            "encounterType": "resin_warden",
            "enemyEncounterTypes": ["resin_warden", "barkmaw_howler", "barkmaw_howler"],
            "size": 3,
            "respawnAt": 0,
        }  # eff=962.8 (3.24x)

        # Lv29 (maxHp=297, earth): safe size-4 and safe size-3 packs accepted
        self.assertTrue(
            self.engine.is_encounter_group_safe(g_ah12_safe4, 29, now_ms=now_ms, primary_element="earth", player_max_hp=297, player_hp=297)
        )
        self.assertTrue(
            self.engine.is_encounter_group_safe(g_ah08_safe3, 29, now_ms=now_ms, primary_element="earth", player_max_hp=297, player_hp=297)
        )
        self.assertTrue(
            self.engine.is_encounter_group_safe(g_ah18_safe3, 29, now_ms=now_ms, primary_element="earth", player_max_hp=297, player_hp=297)
        )

        # Unsafe / high-resist / healer / high-eff packs MUST remain rejected
        self.assertFalse(
            self.engine.is_encounter_group_safe(g_ah12_highres4, 29, now_ms=now_ms, primary_element="earth", player_max_hp=297)
        )
        self.assertFalse(
            self.engine.is_encounter_group_safe(g_ah18_healer4, 29, now_ms=now_ms, primary_element="earth", player_max_hp=297)
        )
        self.assertFalse(
            self.engine.is_encounter_group_safe(g_ah18_high_eff4, 29, now_ms=now_ms, primary_element="earth", player_max_hp=297)
        )
        self.assertFalse(
            self.engine.is_encounter_group_safe(g_ah06_lethal4, 29, now_ms=now_ms, primary_element="earth", player_max_hp=297)
        )
        self.assertFalse(
            self.engine.is_encounter_group_safe(g_ah19_heavy3, 29, now_ms=now_ms, primary_element="earth", player_max_hp=297)
        )

        # Lv<24 still blocks size-4 AND keeps strict 2.25x ratio
        self.assertFalse(
            self.engine.is_encounter_group_safe(g_ah12_safe4, 23, now_ms=now_ms, primary_element="earth", player_max_hp=297)
        )
        self.assertFalse(
            self.engine.is_encounter_group_safe(g_ah08_safe3, 23, now_ms=now_ms, primary_element="earth", player_max_hp=297)
        )

        # Consecutive losses, blacklist, and low player_hp (<92%) still block size-4 / high-eff packs
        self.assertFalse(
            self.engine.is_encounter_group_safe(g_ah12_safe4, 29, now_ms=now_ms, consecutive_losses=1, primary_element="earth", player_max_hp=297)
        )
        self.assertFalse(
            self.engine.is_encounter_group_safe(g_ah08_safe3, 29, now_ms=now_ms, consecutive_losses=1, primary_element="earth", player_max_hp=297)
        )
        self.assertFalse(
            self.engine.is_encounter_group_safe(
                g_ah12_safe4, 29, now_ms=now_ms, blacklisted_keys={"id:roaming-barkmaw_pup-ah-12-3"}, primary_element="earth", player_max_hp=297
            )
        )
        self.assertFalse(
            self.engine.is_encounter_group_safe(
                g_ah12_safe4, 29, now_ms=now_ms, primary_element="earth", player_max_hp=297, player_hp=260
            )
        )

    def test_v32_four_amberhollow_quests_progress_safely_and_av_cs_solo_still_blocked(self) -> None:
        """Real live pack fixtures unblock pear_fence/loom_spit/rest_voice, keep 1599 effHP blocked, unblock safe resin_warden duo, and keep AV/CS solo blocked."""
        now_ms = 1_000_000
        live_groups = [
            # AH-06 (all lethal 1520-1599 effHP -> must stay blocked!)
            {"id": "roaming-resin_warden-ah-06-1", "mapId": "AH-06", "encounterType": "resin_warden", "enemyEncounterTypes": ["resin_warden", "barkmaw_elder", "resin_warden", "barkmaw_howler"], "size": 4, "position": {"x": 8, "y": 8}, "respawnAt": 0},
            {"id": "roaming-barkmaw_howler-ah-06-2", "mapId": "AH-06", "encounterType": "barkmaw_howler", "enemyEncounterTypes": ["barkmaw_howler", "barkmaw_elder", "barkmaw_elder", "resin_warden"], "size": 4, "position": {"x": 9, "y": 8}, "respawnAt": 0},
            {"id": "roaming-barkmaw_elder-ah-06-3", "mapId": "AH-06", "encounterType": "barkmaw_elder", "enemyEncounterTypes": ["barkmaw_elder", "barkmaw_howler", "barkmaw_elder", "resin_warden"], "size": 4, "position": {"x": 10, "y": 8}, "respawnAt": 0},
            # AH-11 & AH-19 (3-4 packs effHP 962.8-1599.2 -> must stay blocked!)
            {"id": "roaming-barkmaw_howler-ah-11-2", "mapId": "AH-11", "encounterType": "barkmaw_howler", "enemyEncounterTypes": ["barkmaw_howler", "resin_warden", "barkmaw_howler"], "size": 3, "position": {"x": 8, "y": 8}, "respawnAt": 0},
            {"id": "roaming-resin_warden-ah-19-1", "mapId": "AH-19", "encounterType": "resin_warden", "enemyEncounterTypes": ["resin_warden", "barkmaw_howler", "barkmaw_howler"], "size": 3, "position": {"x": 8, "y": 8}, "respawnAt": 0},
            # AH-08: pear_fence safe size-3 (eff=686.5)
            {"id": "roaming-barkmaw_stalker-ah-08-1", "mapId": "AH-08", "encounterType": "barkmaw_stalker", "enemyEncounterTypes": ["barkmaw_stalker", "barkmaw_howler", "barkmaw_stalker"], "size": 3, "position": {"x": 8, "y": 8}, "respawnAt": 0},
            {"id": "roaming-barkmaw_elder-ah-08-3", "mapId": "AH-08", "encounterType": "barkmaw_elder", "enemyEncounterTypes": ["barkmaw_elder", "barkmaw_howler", "barkmaw_elder"], "size": 3, "position": {"x": 9, "y": 8}, "respawnAt": 0},
            # AH-12: loom_spit safe size-4 (eff=714.5)
            {"id": "roaming-barkmaw_pup-ah-12-3", "mapId": "AH-12", "encounterType": "barkmaw_pup", "enemyEncounterTypes": ["barkmaw_pup", "amber_spitter", "barkmaw_pup", "amber_spitter"], "size": 4, "position": {"x": 8, "y": 8}, "respawnAt": 0},
            {"id": "roaming-amber_spitter-ah-12-1", "mapId": "AH-12", "encounterType": "amber_spitter", "enemyEncounterTypes": ["amber_spitter", "sapling_husk", "sapling_husk", "barkmaw_pup"], "size": 4, "position": {"x": 9, "y": 8}, "respawnAt": 0},
            # AH-18: rest_voice safe size-3 (eff=697.1)
            {"id": "roaming-sapcaller-ah-18-1", "mapId": "AH-18", "encounterType": "sapcaller", "enemyEncounterTypes": ["sapcaller", "barkmaw_howler", "sapcaller"], "size": 3, "position": {"x": 8, "y": 8}, "respawnAt": 0},
            {"id": "roaming-amber_spitter-ah-18-2", "mapId": "AH-18", "encounterType": "amber_spitter", "enemyEncounterTypes": ["amber_spitter", "barkmaw_howler", "barkmaw_howler", "sapcaller"], "size": 4, "position": {"x": 9, "y": 8}, "respawnAt": 0},
        ]

        # 1) All 4 active: amber_broken_oath safely blocked (only 962.8-1599.2 packs), while pear_fence unblocks immediately!
        blocked_out: list[dict[str, Any]] = []
        char_all = self._lv29_main_char(
            groups=live_groups,
            quest_progress=[
                ["amber_broken_oath", "active", [1]],
                ["pear_fence", "active", [0, 0]],
                ["loom_spit", "active", [0]],
                ["rest_voice", "active", [0]],
            ],
        )
        plan1 = self.engine.plan_next_action(char_all, primary_element="earth", now_ms=now_ms, blocked_quests_out=blocked_out)
        self.assertEqual(plan1.kind, "quest_kill")
        self.assertEqual(plan1.quest_id, "pear_fence")
        self.assertEqual(plan1.target_map_id, "AH-08")
        self.assertEqual(plan1.monster_id, "barkmaw_stalker")
        self.assertEqual([b["quest_id"] for b in blocked_out], ["amber_broken_oath"])

        # 2) loom_spit active -> chooses AH-12 and picks safe size-4 pack ah-12-3 (NOT high-res ah-12-1)
        char_loom = self._lv29_main_char(
            map_id="AH-12",
            groups=live_groups,
            quest_progress=[["loom_spit", "active", [0]]],
        )
        plan2 = self.engine.plan_next_action(char_loom, primary_element="earth", now_ms=now_ms)
        self.assertEqual(plan2.kind, "quest_kill")
        self.assertEqual(plan2.quest_id, "loom_spit")
        self.assertEqual(plan2.target_map_id, "AH-12")
        picked_ah12 = self.engine.choose_safe_encounter_group(
            char_loom, target_monster_id="amber_spitter", now_ms=now_ms, require_target_match=True, primary_element="earth"
        )
        self.assertIsNotNone(picked_ah12)
        assert picked_ah12 is not None
        self.assertEqual(picked_ah12["id"], "roaming-barkmaw_pup-ah-12-3")

        # 3) rest_voice active -> chooses AH-18 and picks safe size-3 pack ah-18-1 (NOT healer size-4 ah-18-2)
        char_rest = self._lv29_main_char(
            map_id="AH-18",
            groups=live_groups,
            quest_progress=[["rest_voice", "active", [0]]],
        )
        plan3 = self.engine.plan_next_action(char_rest, primary_element="earth", now_ms=now_ms)
        self.assertEqual(plan3.kind, "quest_kill")
        self.assertEqual(plan3.quest_id, "rest_voice")
        self.assertEqual(plan3.target_map_id, "AH-18")
        picked_ah18 = self.engine.choose_safe_encounter_group(
            char_rest, target_monster_id="sapcaller", now_ms=now_ms, require_target_match=True, primary_element="earth"
        )
        self.assertIsNotNone(picked_ah18)
        assert picked_ah18 is not None
        self.assertEqual(picked_ah18["id"], "roaming-sapcaller-ah-18-1")

        # 4) amber_broken_oath: when a safe duo [resin_warden, barkmaw_howler] (eff=720.7 = 2.43x) spawns, quest progresses!
        groups_with_duo = list(live_groups) + [
            {
                "id": "roaming-resin_warden-ah-11-duo",
                "mapId": "AH-11",
                "encounterType": "resin_warden",
                "enemyEncounterTypes": ["resin_warden", "barkmaw_howler"],
                "size": 2,
                "position": {"x": 8, "y": 8},
                "respawnAt": 0,
            }
        ]
        char_oath = self._lv29_main_char(
            groups=groups_with_duo,
            quest_progress=[["amber_broken_oath", "active", [1]]],
        )
        plan4 = self.engine.plan_next_action(char_oath, primary_element="earth", now_ms=now_ms)
        self.assertEqual(plan4.kind, "quest_kill")
        self.assertEqual(plan4.quest_id, "amber_broken_oath")
        self.assertEqual(plan4.target_map_id, "AH-11")
        self.assertEqual(plan4.monster_id, "resin_warden")

        # 5) AV/CS solo dungeon rule stays strictly forbidden (soloAllowed=False)
        ddefs = (getattr(self.catalog, "raw", {}) or {}).get("dungeons") or {}
        checked_dungeons = 0
        for did, dcfg in ddefs.items():
            if isinstance(dcfg, dict) and (did in ("amberheart", "crownless") or "amberheart" in did or "crownless" in did):
                checked_dungeons += 1
                ok_solo, reason_solo = dungeon_rules.dungeon_can_enter(
                    char_all,
                    dcfg,
                    self.cfg.economy,
                    party_size=1,
                    session_remaining_s=1800,
                )
                self.assertFalse(ok_solo)
                self.assertEqual(reason_solo, "solo_not_allowed")
        self.assertGreaterEqual(checked_dungeons, 2)

    def test_v32_high_threat_pre_engage_hp_guard_heals_before_size4_fight(self) -> None:
        """Before engaging a size-4 or >2.25x pack when HP < 92%, bot heals at Fountain instead of risking a wipe."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            g_ah12_safe4 = {
                "id": "roaming-barkmaw_pup-ah-12-3",
                "mapId": "AH-12",
                "encounterType": "barkmaw_pup",
                "enemyEncounterTypes": ["barkmaw_pup", "amber_spitter", "barkmaw_pup", "amber_spitter"],
                "size": 4,
                "position": {"x": 12, "y": 12},
                "respawnAt": 0,
            }
            # 260/297 = 87.5% (>=85% general threshold, but <92% high-threat threshold)
            char = self._lv29_main_char(hp=260, max_hp=297, map_id="AH-12", groups=[g_ah12_safe4])
            bot._activate_character(char["id"], char)
            healed: list[str] = []
            engaged: list[str] = []

            def fake_fountain(c: dict[str, Any]) -> dict[str, Any]:
                healed.append(str(c["id"]))
                return dict(c, hp=297)

            bot._heal_at_fountain = fake_fountain  # type: ignore[method-assign]
            bot._engage_encounter_group = lambda *a, **kw: engaged.append("called") or {}  # type: ignore[method-assign]
            bot.client.get_latest_map_encounters = lambda *a, **kw: []  # type: ignore[method-assign]

            plan = ActionPlan(kind="quest_kill", target_map_id="AH-12", quest_id="loom_spit", monster_id="amber_spitter", reason="test")
            out = bot._execute_action_plan(char, plan, "earth", char["attributes"])
            self.assertEqual(out.get("status"), "healed_before_high_threat")
            self.assertFalse(out.get("battle_fought"))
            self.assertEqual(len(healed), 1)
            self.assertEqual(engaged, [])
            events = self._read_events(bot)
            self.assertTrue(any(e.get("event") == "high_threat_hp_guard_heal" for e in events))

    def test_v32_town_hub_skips_bank_key_probe_during_dungeon_cooldown_and_resumes_after_expiry(self) -> None:
        """During Rootglass cooldown, _town_hub_routine skips Bank key probe (no dungeon_key_not_found_in_bank spam); after expiry, resumes normal V2.1c check/withdraw."""
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            char = self._lv29_main_char(
                map_id="LW-H0",
                gold=350,
                quest_progress=[
                    ["first_rootglass_key", "complete", [1]],
                    ["rootglass_expedition", "complete", [1, 1, 1, 1, 1]],
                ],
            )
            bot._activate_character(char["id"], char)
            bot.config.economy.enable_craft_arbitrage = False
            bot.config.economy.enable_market_selling = False
            bot.config.economy.dungeon_allow_rootglass_repeat = True
            bot.config.economy.keep_pocket_gold = 100
            bot.config.economy.min_bank_deposit_gold = 50

            bank_calls: list[str] = []
            withdraw_calls: list[tuple[str, str, int]] = []
            bank_items_ref: list[dict[str, Any]] = []

            def fake_get_bank(cid: str) -> dict[str, Any]:
                bank_calls.append(cid)
                return {"capacity": 20, "gold": 17000, "items": list(bank_items_ref)}

            def fake_bank_gold(cid: str, direction: str, amount: int) -> dict[str, Any]:
                return {"bankGold": 17000 + amount}

            def fake_bank_move_item(cid: str, iid: str, direction: str, qty: int = 1) -> dict[str, Any]:
                withdraw_calls.append((iid, direction, qty))
                moved = next((it for it in bank_items_ref if it.get("id") == iid), None)
                bank_items_ref[:] = [it for it in bank_items_ref if it.get("id") != iid]
                upd_char = dict(char)
                if moved:
                    upd_char["inventory"] = list(upd_char.get("inventory") or []) + [
                        {"id": f"inv-{iid}", "definitionId": moved["definitionId"], "quantity": qty, "equipped": False}
                    ]
                return {"bank": {"capacity": 20, "gold": 17250, "items": list(bank_items_ref)}, "character": upd_char}

            bot._travel_to_hub_and_refresh = lambda c, hub: dict(c, currentMapId=hub)  # type: ignore[method-assign]
            bot._consolidate_bank_slots_if_tight = lambda c, cid, already_at_bank=False: (c, 0, False)  # type: ignore[method-assign]
            bot.client.move_to_position = lambda *a, **kw: {"character": dict(char)}  # type: ignore[method-assign]
            bot.client.bank_gold = fake_bank_gold  # type: ignore[method-assign]
            bot.client.get_bank = fake_get_bank  # type: ignore[method-assign]
            bot.client.bank_move_item = fake_bank_move_item  # type: ignore[method-assign]
            bot.client.get_character = lambda cid: dict(char)  # type: ignore[method-assign]

            # Case 1: Active Rootglass cooldown -> MUST NOT probe Bank or emit dungeon_key_not_found_in_bank
            bot.state.update(dungeon_cooldown_until={"rootglass": int(time.time()) + 36000})
            res_cd = bot._town_hub_routine(dict(char), "earth", proactive_trip=False)
            self.assertEqual(res_cd["status"], "ok")
            self.assertIn("bank", res_cd["tended"])
            self.assertNotIn("bank_key_withdraw", res_cd["tended"])
            self.assertEqual(bank_calls, [])
            events_cd = self._read_events(bot)
            self.assertFalse(any(e.get("event") == "dungeon_key_not_found_in_bank" for e in events_cd))

            # Case 2: Cooldown expired, Bank has no key -> probes Bank and emits dungeon_key_not_found_in_bank once
            bot.state.update(dungeon_cooldown_until={"rootglass": int(time.time()) - 10})
            res_exp = bot._town_hub_routine(dict(char), "earth", proactive_trip=False)
            self.assertEqual(res_exp["status"], "ok")
            self.assertEqual(len(bank_calls), 1)
            events_exp = self._read_events(bot)
            self.assertEqual(sum(1 for e in events_exp if e.get("event") == "dungeon_key_not_found_in_bank"), 1)

            # Case 3: Cooldown expired, Bank holds rootglass_burrow_key -> withdraws cleanly (V2.1c preserved)
            bank_items_ref[:] = [{"id": "rg-key-1", "definitionId": "rootglass_burrow_key", "quantity": 1}]
            res_wd = bot._town_hub_routine(dict(char), "earth", proactive_trip=False)
            self.assertEqual(res_wd["status"], "ok")
            self.assertIn("bank_key_withdraw", res_wd["tended"])
            self.assertEqual(withdraw_calls, [("rg-key-1", "withdraw", 1)])


class TestV33AltRotationAndCrossCharMarket(unittest.TestCase):
    """V3.3: LRU alt rotation (never permanently exclude Lv12+ alts) + cross-character Town Hub market maintenance."""

    def _make_bot(self, td: Path) -> DawnGlassBot:
        cfg = BotConfig()
        cfg.state_dir = td / "state"
        cfg.logs_dir = td / "logs"
        cfg.schedule.action_delay_min_s = 0.0
        cfg.schedule.action_delay_max_s = 0.0
        cfg.schedule.micro_pause_prob = 0.0
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda *a, **kw: None  # type: ignore[method-assign]
        return bot

    @staticmethod
    def _char(
        cid: str,
        name: str,
        *,
        level: int = 12,
        map_id: str = "LW-H0",
        pos: Optional[dict[str, int]] = None,
        inv: Optional[list[dict[str, Any]]] = None,
        gold: int = 100,
    ) -> dict[str, Any]:
        return {
            "id": cid,
            "name": name,
            "classId": "farstrider",
            "level": level,
            "xp": 0,
            "gold": gold,
            "hp": 175,
            "maxHp": 175,
            "energy": 1000,
            "currentMapId": map_id,
            "position": dict(pos) if isinstance(pos, dict) else {"x": 8, "y": 6},
            "inventory": list(inv) if inv is not None else [],
            "bagUpgrades": 0,
            "professions": [],
            "attributes": {"earth": 10},
            "derivedStats": {"maxHp": 175},
            "questProgress": [],
            "achievementProgress": [],
        }

    @staticmethod
    def _read_events(bot: DawnGlassBot) -> list[dict[str, Any]]:
        path = bot.config.logs_dir / "bot_events.jsonl"
        if not path.exists():
            return []
        return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]

    def test_v33_lv12_alts_rotate_lru_respect_quota_and_rate_limit(self) -> None:
        policy = EconomyPolicy()
        now = 1_798_708_000
        today = "2026-12-31"
        chars = [
            {"id": "main", "name": "HeroMain", "level": 30, "classId": "farstrider"},
            {"id": "moss", "name": "AltOne", "level": 12, "classId": "farstrider"},
            {"id": "amber", "name": "AltTwo", "level": 12, "classId": "farstrider"},
            {"id": "glass", "name": "AltThree", "level": 13, "classId": "farstrider"},
        ]
        acc = {
            "main_character_id": "main",
            "alt_character_ids": ["moss", "amber", "glass"],
            "last_alt_created_at": now - 10_000,  # created <24h ago (rate limited)
            "daily_sessions_by_char": {
                "2026-12-29": {"main": 25, "moss": 10},
                "2026-12-30": {"main": 29, "amber": 6},
                "2026-12-31": {"main": 22, "glass": 5},
            },
            "last_selected_char_id": "main",
        }
        # 1) Alt ratio = 5/27 = 18.5% < 30%; all alts >= 12 -> picks AltOne (oldest: 2026-12-29, 0 today)
        dec1 = alt_rules.select_character(chars, "main", acc, policy, now, today)
        self.assertEqual(dec1["action"], "alt")
        self.assertEqual(dec1["char"]["id"], "moss")
        self.assertEqual(dec1["reason"], "rotate_alt_lru")

        # 2) After AltOne gets 1 session today -> picks AltTwo (next oldest: 2026-12-30, 0 today)
        acc2 = json.loads(json.dumps(acc))
        acc2["daily_sessions_by_char"][today]["moss"] = 1
        acc2["last_selected_char_id"] = "moss"
        acc2["last_played_at_by_char"] = {"moss": now - 60}
        dec2 = alt_rules.select_character(chars, "main", acc2, policy, now, today)
        self.assertEqual(dec2["action"], "alt")
        self.assertEqual(dec2["char"]["id"], "amber")
        self.assertEqual(dec2["reason"], "rotate_alt_lru")

        # 3) Even if >=24h passed since last creation, while an existing alt has 0 sessions today,
        #    rotate the existing unplayed alt instead of creating a new alt!
        acc2_old_create = dict(acc2, last_alt_created_at=now - 200_000)
        dec3 = alt_rules.select_character(chars, "main", acc2_old_create, policy, now, today)
        self.assertEqual(dec3["action"], "alt")
        self.assertEqual(dec3["char"]["id"], "amber")
        self.assertEqual(dec3["reason"], "rotate_alt_lru")

        # 4) Once all existing alts played today AND >=24h passed AND len(chars) < 5 -> allowed to create 4th alt
        acc3 = json.loads(json.dumps(acc2_old_create))
        acc3["daily_sessions_by_char"][today]["amber"] = 1
        dec4 = alt_rules.select_character(chars, "main", acc3, policy, now, today)
        self.assertEqual(dec4["action"], "create_alt")
        self.assertEqual(dec4["name"], "AltFour")

        # 5) Once all existing alts played today BUT creation is still rate-limited (<24h) -> rotate LRU alt (moss vs amber)
        acc3_rl = dict(acc3, last_alt_created_at=now - 3600)
        acc3_rl["last_played_at_by_char"] = {"moss": now - 5000, "amber": now - 1000, "glass": now - 2000}
        dec5 = alt_rules.select_character(chars, "main", acc3_rl, policy, now, today)
        self.assertEqual(dec5["action"], "alt")
        self.assertEqual(dec5["char"]["id"], "moss")
        self.assertEqual(dec5["reason"], "rotate_alt_lru")

        # 6) Alt session quota >= 30% -> strictly returns Main
        acc_quota = json.loads(json.dumps(acc))
        acc_quota["daily_sessions_by_char"][today] = {"main": 14, "glass": 4, "moss": 1, "amber": 1}  # 6/20 = 0.30
        dec6 = alt_rules.select_character(chars, "main", acc_quota, policy, now, today)
        self.assertEqual(dec6["action"], "main")
        self.assertEqual(dec6["reason"], "alt_session_ratio_reached")

    def test_v33_backfill_last_played_from_per_char_state_files(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            chars = [
                {"id": "main", "name": "HeroMain", "level": 30, "classId": "farstrider"},
                {"id": "moss", "name": "AltOne", "level": 12, "classId": "farstrider"},
                {"id": "amber", "name": "AltTwo", "level": 12, "classId": "farstrider"},
            ]
            bot.chars_state_dir.mkdir(parents=True, exist_ok=True)
            (bot.chars_state_dir / "moss.json").write_text(json.dumps({"updated_at": "2026-12-29T15:02:15+00:00"}))
            (bot.chars_state_dir / "amber.json").write_text(json.dumps({"updated_at": "2026-12-30T09:17:22+00:00"}))
            bot.account_state.update(
                main_character_id="main",
                alt_character_ids=["moss", "amber"],
                last_alt_created_at=int(time.time()) - 3600,
                daily_sessions_by_char={},
            )
            bot.client.list_characters = lambda: list(chars)  # type: ignore[method-assign]
            chosen = bot.select_character_for_session(force=True)
            self.assertIsNotNone(chosen)
            self.assertEqual(chosen["id"], "moss")
            lp = bot.account_state.data.get("last_played_at_by_char") or {}
            self.assertGreater(int(lp.get("moss") or 0), 0)
            self.assertGreater(int(lp.get("amber") or 0), 0)

    def test_v33_cross_char_market_acks_sold_and_cancels_stale_lot(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            now = int(time.time())
            main_ch = self._char("main", "HeroMain", level=30, map_id="LW-H0", pos={"x": 8, "y": 6})
            moss_ch = self._char(
                "moss", "AltOne", level=12, map_id="MW-06", pos={"x": 13, "y": 12},
                inv=[{"id": f"i{k}", "definitionId": "oak_log", "quantity": 1, "equipped": False} for k in range(18)],
            )
            amber_ch = self._char(
                "amber", "AltTwo", level=12, map_id="LW-H0", pos={"x": 12, "y": 13},
                inv=[{"id": f"a{k}", "definitionId": "oak_log", "quantity": 1, "equipped": False} for k in range(16)],
            )
            bot.market_state.update(
                listing_meta={
                    "l-moss-scale": {
                        "char_id": "moss", "def_id": "prismatic_scale", "item_id": "item-ps",
                        "qty": 10, "total_price": 1106, "listed_at": now - int(47 * 3600), "reprice_count": 0,
                    },
                    "l-moss-ore": {
                        "char_id": "moss", "def_id": "iron_ore", "item_id": "item-ore",
                        "qty": 10, "total_price": 29, "listed_at": now - int(42 * 3600), "reprice_count": 0,
                    },
                    "l-amber-ore": {
                        "char_id": "amber", "def_id": "iron_ore", "item_id": "item-a-ore",
                        "qty": 10, "total_price": 24, "listed_at": now - int(25 * 3600), "reprice_count": 0,
                    },
                },
                sales_total_gold=2467,
                sales_history=[],
                sales_history_total=0,
                acked_market_event_ids=[],
            )
            acked: list[tuple[str, list[str]]] = []
            canceled: list[tuple[str, str]] = []
            price_lookup_cids: list[str] = []
            moss_events = [{"id": "l-moss-ore", "name": "Iron Ore", "status": "SOLD", "gold": 29, "quantity": 10}]
            moss_listings = [{
                "id": "l-moss-scale", "status": "ACTIVE", "quantity": 10, "totalPrice": 1106,
                "item": {"id": "item-ps", "definitionId": "prismatic_scale", "quantity": 10},
            }]
            amber_listings = [{
                "id": "l-amber-ore", "status": "ACTIVE", "quantity": 10, "totalPrice": 24,
                "item": {"id": "item-a-ore", "definitionId": "iron_ore", "quantity": 10},
            }]

            bot.client.list_characters = lambda: [main_ch, moss_ch, amber_ch]  # type: ignore[method-assign]
            bot.client.get_character = lambda cid: dict(moss_ch if cid == "moss" else amber_ch)  # type: ignore[method-assign]
            bot.client.market_events = lambda cid: list(moss_events) if cid == "moss" else []  # type: ignore[method-assign]

            def fake_ack(cid: str, ids: list[str]) -> dict[str, Any]:
                acked.append((cid, list(ids)))
                moss_events.clear()
                return {"ok": True}

            def fake_listings(cid: str) -> list[dict[str, Any]]:
                if cid == "moss":
                    return list(moss_listings)
                if cid == "amber":
                    return list(amber_listings)
                return []

            def fake_def(cid: str, def_id: str) -> dict[str, Any]:
                price_lookup_cids.append(cid)
                if def_id == "prismatic_scale":
                    return {"catalog": [{"definitionId": "prismatic_scale", "offers": [
                        {"quantity": 10, "totalPrice": 150, "unitPrice": 15, "listing": {"id": "other", "status": "ACTIVE", "quantity": 10, "totalPrice": 150}},
                    ]}], "equipment": []}
                return {"catalog": [{"definitionId": "iron_ore", "offers": [
                    {"quantity": 10, "totalPrice": 19, "unitPrice": 1.9, "listing": {"id": "other2", "status": "ACTIVE", "quantity": 10, "totalPrice": 19}},
                ]}], "equipment": []}

            def fake_prices(cid: str, def_id: str) -> dict[str, Any]:
                price_lookup_cids.append(cid)
                if def_id == "prismatic_scale":
                    return {"lowest": 15, "week": None, "month": None, "volume": 0}
                return {"lowest": 1.5, "week": 2.15, "month": 2.15, "volume": 400}

            def fake_cancel(cid: str, lid: str) -> dict[str, Any]:
                canceled.append((cid, lid))
                moss_listings[:] = [l for l in moss_listings if l["id"] != lid]
                return {"ok": True}

            bot.client.market_ack_events = fake_ack  # type: ignore[method-assign]
            bot.client.market_listings = fake_listings  # type: ignore[method-assign]
            bot.client.market_recoveries = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_definition = fake_def  # type: ignore[method-assign]
            bot.client.market_prices = fake_prices  # type: ignore[method-assign]
            bot.client.market_cancel_listing = fake_cancel  # type: ignore[method-assign]

            res = bot._sync_other_chars_market_maintenance(main_ch, force=True)
            self.assertTrue(res["ok"])
            self.assertEqual(res["events_acked"], 1)
            self.assertEqual(res["sales_gold"], 29)
            self.assertEqual(res["sales_recorded"], 1)
            self.assertEqual(res["canceled"], 1)
            self.assertEqual(acked, [("moss", ["l-moss-ore"])])
            self.assertEqual(canceled, [("moss", "l-moss-scale")])
            # Price lookups MUST use active_char ("main") standing at Market, never off-hub alt!
            self.assertTrue(all(cid == "main" for cid in price_lookup_cids))
            # sales_history has AltOne's 29g Iron Ore sale
            hist = bot.market_state.data.get("sales_history") or []
            self.assertEqual(len(hist), 1)
            self.assertEqual(hist[0]["total_gold"], 29)
            self.assertEqual(hist[0]["def_id"], "iron_ore")
            self.assertEqual(hist[0]["char_name"], "AltOne")
            self.assertEqual(bot.market_state.data.get("sales_total_gold"), 2496)
            # Dead listing_meta for sold Iron Ore pruned, AltTwo's active listing preserved
            meta_after = bot.market_state.data.get("listing_meta") or {}
            self.assertNotIn("l-moss-ore", meta_after)
            self.assertIn("l-amber-ore", meta_after)

            # Idempotent re-run: throttled unless forced, and even forced does 0 duplicate sales/cancels
            res_throttled = bot._sync_other_chars_market_maintenance(main_ch, force=False)
            self.assertEqual(res_throttled.get("reason"), "throttled")
            res_again = bot._sync_other_chars_market_maintenance(main_ch, force=True)
            self.assertEqual(res_again["events_acked"], 0)
            self.assertEqual(res_again["canceled"], 0)
            self.assertEqual(len(bot.market_state.data.get("sales_history") or []), 1)

    def test_v33_cross_char_market_too_far_defers_cleanly_and_triggers_town_hub(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            now = int(time.time())
            main_ch = self._char("main", "HeroMain", level=30, map_id="LW-H0", pos={"x": 8, "y": 6})
            moss_ch = self._char("moss", "AltOne", level=12, map_id="MW-06", pos={"x": 13, "y": 12}, gold=160)
            bot.market_state.update(
                listing_meta={
                    "l-moss-scale": {
                        "char_id": "moss", "def_id": "prismatic_scale", "item_id": "item-ps",
                        "qty": 10, "total_price": 1106, "listed_at": now - int(47 * 3600), "reprice_count": 0,
                    },
                },
            )
            bot.client.list_characters = lambda: [main_ch, moss_ch]  # type: ignore[method-assign]
            bot.client.get_character = lambda cid: dict(moss_ch)  # type: ignore[method-assign]
            bot.client.market_events = lambda cid: [{"id": "ev1", "name": "Iron Ore", "status": "SOLD", "gold": 29, "quantity": 10}]  # type: ignore[method-assign]

            def fail_too_far(*a: Any, **kw: Any) -> Any:
                raise ApiHttpError(422, "POST", "/v1/market/moss/events", '{"error":{"code":"MARKET_TOO_FAR"}}', code="MARKET_TOO_FAR")

            bot.client.market_ack_events = fail_too_far  # type: ignore[method-assign]
            bot.client.market_listings = lambda cid: [{"id": "l-moss-scale", "status": "ACTIVE", "quantity": 10, "totalPrice": 1106, "item": {"id": "item-ps", "definitionId": "prismatic_scale", "quantity": 10}}]  # type: ignore[method-assign]
            bot.client.market_recoveries = lambda cid: []  # type: ignore[method-assign]

            res = bot._sync_other_chars_market_maintenance(main_ch, force=True)
            self.assertTrue(res["ok"])
            self.assertEqual(res["events_acked"], 0)
            self.assertEqual(len(bot.market_state.data.get("sales_history") or []), 0)
            self.assertEqual(len(bot.market_state.data.get("acked_market_event_ids") or []), 0)
            self.assertIn("moss", bot._chars_needing_market_hub)
            # No WARN/ERROR spam on MARKET_TOO_FAR deferral
            evs = self._read_events(bot)
            self.assertFalse(any(e.get("level") in ("WARN", "ERROR") for e in evs))
            self.assertTrue(any(e.get("event") == "alt_market_maintenance_deferred" for e in evs))

            # When AltOne starts its session on MW-06 (gold 160 < 210), _maybe_town_hub MUST trigger Town Hub trip!
            bot._activate_character("moss", moss_ch)
            hub_called = {"n": 0}

            def fake_hub(ch: dict[str, Any], elem: str, proactive_trip: bool = False) -> dict[str, Any]:
                hub_called["n"] += 1
                return {"status": "ok", "tended": ["market"]}

            bot._town_hub_routine = fake_hub  # type: ignore[method-assign]
            out = bot._maybe_town_hub(moss_ch, "earth")
            self.assertIsNotNone(out)
            self.assertEqual(hub_called["n"], 1)

    def test_v33_cross_char_recoveries_selective_only_near_market_and_bag_safe(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            svc = bot.catalog.find_service("dawnglass-market", preferred_maps=["LW-H0"])
            self.assertIsNotNone(svc)
            mkt_approach = dict(svc[1]["approach"])
            main_ch = self._char("main", "HeroMain", level=30, map_id="LW-H0", pos=mkt_approach)
            # AltTwo standing right at Market with 18/20 bag (2 free == keep_free_slots=2)
            # Has 1 mergeable oak_log recovery (0 new bag slots!) + 1 new-slot illiquid recovery (must defer!)
            amber_near = self._char(
                "amber", "AltTwo", level=12, map_id="LW-H0", pos=mkt_approach,
                inv=[{"id": "inv-oak", "definitionId": "oak_log", "quantity": 5, "equipped": False}]
                + [{"id": f"inv-{i}", "definitionId": "iron_ore", "quantity": 1, "equipped": False} for i in range(17)],
            )
            # AltOne far away on MW-06 -> must NOT call claim_recovery remotely
            moss_far = self._char("moss", "AltOne", level=12, map_id="MW-06", pos={"x": 13, "y": 12})

            claimed: list[tuple[str, str]] = []
            bot.client.list_characters = lambda: [main_ch, amber_near, moss_far]  # type: ignore[method-assign]
            bot.client.get_character = lambda cid: dict(amber_near if cid == "amber" else moss_far)  # type: ignore[method-assign]
            bot.client.market_events = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_listings = lambda cid: []  # type: ignore[method-assign]

            def fake_recs(cid: str) -> list[dict[str, Any]]:
                if cid == "amber":
                    return [
                        {"id": "rec-merge", "item": {"definitionId": "oak_log", "quantity": 5}},
                        {"id": "rec-illiquid", "item": {"definitionId": "warm_resin", "quantity": 10}},
                    ]
                return [{"id": "rec-moss", "item": {"definitionId": "oak_log", "quantity": 5}}]

            bot.client.market_recoveries = fake_recs  # type: ignore[method-assign]
            bot.client.market_claim_recovery = lambda cid, rid: claimed.append((cid, rid)) or {"ok": True}  # type: ignore[method-assign]

            res = bot._sync_other_chars_market_maintenance(main_ch, force=True)
            self.assertEqual(claimed, [("amber", "rec-merge")])  # Only zero-slot merge claimed; reserve protected & moss skipped!
            self.assertEqual(res["recoveries"], 1)
            self.assertIn("moss", bot._chars_needing_market_hub)

    def test_v33_untracked_stale_listing_uses_created_at_fallback(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            old_iso = "2026-12-29T10:08:39.113Z"
            moss_ch = self._char("moss", "AltOne", level=12, map_id="LW-H0", inv=[])
            canceled: list[str] = []
            bot.client.market_definition = lambda cid, did: {"catalog": [], "equipment": []}  # type: ignore[method-assign]
            bot.client.market_prices = lambda cid, did: {"lowest": 15, "week": None, "month": None, "volume": 0}  # type: ignore[method-assign]
            bot.client.market_cancel_listing = lambda cid, lid: canceled.append(lid) or {"ok": True}  # type: ignore[method-assign]
            listings = [{
                "id": "untracked-stale-1", "status": "ACTIVE", "quantity": 10, "totalPrice": 1106,
                "createdAt": old_iso,
                "item": {"id": "item-u1", "definitionId": "prismatic_scale", "quantity": 10},
            }]
            ok = bot._maybe_cancel_overpriced_listing(moss_ch, "moss", listings, proactive_stale_only=True)
            self.assertTrue(ok)
            self.assertEqual(canceled, ["untracked-stale-1"])


class TestV39GatewayRetryStaleLotAndCharErrorClear(unittest.TestCase):
    """V3.9: Colyseus/battle-start 502/503/504 retry, stale >36h missing-price fallback, and per-char error clear."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()

    def _make_bot(self, td: Path) -> DawnGlassBot:
        sec = td / "account.json"
        sec.write_text(
            json.dumps({
                "email": "v39@example.com",
                "password": "TestPassword123!",
                "registration_status": "wallet_registered",
                "wallet_address": "0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A",
            }),
            encoding="utf-8",
        )
        os.chmod(sec, 0o600)
        cfg = BotConfig(
            secrets_path=sec,
            session_path=td / "session.json",
            state_dir=td / "state",
            logs_dir=td / "logs",
            chrome_profile_dir=td / "chrome",
        )
        cfg.schedule.active_start_hour = 0
        cfg.schedule.active_start_minute = 0
        cfg.schedule.active_end_hour = 24
        cfg.schedule.active_end_minute = 0
        cfg.schedule.idle_skip_probability = 0.0
        cfg.schedule.random_side_action_probability = 0.0
        cfg.schedule.min_action_delay_s = 0.0
        cfg.schedule.max_action_delay_s = 0.0
        cfg.schedule.min_combat_delay_s = 0.0
        cfg.schedule.max_combat_delay_s = 0.0
        cfg.combat.opportunistic_gather_enabled = False
        cfg.economy.town_hub_batch_enabled = False
        return DawnGlassBot(cfg)

    def _char(
        self,
        cid: str = "main-1",
        name: str = "HeroMain",
        *,
        level: int = 30,
        map_id: str = "AH-04",
        pos: Optional[dict[str, int]] = None,
        inv: Optional[list[dict[str, Any]]] = None,
    ) -> dict[str, Any]:
        return {
            "id": cid,
            "name": name,
            "level": level,
            "xp": 1000,
            "gold": 120,
            "hp": 295,
            "maxHp": 295,
            "derivedStats": {"maxHp": 295},
            "energy": 950,
            "currentMapId": map_id,
            "position": pos or {"x": 10, "y": 10},
            "attributes": {"earth": 100, "vitality": 30},
            "inventory": inv if inv is not None else [],
            "quests": [],
            "characterPoints": 0,
            "spellPoints": 0,
            "knownSpellIds": ["farstrider_fleet_arrow"],
            "spellRanks": {"farstrider_fleet_arrow": 5},
        }

    def _read_events(self, bot: DawnGlassBot) -> list[dict[str, Any]]:
        if not bot.logger.log_path.exists():
            return []
        return [
            json.loads(line)
            for line in bot.logger.log_path.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]

    def test_v39_colyseus_matchmake_retry_502_503_504_and_no_retry_4xx(self) -> None:
        from bot.colyseus import ColyseusMatchmakeHttpError, WorldChannelClient

        seat_ok = {"roomId": "r1", "processId": "p1", "sessionId": "s1"}

        # 1) 502 -> 200 succeeds on retry 1 with 10-20s backoff
        calls_1 = {"n": 0}
        sleeps_1: list[float] = []
        retries_1: list[tuple[int, int, int]] = []
        recovered_1: list[tuple[int, int, int]] = []

        def mm_502_then_ok(_path: str, _payload: dict[str, Any]) -> dict[str, Any]:
            calls_1["n"] += 1
            if calls_1["n"] == 1:
                raise ColyseusMatchmakeHttpError(502, "Bad gateway")
            return dict(seat_ok)

        wc1 = WorldChannelClient(
            "https://dawnglass.gg",
            "tok",
            "char-1",
            matchmake_fn=mm_502_then_ok,
            sleep_fn=sleeps_1.append,
            on_matchmake_retry=lambda att, mx, st, w, _b: retries_1.append((att, mx, st)),
            on_matchmake_recovered=lambda att, mx, st: recovered_1.append((att, mx, st)),
        )
        res1 = wc1._do_matchmake()
        self.assertEqual(res1["sessionId"], "s1")
        self.assertEqual(calls_1["n"], 2)
        self.assertEqual(len(sleeps_1), 1)
        self.assertGreaterEqual(sleeps_1[0], 10.0)
        self.assertLessEqual(sleeps_1[0], 20.0)
        self.assertEqual(retries_1, [(1, 2, 502)])
        self.assertEqual(recovered_1, [(1, 2, 502)])

        # 2) 503 -> 504 -> 200 succeeds on retry 2
        calls_2 = {"n": 0}
        sleeps_2: list[float] = []
        statuses_2 = [503, 504]

        def mm_503_504_ok(_path: str, _payload: dict[str, Any]) -> dict[str, Any]:
            idx = calls_2["n"]
            calls_2["n"] += 1
            if idx < len(statuses_2):
                raise ColyseusMatchmakeHttpError(statuses_2[idx], "Gateway timeout")
            return dict(seat_ok)

        wc2 = WorldChannelClient(
            "https://dawnglass.gg",
            "tok",
            "char-1",
            matchmake_fn=mm_503_504_ok,
            sleep_fn=sleeps_2.append,
        )
        res2 = wc2._do_matchmake()
        self.assertEqual(res2["roomId"], "r1")
        self.assertEqual(calls_2["n"], 3)
        self.assertEqual(len(sleeps_2), 2)
        for s in sleeps_2:
            self.assertGreaterEqual(s, 10.0)
            self.assertLessEqual(s, 20.0)

        # 3) 502 x 3 exhausts retries -> raises ColyseusMatchmakeHttpError (subclass of RuntimeError)
        calls_3 = {"n": 0}
        sleeps_3: list[float] = []

        def mm_always_502(_path: str, _payload: dict[str, Any]) -> dict[str, Any]:
            calls_3["n"] += 1
            raise ColyseusMatchmakeHttpError(502, "Origin overloaded")

        wc3 = WorldChannelClient(
            "https://dawnglass.gg",
            "tok",
            "char-1",
            matchmake_fn=mm_always_502,
            sleep_fn=sleeps_3.append,
        )
        with self.assertRaises(ColyseusMatchmakeHttpError) as ctx3:
            wc3._do_matchmake()
        self.assertEqual(ctx3.exception.status, 502)
        self.assertIsInstance(ctx3.exception, RuntimeError)
        self.assertEqual(calls_3["n"], 3)  # 1 initial + 2 retries, never infinite
        self.assertEqual(len(sleeps_3), 2)

        # 4) 422 / 401 -> NEVER retried
        calls_4 = {"n": 0}
        sleeps_4: list[float] = []

        def mm_422(_path: str, _payload: dict[str, Any]) -> dict[str, Any]:
            calls_4["n"] += 1
            raise ColyseusMatchmakeHttpError(422, "Invalid payload")

        wc4 = WorldChannelClient(
            "https://dawnglass.gg",
            "tok",
            "char-1",
            matchmake_fn=mm_422,
            sleep_fn=sleeps_4.append,
        )
        with self.assertRaises(ColyseusMatchmakeHttpError) as ctx4:
            wc4._do_matchmake()
        self.assertEqual(ctx4.exception.status, 422)
        self.assertEqual(calls_4["n"], 1)
        self.assertEqual(sleeps_4, [])

        # 5) Outside active hours (should_continue_fn=False) -> aborts immediately without sleeping
        calls_5 = {"n": 0}
        sleeps_5: list[float] = []
        wc5 = WorldChannelClient(
            "https://dawnglass.gg",
            "tok",
            "char-1",
            matchmake_fn=lambda _p, _pl: calls_5.__setitem__("n", calls_5["n"] + 1) or (_ for _ in ()).throw(
                ColyseusMatchmakeHttpError(502, "Bad gateway")
            ),
            sleep_fn=sleeps_5.append,
            should_continue_fn=lambda: False,
        )
        with self.assertRaises(ColyseusMatchmakeHttpError):
            wc5._do_matchmake()
        self.assertEqual(calls_5["n"], 1)
        self.assertEqual(sleeps_5, [])

    def test_v39_engage_encounter_start_battle_gateway_retry_and_idempotency(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            ch = self._char("main-1", "HeroMain", map_id="AH-08", pos={"x": 10, "y": 10})
            grp = {"id": "enc-1", "mapId": "AH-08", "position": {"x": 10, "y": 10}, "size": 2}
            bot.client._record_movement_cooldown = lambda cid, c: 0.0  # type: ignore[method-assign]
            bot.client.wait_movement_ready = lambda cid, extra_jitter_s=0.12: 0.0  # type: ignore[method-assign]
            bot.client.get_latest_encounter_group = lambda cid, mid, eid, snap=None: dict(grp)  # type: ignore[method-assign]
            bot.client.approach_and_interact = lambda *a, **kw: {"character": dict(ch)}  # type: ignore[method-assign]
            bot._run_battle_to_completion = lambda cid, pe, at, initial_battle=None: {  # type: ignore[method-assign]
                "phase": "COMPLETED", "winner": "player", "battleId": (initial_battle or {}).get("battleId", "b-ok"),
            }

            # 1) 502 -> 200 recovers cleanly with 0 consecutive_errors and 10-20s sleep
            calls1 = {"start": 0}
            sleeps1: list[float] = []
            bot._get_server_active_battle = lambda cid: None  # type: ignore[method-assign]

            def start_502_then_ok(cid: str, eid: Optional[str] = None) -> dict[str, Any]:
                calls1["start"] += 1
                if calls1["start"] == 1:
                    raise ApiHttpError(502, "POST", f"/v1/battles/{cid}/start", "Bad gateway")
                return {"battleId": "b-1", "phase": "ACTIVE"}

            bot.client.start_battle = start_502_then_ok  # type: ignore[method-assign]
            res1 = bot._engage_encounter_group(
                ch, grp, "earth", ch["attributes"], gateway_sleeper=sleeps1.append
            )
            self.assertEqual(res1.get("winner"), "player")
            self.assertEqual(calls1["start"], 2)
            self.assertEqual(len(sleeps1), 1)
            self.assertGreaterEqual(sleeps1[0], 10.0)
            self.assertLessEqual(sleeps1[0], 20.0)
            self.assertEqual(bot.state.data.get("consecutive_errors", 0), 0)

            # 2) 502 when server ALREADY created active battle -> reconciles existing battle, NEVER calls start_battle again!
            calls2 = {"start": 0, "reconcile": 0}
            sleeps2: list[float] = []
            bot.client.start_battle = lambda cid, eid=None: calls2.__setitem__("start", calls2["start"] + 1) or (_ for _ in ()).throw(  # type: ignore[method-assign]
                ApiHttpError(502, "POST", f"/v1/battles/{cid}/start", "Bad gateway after origin start")
            )
            bot._get_server_active_battle = lambda cid: {"battleId": "b-existing", "phase": "ACTIVE"}  # type: ignore[method-assign]
            bot._reconcile_active_battle = lambda cid, pe, at, **kw: calls2.__setitem__("reconcile", calls2["reconcile"] + 1) or {  # type: ignore[method-assign]
                "phase": "COMPLETED", "winner": "player", "battleId": "b-existing",
            }
            res2 = bot._engage_encounter_group(
                ch, grp, "earth", ch["attributes"], gateway_sleeper=sleeps2.append
            )
            self.assertEqual(res2.get("battleId"), "b-existing")
            self.assertEqual(calls2["start"], 1)  # Must NOT duplicate start_battle!
            self.assertEqual(calls2["reconcile"], 1)
            self.assertEqual(sleeps2, [])

            # 3) 502 x 3 exhausts retries -> raises ApiHttpError(502)
            calls3 = {"start": 0}
            sleeps3: list[float] = []
            bot._get_server_active_battle = lambda cid: None  # type: ignore[method-assign]
            bot.client.start_battle = lambda cid, eid=None: calls3.__setitem__("start", calls3["start"] + 1) or (_ for _ in ()).throw(  # type: ignore[method-assign]
                ApiHttpError(504, "POST", f"/v1/battles/{cid}/start", "Gateway timeout")
            )
            with self.assertRaises(ApiHttpError) as ctx3:
                bot._engage_encounter_group(
                    ch, grp, "earth", ch["attributes"], gateway_sleeper=sleeps3.append
                )
            self.assertEqual(ctx3.exception.status, 504)
            self.assertEqual(calls3["start"], 3)
            self.assertEqual(len(sleeps3), 2)

            # 4) 422 non-TOO_FAR/non-ENCOUNTER_REQUIRED -> 0 retries, raises immediately
            calls4 = {"start": 0}
            sleeps4: list[float] = []
            bot.client.start_battle = lambda cid, eid=None: calls4.__setitem__("start", calls4["start"] + 1) or (_ for _ in ()).throw(  # type: ignore[method-assign]
                ApiHttpError(422, "POST", f"/v1/battles/{cid}/start", '{"error":{"code":"INVALID_STATE"}}', code="INVALID_STATE")
            )
            with self.assertRaises(ApiHttpError) as ctx4:
                bot._engage_encounter_group(
                    ch, grp, "earth", ch["attributes"], gateway_sleeper=sleeps4.append
                )
            self.assertEqual(ctx4.exception.status, 422)
            self.assertEqual(calls4["start"], 1)
            self.assertEqual(sleeps4, [])

    def test_v39_stale_lot_over_36h_missing_market_data_and_low_volume_fallback(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            now = int(time.time())
            ch = self._char("main-1", "HeroMain", map_id="LW-H0", inv=[])
            canceled: list[str] = []
            bot.client.market_cancel_listing = lambda cid, lid: canceled.append(lid) or {"ok": True}  # type: ignore[method-assign]
            bot.client.market_definition = lambda cid, did: {"catalog": [], "equipment": []}  # type: ignore[method-assign]

            # 1) >36h, reprice_count==0, missing price/volume ({} / None) -> cancels with stale_no_market_data
            bot.market_state.update(
                listing_meta={
                    "lid-nodata": {
                        "char_id": "main-1", "def_id": "glasswing_charm", "item_id": "itm-1",
                        "qty": 1, "total_price": 270, "listed_at": now - 43 * 3600,
                        "reprice_count": 0, "card_slots": 2,
                    }
                },
                price_cache={},
                item_reprice_counts={},
            )
            bot.client.market_prices = lambda cid, did: {}  # type: ignore[method-assign]
            listings1 = [{"id": "lid-nodata", "status": "ACTIVE", "quantity": 1, "totalPrice": 270}]
            self.assertTrue(bot._maybe_cancel_overpriced_listing(ch, "main-1", listings1, proactive_stale_only=True))
            self.assertEqual(canceled, ["lid-nodata"])
            evs1 = [e for e in self._read_events(bot) if e.get("event") == "market_listing_canceled"]
            self.assertEqual(evs1[-1]["reason"], "stale_no_market_data")
            self.assertEqual(bot.market_state.data["listing_meta"]["lid-nodata"]["reprice_count"], 1)

            # 2) Guardrail: <36h lot with missing price/volume MUST NOT cancel
            canceled.clear()
            bot.market_state.update(
                listing_meta={
                    "lid-young": {
                        "char_id": "main-1", "def_id": "glasswing_charm", "item_id": "itm-2",
                        "qty": 1, "total_price": 270, "listed_at": now - 30 * 3600,
                        "reprice_count": 0, "card_slots": 2,
                    }
                },
                item_reprice_counts={},
            )
            self.assertFalse(bot._maybe_cancel_overpriced_listing(ch, "main-1", [{"id": "lid-young", "status": "ACTIVE", "totalPrice": 270}], proactive_stale_only=True))
            self.assertEqual(canceled, [])

            # 3) Guardrail: >36h lot with reprice_count > 0 MUST NOT cancel via stale_no_market_data fallback
            bot.market_state.update(
                listing_meta={
                    "lid-repriced": {
                        "char_id": "main-1", "def_id": "glasswing_charm", "item_id": "itm-3",
                        "qty": 1, "total_price": 270, "listed_at": now - 45 * 3600,
                        "reprice_count": 1, "card_slots": 2,
                    }
                },
                item_reprice_counts={"itm-3": 1},
            )
            self.assertFalse(bot._maybe_cancel_overpriced_listing(ch, "main-1", [{"id": "lid-repriced", "status": "ACTIVE", "totalPrice": 270}], proactive_stale_only=True))
            self.assertEqual(canceled, [])

            # 4) Live glasswing_charm case: >36h, reprice_count==0, vol=2 (<5), week=165, lowest=50, price=270 -> cancels with stale_low_volume_overpriced
            bot.market_state.update(
                listing_meta={
                    "lid-gwc": {
                        "char_id": "main-1", "def_id": "glasswing_charm", "item_id": "itm-gwc",
                        "qty": 1, "total_price": 270, "listed_at": now - 43 * 3600,
                        "reprice_count": 0, "card_slots": 2,
                    }
                },
                price_cache={},
                item_reprice_counts={},
            )
            bot.client.market_prices = lambda cid, did: {"lowest": 50, "week": 165, "month": 165, "volume": 2}  # type: ignore[method-assign]
            self.assertTrue(bot._maybe_cancel_overpriced_listing(ch, "main-1", [{"id": "lid-gwc", "status": "ACTIVE", "quantity": 1, "totalPrice": 270}], proactive_stale_only=True))
            self.assertEqual(canceled, ["lid-gwc"])
            evs4 = [e for e in self._read_events(bot) if e.get("event") == "market_listing_canceled"]
            self.assertEqual(evs4[-1]["reason"], "stale_low_volume_overpriced")

    def test_v39_main_char_stale_error_cleared_on_session_start_and_new_error_preserved(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            chars_dir = td_path / "state" / "characters"
            chars_dir.mkdir(parents=True, exist_ok=True)
            # Pre-seed Main with stale 502 error from earlier session & Alt-B with its own error
            main_path = chars_dir / "main-1.json"
            main_path.write_text(
                json.dumps({
                    "consecutive_errors": 1,
                    "last_error": "Colyseus matchmake HTTP 502: Bad gateway",
                    "last_error_at": "2026-12-31T13:15:23.997455+00:00",
                    "last_error_cleared_at": None,
                    "last_level": 30,
                }),
                encoding="utf-8",
            )
            alt_b_path = chars_dir / "alt-B.json"
            alt_b_path.write_text(
                json.dumps({
                    "consecutive_errors": 2,
                    "last_error": "Alt-B real error",
                    "last_error_at": "2026-12-31T13:20:00+00:00",
                    "last_level": 12,
                }),
                encoding="utf-8",
            )

            bot = self._make_bot(td_path)
            main_ch = self._char("main-1", "HeroMain", level=30, map_id="AH-04")
            bot.account_state.update(main_character_id="main-1", alt_character_ids=["alt-B"])
            bot.client.login = lambda prefer_browser=True: None  # type: ignore[method-assign]
            bot.client.list_characters = lambda: [main_ch]  # type: ignore[method-assign]
            bot.client.get_character = lambda cid: dict(main_ch)  # type: ignore[method-assign]
            bot.client.get_world = lambda cid: {"character": dict(main_ch), "adventureEntities": [], "encounters": []}  # type: ignore[method-assign]
            bot.client.get_battle = lambda cid: None  # type: ignore[method-assign]
            bot.client.get_achievements = lambda cid: []  # type: ignore[method-assign]
            bot._claim_ready_achievements = lambda cid, fc: []  # type: ignore[method-assign]
            bot._optimize_inventory_and_gold = lambda fc, pe: None  # type: ignore[method-assign]
            bot._maybe_town_hub = lambda fc, pe: None  # type: ignore[method-assign]
            bot.strategy.plan_attribute_allocation = lambda *a, **kw: (False, None)  # type: ignore[method-assign]
            # Even if cycle 1 returns idle (early return before end-of-cycle clear), session-start clear must reset Main's stale error!
            bot.strategy.plan_next_action = lambda *a, **kw: ActionPlan(kind="idle", target_map_id="AH-04", reason="test_idle")  # type: ignore[method-assign]

            res = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(res["status"], "idle")
            self.assertEqual(bot.state.data["consecutive_errors"], 0)
            self.assertIsNone(bot.state.data["last_error"])
            self.assertIsNone(bot.state.data["last_error_at"])
            self.assertIsNotNone(bot.state.data["last_error_cleared_at"])

            # Main's per-char state file is clean; Alt-B's state file is UNTOUCHED
            main_persisted = json.loads(main_path.read_text(encoding="utf-8"))
            self.assertEqual(main_persisted["consecutive_errors"], 0)
            self.assertIsNone(main_persisted["last_error"])
            self.assertIsNone(main_persisted["last_error_at"])
            self.assertIsNotNone(main_persisted["last_error_cleared_at"])
            alt_b_persisted = json.loads(alt_b_path.read_text(encoding="utf-8"))
            self.assertEqual(alt_b_persisted["consecutive_errors"], 2)
            self.assertEqual(alt_b_persisted["last_error"], "Alt-B real error")

            # A NEW error occurring inside the SAME session must NOT be wiped at start of cycle 2 (idle early return)
            bot.state.update(consecutive_errors=1, last_error="Fresh in-session error")
            bot._save_active_char_state()
            res2 = bot.run_single_cycle(allow_idle_skip=False)
            self.assertEqual(res2["status"], "idle")
            self.assertEqual(bot.state.data["consecutive_errors"], 1)
            self.assertEqual(bot.state.data["last_error"], "Fresh in-session error")
            main_persisted2 = json.loads(main_path.read_text(encoding="utf-8"))
            self.assertEqual(main_persisted2["consecutive_errors"], 1)
            self.assertEqual(main_persisted2["last_error"], "Fresh in-session error")


class TestV40StaleLotAltQuotaAndPack2Risk(unittest.TestCase):
    """V4.0: Stale >36h above-floor/bag-full/multi-lot cancel, projected alt quota, and pack-2 risk tightening."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.cfg = BotConfig()
        cls.engine = StrategyEngine(cls.catalog, cls.cfg.combat, cls.cfg.economy)

    def _make_bot(self, td: Path) -> DawnGlassBot:
        cfg = BotConfig(
            state_dir=td / "state",
            logs_dir=td / "logs",
            chrome_profile_dir=td / "chrome",
        )
        cfg.schedule.action_delay_min_s = 0.0
        cfg.schedule.action_delay_max_s = 0.0
        cfg.schedule.micro_pause_prob = 0.0
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda *a, **kw: None  # type: ignore[method-assign]
        return bot

    @staticmethod
    def _char(
        cid: str = "main-1",
        name: str = "HeroMain",
        *,
        level: int = 30,
        hp: int = 315,
        max_hp: int = 315,
        map_id: str = "LW-H0",
        inv: Optional[list[dict[str, Any]]] = None,
    ) -> dict[str, Any]:
        return {
            "id": cid,
            "name": name,
            "classId": "farstrider",
            "level": level,
            "xp": 1000,
            "gold": 120,
            "hp": hp,
            "maxHp": max_hp,
            "derivedStats": {"maxHp": max_hp},
            "energy": 950,
            "currentMapId": map_id,
            "position": {"x": 8, "y": 6},
            "attributes": {"earth": 109, "vitality": 36} if level >= 20 else {"air": 36, "vitality": 29},
            "inventory": list(inv) if inv is not None else [],
            "bagUpgrades": 0,
            "quests": [],
            "questProgress": [],
            "achievementProgress": [],
        }

    @staticmethod
    def _read_events(bot: DawnGlassBot) -> list[dict[str, Any]]:
        if not bot.logger.log_path.exists():
            return []
        return [
            json.loads(line)
            for line in bot.logger.log_path.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]

    def test_v40_stale_above_floor_bag_full_and_multi_lot_cleanup(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            now = int(time.time())
            canceled: list[tuple[str, str]] = []
            bot.client.market_cancel_listing = lambda cid, lid: canceled.append((cid, lid)) or {"ok": True}  # type: ignore[method-assign]

            def fake_def(_cid: str, def_id: str) -> dict[str, Any]:
                if def_id == "iron_ore":
                    return {
                        "catalog": [{"definitionId": "iron_ore", "offers": [
                            {"quantity": 10, "totalPrice": 10, "unitPrice": 1.0,
                             "listing": {"id": "other-ore", "status": "ACTIVE", "quantity": 10, "totalPrice": 10}},
                        ]}],
                        "equipment": [],
                    }
                if def_id == "capstalker_mantle":
                    return {
                        "catalog": [],
                        "equipment": [
                            {"id": "other-mantle", "status": "ACTIVE", "totalPrice": 50, "item": {"cardSlots": 1}},
                        ],
                    }
                return {"catalog": [], "equipment": []}

            def fake_prices(_cid: str, def_id: str) -> dict[str, Any]:
                if def_id == "iron_ore":
                    return {"lowest": 1.0, "week": 2.0, "month": 2.0, "volume": 400}
                if def_id == "capstalker_mantle":
                    return {"lowest": 50, "week": 110, "month": 110, "volume": 5}
                return {"lowest": 14.6, "week": 25.6, "month": 25.6, "volume": 0}

            bot.client.market_definition = fake_def  # type: ignore[method-assign]
            bot.client.market_prices = fake_prices  # type: ignore[method-assign]

            # 1) iron_ore 24g / floor 10g / vol 400 / age 45h -> cancels with reason stale_above_floor even when proactive_stale_only=True
            # (Pin ratio=2.0 for this legacy V4.0 boundary check where l-ore-15 is 1.5x floor; V4.1 default 1.0 is tested in TestV41)
            bot.config.economy.market_stale_above_floor_ratio = 2.0
            ch_empty = self._char("alt-1", "AltTwo", level=14, inv=[])
            bot.market_state.update(
                listing_meta={
                    "l-ore-24": {"char_id": "alt-1", "def_id": "iron_ore", "item_id": "i1", "qty": 10, "total_price": 24, "listed_at": now - 45 * 3600, "reprice_count": 0},
                    "l-ore-15": {"char_id": "alt-1", "def_id": "iron_ore", "item_id": "i2", "qty": 10, "total_price": 15, "listed_at": now - 45 * 3600, "reprice_count": 0},
                    "l-ore-young": {"char_id": "alt-1", "def_id": "iron_ore", "item_id": "i3", "qty": 10, "total_price": 24, "listed_at": now - 30 * 3600, "reprice_count": 0},
                },
                item_reprice_counts={},
                price_cache={},
            )
            listings_1 = [
                {"id": "l-ore-24", "status": "ACTIVE", "quantity": 10, "totalPrice": 24},
                {"id": "l-ore-15", "status": "ACTIVE", "quantity": 10, "totalPrice": 15},
                {"id": "l-ore-young", "status": "ACTIVE", "quantity": 10, "totalPrice": 24},
            ]
            ok1 = bot._maybe_cancel_overpriced_listing(ch_empty, "alt-1", listings_1, proactive_stale_only=True)
            self.assertTrue(ok1)
            self.assertEqual(canceled, [("alt-1", "l-ore-24")])
            evs1 = [e for e in self._read_events(bot) if e.get("event") == "market_listing_canceled"]
            self.assertEqual(evs1[-1]["reason"], "stale_above_floor")

            # 2) Bag full (20/20) MUST still allow stale >36h multi-lot cleanup (4 ALT lots in one pass + 2 Main lots)
            canceled.clear()
            full_inv_20 = [{"id": f"b-{k}", "definitionId": "oak_log", "quantity": 1, "equipped": False} for k in range(20)]
            alt_full = self._char("33333333", "AltTwo", level=14, inv=full_inv_20)
            main_full = self._char("11111111", "HeroMain", level=30, inv=full_inv_20)
            bot.market_state.update(
                listing_meta={
                    "alt-br": {"char_id": "33333333", "def_id": "binding_root", "item_id": "a1", "qty": 10, "total_price": 236, "listed_at": now - 47 * 3600, "reprice_count": 0},
                    "alt-cm": {"char_id": "33333333", "def_id": "capstalker_mantle", "item_id": "a2", "qty": 1, "total_price": 145, "listed_at": now - 46 * 3600, "reprice_count": 0, "card_slots": 1},
                    "alt-io1": {"char_id": "33333333", "def_id": "iron_ore", "item_id": "a3", "qty": 10, "total_price": 24, "listed_at": now - 46 * 3600, "reprice_count": 0},
                    "alt-io2": {"char_id": "33333333", "def_id": "iron_ore", "item_id": "a4", "qty": 10, "total_price": 24, "listed_at": now - 46 * 3600, "reprice_count": 0},
                    "main-io1": {"char_id": "11111111", "def_id": "iron_ore", "item_id": "m1", "qty": 10, "total_price": 22, "listed_at": now - 37 * 3600, "reprice_count": 0},
                    "main-io2": {"char_id": "11111111", "def_id": "iron_ore", "item_id": "m2", "qty": 10, "total_price": 22, "listed_at": now - 37 * 3600, "reprice_count": 0},
                },
                item_reprice_counts={},
                price_cache={},
            )
            alt_listings = [
                {"id": "alt-br", "status": "ACTIVE", "quantity": 10, "totalPrice": 236},
                {"id": "alt-cm", "status": "ACTIVE", "quantity": 1, "totalPrice": 145, "item": {"cardSlots": 1}},
                {"id": "alt-io1", "status": "ACTIVE", "quantity": 10, "totalPrice": 24},
                {"id": "alt-io2", "status": "ACTIVE", "quantity": 10, "totalPrice": 24},
            ]
            main_listings = [
                {"id": "main-io1", "status": "ACTIVE", "quantity": 10, "totalPrice": 22},
                {"id": "main-io2", "status": "ACTIVE", "quantity": 10, "totalPrice": 22},
            ]
            self.assertTrue(bot._maybe_cancel_overpriced_listing(alt_full, "33333333", alt_listings, proactive_stale_only=True))
            self.assertEqual(bot._last_canceled_count, 4)
            self.assertTrue(bot._maybe_cancel_overpriced_listing(main_full, "11111111", main_listings, proactive_stale_only=True))
            self.assertEqual(bot._last_canceled_count, 2)
            self.assertEqual(
                [lid for _, lid in canceled],
                ["alt-br", "alt-cm", "alt-io1", "alt-io2", "main-io1", "main-io2"],
            )

            # 2b) Live binding_root edge case: vol=0 with historical week=25.6 and shared-stack item_reprice_counts=1 (< max 2)
            canceled.clear()
            bot.market_state.update(
                listing_meta={
                    "alt-br-2": {"char_id": "33333333", "def_id": "binding_root", "item_id": "shared-stack-1", "qty": 10, "total_price": 236, "listed_at": now - 47 * 3600, "reprice_count": 0},
                },
                item_reprice_counts={"shared-stack-1": 1},
                price_cache={"binding_root": {"volume": 0, "week": 25.6}},
            )
            self.assertTrue(
                bot._maybe_cancel_overpriced_listing(
                    alt_full, "33333333", [{"id": "alt-br-2", "status": "ACTIVE", "quantity": 10, "totalPrice": 236}], proactive_stale_only=True
                )
            )
            self.assertEqual(canceled, [("33333333", "alt-br-2")])
            evs2b = [e for e in self._read_events(bot) if e.get("event") == "market_listing_canceled"]
            self.assertEqual(evs2b[-1]["reason"], "stale_zero_volume")

            # 3) Backoff stop after 2 consecutive cancel failures (no burst spam)
            fail_calls = {"n": 0}
            def fail_cancel(cid: str, lid: str) -> dict[str, Any]:
                fail_calls["n"] += 1
                raise ApiHttpError(500, "DELETE", f"/v1/market/{cid}/{lid}", "Server error")
            bot.client.market_cancel_listing = fail_cancel  # type: ignore[method-assign]
            bot.market_state.update(
                listing_meta={
                    f"f-{i}": {"char_id": "33333333", "def_id": "iron_ore", "item_id": f"fi-{i}", "qty": 10, "total_price": 24, "listed_at": now - 46 * 3600, "reprice_count": 0}
                    for i in range(4)
                },
                item_reprice_counts={},
            )
            f_listings = [{"id": f"f-{i}", "status": "ACTIVE", "quantity": 10, "totalPrice": 24} for i in range(4)]
            self.assertFalse(bot._maybe_cancel_overpriced_listing(alt_full, "33333333", f_listings, proactive_stale_only=True))
            self.assertEqual(fail_calls["n"], 2)

    def test_v40_alt_quota_uses_projected_ratio_never_exceeds_30pct(self) -> None:
        policy = EconomyPolicy(alt_session_ratio=0.30)
        now = 1_798_782_000
        today = "2027-01-01"
        chars = [
            {"id": "main", "name": "HeroMain", "level": 30, "classId": "farstrider"},
            {"id": "alt1", "name": "AltOne", "level": 15, "classId": "farstrider"},
            {"id": "alt2", "name": "AltTwo", "level": 14, "classId": "farstrider"},
            {"id": "alt3", "name": "AltThree", "level": 13, "classId": "farstrider"},
        ]
        base_acc = {
            "main_character_id": "main",
            "alt_character_ids": ["alt1", "alt2", "alt3"],
            "last_alt_created_at": now - 3600,
        }

        # 4/12 (33.3%) -> Main
        acc_4_12 = dict(base_acc, daily_sessions_by_char={today: {"main": 8, "alt1": 1, "alt2": 1, "alt3": 2}})
        d1 = alt_rules.select_character(chars, "main", acc_4_12, policy, now, today)
        self.assertEqual(d1["action"], "main")
        self.assertEqual(d1["reason"], "alt_session_ratio_reached")

        # 3/11 (27.3%, projected 4/12=33.3% > 30%) -> Main (the exact bug that caused 33.3%!)
        acc_3_11 = dict(base_acc, daily_sessions_by_char={today: {"main": 8, "alt1": 1, "alt2": 1, "alt3": 1}})
        d2 = alt_rules.select_character(chars, "main", acc_3_11, policy, now, today)
        self.assertEqual(d2["action"], "main")
        self.assertEqual(d2["reason"], "alt_session_ratio_reached")

        # 1/4 (25.0%, projected 2/5=40.0% > 30%) -> Main (the exact bug that caused 40% at 08:22!)
        acc_1_4 = dict(base_acc, daily_sessions_by_char={today: {"main": 3, "alt1": 1}})
        d3 = alt_rules.select_character(chars, "main", acc_1_4, policy, now, today)
        self.assertEqual(d3["action"], "main")
        self.assertEqual(d3["reason"], "alt_session_ratio_reached")

        # 2/10 (20.0%, projected 3/11=27.3% <= 30%) -> Alt allowed
        acc_2_10 = dict(base_acc, daily_sessions_by_char={today: {"main": 8, "alt1": 1, "alt2": 1}})
        d4 = alt_rules.select_character(chars, "main", acc_2_10, policy, now, today)
        self.assertEqual(d4["action"], "alt")
        self.assertEqual(d4["char"]["id"], "alt3")

        # 2/9 (22.2%, projected 3/10=30.0% <= 30%) -> Alt allowed on exact boundary
        acc_2_9 = dict(base_acc, daily_sessions_by_char={today: {"main": 7, "alt1": 1, "alt2": 1}})
        d5 = alt_rules.select_character(chars, "main", acc_2_9, policy, now, today)
        self.assertEqual(d5["action"], "alt")

        # 0/0 -> preserves existing rule (allows alt when max_ratio > 0; main when max_ratio == 0)
        d0_allow = alt_rules.select_character(chars, "main", dict(base_acc, daily_sessions_by_char={}), policy, now, today)
        self.assertEqual(d0_allow["action"], "alt")
        d0_block = alt_rules.select_character(chars, "main", dict(base_acc, daily_sessions_by_char={}), EconomyPolicy(alt_session_ratio=0.0), now, today)
        self.assertEqual(d0_block["action"], "main")

        # Starting from 4/12, next 4 sessions MUST be Main (4/13..4/16), then 5th session allows Alt (5/17=29.4%)
        sim_daily = {"main": 8, "alt1": 1, "alt2": 1, "alt3": 2}
        actions: list[str] = []
        for _ in range(5):
            dec = alt_rules.select_character(chars, "main", dict(base_acc, daily_sessions_by_char={today: dict(sim_daily)}), policy, now, today)
            actions.append(dec["action"])
            picked_id = dec["char"]["id"]
            sim_daily[picked_id] = sim_daily.get(picked_id, 0) + 1
        self.assertEqual(actions, ["main", "main", "main", "main", "alt"])
        total_sim = sum(sim_daily.values())
        alt_sim = total_sim - sim_daily["main"]
        self.assertLessEqual(alt_sim / total_sim, 0.30 + 1e-9)

    def test_v40_pack2_risk_tightening_preserves_solo_and_v32_quest_packs_and_gates_roaming(self) -> None:
        now_ms = 1_000_000
        def _grp(gid: str, mid: str, enemies: list[str]) -> dict[str, Any]:
            return {
                "id": gid, "mapId": mid, "encounterType": enemies[0],
                "enemyEncounterTypes": list(enemies), "size": len(enemies),
                "position": {"x": 10, "y": 10}, "respawnAt": 0,
            }

        # 1) All 4 lost pack-2 scenarios + prompt target pack-2s MUST be blocked
        self.assertFalse(self.engine.is_encounter_group_safe(_grp("pb11-2", "PB-11", ["hushhorn_grazer", "hushhorn_grazer"]), 30, now_ms=now_ms, primary_element="earth", player_max_hp=315))
        self.assertFalse(self.engine.is_encounter_group_safe(_grp("pb11-2b", "PB-11", ["hushhorn_grazer", "hushhorn_grazer"]), 30, now_ms=now_ms, primary_element=None, player_max_hp=315))
        self.assertFalse(self.engine.is_encounter_group_safe(_grp("pb11-1", "PB-11", ["hushhorn_grazer", "pale_witness"]), 30, now_ms=now_ms, primary_element="earth", player_max_hp=317))
        self.assertFalse(self.engine.is_encounter_group_safe(_grp("mw06-2a", "MW-06", ["old_wickroot", "old_wickroot"]), 14, now_ms=now_ms, primary_element="air", player_max_hp=211))
        self.assertFalse(self.engine.is_encounter_group_safe(_grp("mw06-2b", "MW-06", ["old_wickroot", "glasswing_crasher"]), 14, now_ms=now_ms, primary_element="air", player_max_hp=211))
        self.assertFalse(self.engine.is_encounter_group_safe(_grp("ah07-2a", "AH-07", ["amber_spitter", "amber_spitter"]), 14, now_ms=now_ms, primary_element="air", player_max_hp=211))
        self.assertFalse(self.engine.is_encounter_group_safe(_grp("ah07-2b", "AH-07", ["amber_spitter", "sapcaller"]), 14, now_ms=now_ms, primary_element="air", player_max_hp=211))
        self.assertFalse(self.engine.is_encounter_group_safe(_grp("ah07-1", "AH-07", ["sapcaller", "amber_spitter"]), 13, now_ms=now_ms, primary_element="air", player_max_hp=189))

        # 2) Solo packs (size=1) MUST remain safe
        self.assertTrue(self.engine.is_encounter_group_safe(_grp("pb11-solo", "PB-11", ["hushhorn_grazer"]), 30, now_ms=now_ms, primary_element="earth", player_max_hp=315))
        self.assertTrue(self.engine.is_encounter_group_safe(_grp("mw06-solo", "MW-06", ["glasswing_crasher"]), 14, now_ms=now_ms, primary_element="air", player_max_hp=211))
        self.assertTrue(self.engine.is_encounter_group_safe(_grp("ah07-solo", "AH-07", ["amber_spitter"]), 14, now_ms=now_ms, primary_element="air", player_max_hp=211))
        self.assertTrue(self.engine.is_encounter_group_safe(_grp("ah04-solo", "AH-04", ["sapcaller"]), 14, now_ms=now_ms, primary_element="air", player_max_hp=211))

        # 3) V3.2 safe Amberhollow quest packs MUST remain safe at Main Lv29/30
        self.assertTrue(self.engine.is_encounter_group_safe(_grp("ah08-q", "AH-08", ["barkmaw_stalker", "barkmaw_howler", "barkmaw_stalker"]), 29, now_ms=now_ms, primary_element="earth", player_max_hp=297, player_hp=297))
        self.assertTrue(self.engine.is_encounter_group_safe(_grp("ah18-q", "AH-18", ["sapcaller", "barkmaw_howler", "sapcaller"]), 29, now_ms=now_ms, primary_element="earth", player_max_hp=297, player_hp=297))
        self.assertTrue(self.engine.is_encounter_group_safe(_grp("ah12-q", "AH-12", ["barkmaw_pup", "amber_spitter", "barkmaw_pup", "amber_spitter"]), 29, now_ms=now_ms, primary_element="earth", player_max_hp=297, player_hp=297))
        self.assertTrue(self.engine.is_encounter_group_safe(_grp("ah11-q", "AH-11", ["resin_warden", "barkmaw_howler"]), 29, now_ms=now_ms, primary_element="earth", player_max_hp=297, player_hp=297))

        # 4) Roaming engage gate: if pushed group mutated to an unsafe pack-2, _engage_encounter_group aborts before approach/start_battle!
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            ch_main = self._char("main-1", "HeroMain", level=30, hp=315, max_hp=315, map_id="PB-11")
            safe_initial = _grp("roaming-hushhorn_grazer-pb-11-2", "PB-11", ["hushhorn_grazer"])
            mutated_unsafe = _grp("roaming-hushhorn_grazer-pb-11-2", "PB-11", ["hushhorn_grazer", "hushhorn_grazer"])
            calls = {"approach": 0, "start": 0}
            bot.client._record_movement_cooldown = lambda cid, c: 0.0  # type: ignore[method-assign]
            bot.client.wait_movement_ready = lambda cid, extra_jitter_s=0.12: 0.0  # type: ignore[method-assign]
            bot.client.get_latest_encounter_group = lambda cid, mid, eid, snap=None: dict(mutated_unsafe)  # type: ignore[method-assign]
            bot.client.approach_and_interact = lambda *a, **kw: calls.__setitem__("approach", calls["approach"] + 1) or {"character": dict(ch_main)}  # type: ignore[method-assign]
            bot.client.start_battle = lambda *a, **kw: calls.__setitem__("start", calls["start"] + 1) or {"battleId": "bad"}  # type: ignore[method-assign]

            res = bot._engage_encounter_group(ch_main, safe_initial, "earth", ch_main["attributes"])
            self.assertEqual(res.get("status"), "encounter_unsafe")
            self.assertEqual(calls["approach"], 0)
            self.assertEqual(calls["start"], 0)
            evs = [e for e in self._read_events(bot) if e.get("event") == "encounter_became_unsafe_before_start"]
            self.assertEqual(len(evs), 1)


class TestV41StaleLotAndPaleBoughsRisk(unittest.TestCase):
    """V4.1: Stale >36h floor-ratio/no-floor cancel + meta cleanup, PB-10/PB-11 zero-death gate, family blacklist, roaming entry guards."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.catalog = GameCatalog.load()
        cls.cfg = BotConfig()
        cls.engine = StrategyEngine(cls.catalog, cls.cfg.combat, cls.cfg.economy)

    def _make_bot(self, td: Path) -> DawnGlassBot:
        cfg = BotConfig(
            state_dir=td / "state",
            logs_dir=td / "logs",
            chrome_profile_dir=td / "chrome",
        )
        cfg.schedule.action_delay_min_s = 0.0
        cfg.schedule.action_delay_max_s = 0.0
        cfg.schedule.micro_pause_prob = 0.0
        bot = DawnGlassBot(cfg)
        bot.scheduler.sleep_human = lambda *a, **kw: None  # type: ignore[method-assign]
        return bot

    @staticmethod
    def _char(
        cid: str = "main-1",
        name: str = "HeroMain",
        *,
        level: int = 30,
        hp: int = 347,
        max_hp: int = 347,
        map_id: str = "LW-H0",
        inv: Optional[list[dict[str, Any]]] = None,
    ) -> dict[str, Any]:
        return {
            "id": cid,
            "name": name,
            "classId": "farstrider",
            "level": level,
            "xp": 26000,
            "gold": 120,
            "hp": hp,
            "maxHp": max_hp,
            "derivedStats": {"maxHp": max_hp},
            "energy": 850,
            "currentMapId": map_id,
            "position": {"x": 8, "y": 6},
            "attributes": {"earth": 109, "vitality": 36} if level >= 20 else {"air": 36, "vitality": 29},
            "inventory": list(inv) if inv is not None else [],
            "bagUpgrades": 0,
            "quests": [],
            "questProgress": [],
            "achievementProgress": [],
        }

    @staticmethod
    def _read_events(bot: DawnGlassBot) -> list[dict[str, Any]]:
        if not bot.logger.log_path.exists():
            return []
        return [
            json.loads(line)
            for line in bot.logger.log_path.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]

    def test_v41_stale_lot_floor_ratio_and_no_floor_cleanup(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            now = int(time.time())
            canceled: list[tuple[str, str]] = []
            bot.client.market_cancel_listing = lambda cid, lid: canceled.append((cid, lid)) or {"ok": True}  # type: ignore[method-assign]

            def fake_def(_cid: str, def_id: str) -> dict[str, Any]:
                if def_id == "iron_ore":
                    return {
                        "catalog": [{"definitionId": "iron_ore", "offers": [
                            {"quantity": 10, "totalPrice": 19, "unitPrice": 1.9,
                             "listing": {"id": "other-ore", "status": "ACTIVE", "quantity": 10, "totalPrice": 19}},
                        ]}],
                        "equipment": [],
                    }
                # capstalker_mantle: no competing cardSlots=1 listing -> floor == 0
                return {"catalog": [], "equipment": []}

            def fake_prices(_cid: str, def_id: str) -> dict[str, Any]:
                if def_id == "iron_ore":
                    return {"lowest": 1.9, "week": 1.89, "month": 1.89, "volume": 2671}
                if def_id == "capstalker_mantle":
                    return {"lowest": 110, "week": 138.6, "month": 138.6, "volume": 4}
                return {}

            bot.client.market_definition = fake_def  # type: ignore[method-assign]
            bot.client.market_prices = fake_prices  # type: ignore[method-assign]

            # 1) iron_ore 20g/floor 19/39h -> cancel; 24g/floor 19/49h -> cancel; 12g/floor 19/39h -> KEEP; 24g/30h (<36h) -> KEEP
            ch_main = self._char("11111111", "HeroMain", level=30, inv=[])
            bot.market_state.update(
                listing_meta={
                    "ore-20": {"char_id": "11111111", "def_id": "iron_ore", "item_id": "m1", "qty": 10, "total_price": 20, "listed_at": now - 39 * 3600, "reprice_count": 0},
                    "ore-24": {"char_id": "11111111", "def_id": "iron_ore", "item_id": "m2", "qty": 10, "total_price": 24, "listed_at": now - 49 * 3600, "reprice_count": 0},
                    "ore-12": {"char_id": "11111111", "def_id": "iron_ore", "item_id": "m3", "qty": 10, "total_price": 12, "listed_at": now - 39 * 3600, "reprice_count": 0},
                    "ore-young": {"char_id": "11111111", "def_id": "iron_ore", "item_id": "m4", "qty": 10, "total_price": 24, "listed_at": now - 30 * 3600, "reprice_count": 0},
                },
                item_reprice_counts={},
                price_cache={},
            )
            listings_ore = [
                {"id": "ore-20", "status": "ACTIVE", "quantity": 10, "totalPrice": 20},
                {"id": "ore-24", "status": "ACTIVE", "quantity": 10, "totalPrice": 24},
                {"id": "ore-12", "status": "ACTIVE", "quantity": 10, "totalPrice": 12},
                {"id": "ore-young", "status": "ACTIVE", "quantity": 10, "totalPrice": 24},
            ]
            self.assertTrue(bot._maybe_cancel_overpriced_listing(ch_main, "11111111", listings_ore, proactive_stale_only=True))
            self.assertEqual([lid for _, lid in canceled], ["ore-20", "ore-24"])
            evs = [e for e in self._read_events(bot) if e.get("event") == "market_listing_canceled"]
            self.assertEqual([e["reason"] for e in evs[-2:]], ["stale_above_floor", "stale_above_floor"])

            # 2) capstalker_mantle 145g / floor 0 / age 48h / reprice_count=0 (no price_cache) -> cancels with stale_no_market_data
            canceled.clear()
            ch_alt = self._char("33333333", "AltTwo", level=14, inv=[])
            bot.market_state.update(
                listing_meta={
                    "cm-145": {"char_id": "33333333", "def_id": "capstalker_mantle", "item_id": "cm-rare-1", "qty": 1, "total_price": 145, "listed_at": now - 48 * 3600, "reprice_count": 0, "card_slots": 1},
                    "cm-young": {"char_id": "33333333", "def_id": "capstalker_mantle", "item_id": "cm-rare-2", "qty": 1, "total_price": 145, "listed_at": now - 24 * 3600, "reprice_count": 0, "card_slots": 1},
                },
                item_reprice_counts={},
                price_cache={},
            )
            listings_cm = [
                {"id": "cm-145", "status": "ACTIVE", "quantity": 1, "totalPrice": 145, "item": {"cardSlots": 1}},
                {"id": "cm-young", "status": "ACTIVE", "quantity": 1, "totalPrice": 145, "item": {"cardSlots": 1}},
            ]
            self.assertTrue(bot._maybe_cancel_overpriced_listing(ch_alt, "33333333", listings_cm, proactive_stale_only=True))
            self.assertEqual(canceled, [("33333333", "cm-145")])
            evs2 = [e for e in self._read_events(bot) if e.get("event") == "market_listing_canceled"]
            self.assertEqual(evs2[-1]["reason"], "stale_no_market_data")
            # Rare equipment protection remains intact (never auto-dismantled)
            from bot.strategy import is_protected_dismantle_rarity
            self.assertTrue(is_protected_dismantle_rarity("rare"))

            # 3) _sync_other_chars_market_maintenance immediately prunes canceled listing_meta entries
            canceled.clear()
            bot.market_state.update(
                listing_meta={
                    "alt-cm": {"char_id": "33333333", "def_id": "capstalker_mantle", "item_id": "a-cm", "qty": 1, "total_price": 145, "listed_at": now - 48 * 3600, "reprice_count": 0, "card_slots": 1},
                    "alt-io1": {"char_id": "33333333", "def_id": "iron_ore", "item_id": "a-io1", "qty": 10, "total_price": 24, "listed_at": now - 49 * 3600, "reprice_count": 0},
                    "alt-io2": {"char_id": "33333333", "def_id": "iron_ore", "item_id": "a-io2", "qty": 10, "total_price": 24, "listed_at": now - 48 * 3600, "reprice_count": 0},
                },
                item_reprice_counts={},
                price_cache={},
                last_other_chars_market_sync_at=0,
            )
            bot.client.list_characters = lambda: [  # type: ignore[method-assign]
                {"id": "11111111", "name": "HeroMain", "currentMapId": "LW-H0", "position": {"x": 8, "y": 6}},
                {"id": "33333333", "name": "AltTwo", "currentMapId": "AH-07", "position": {"x": 10, "y": 10}},
            ]
            bot.client.market_events = lambda cid: []  # type: ignore[method-assign]
            bot.client.market_recoveries = lambda cid: []  # type: ignore[method-assign]
            bot.client.get_character = lambda cid: ch_alt  # type: ignore[method-assign]
            bot.client.market_listings = lambda cid: [  # type: ignore[method-assign]
                {"id": "alt-cm", "status": "ACTIVE", "quantity": 1, "totalPrice": 145, "item": {"definitionId": "capstalker_mantle", "cardSlots": 1}},
                {"id": "alt-io1", "status": "ACTIVE", "quantity": 10, "totalPrice": 24, "item": {"definitionId": "iron_ore"}},
                {"id": "alt-io2", "status": "ACTIVE", "quantity": 10, "totalPrice": 24, "item": {"definitionId": "iron_ore"}},
            ]
            sync_res = bot._sync_other_chars_market_maintenance(ch_main)
            self.assertEqual(sync_res["canceled"], 3)
            self.assertEqual(bot.market_state.data.get("listing_meta"), {})

    def test_v41_pb10_pb11_zero_death_gate_preserves_solo_and_v32_quest_packs(self) -> None:
        now_ms = 1_000_000
        def _grp(gid: str, mid: str, enemies: list[str]) -> dict[str, Any]:
            return {
                "id": gid, "mapId": mid, "encounterType": enemies[0],
                "enemyEncounterTypes": list(enemies), "size": len(enemies),
                "position": {"x": 10, "y": 10}, "respawnAt": 0,
            }

        # 1) Exact PB-10 & PB-11 loss packs MUST be blocked at Lv30 across maxHp=315, 347, AND 400!
        for mhp in (315, 347, 400):
            self.assertFalse(self.engine.is_encounter_group_safe(_grp("roaming-pale_witness-pb-10-1", "PB-10", ["memory_leech", "pale_witness", "pale_witness"]), 30, now_ms=now_ms, primary_element="earth", player_max_hp=mhp, player_hp=mhp))
            self.assertFalse(self.engine.is_encounter_group_safe(_grp("roaming-pale_witness-pb-10-1", "PB-10", ["pale_witness", "pale_witness", "pale_witness"]), 30, now_ms=now_ms, primary_element="earth", player_max_hp=mhp, player_hp=mhp))
            self.assertFalse(self.engine.is_encounter_group_safe(_grp("roaming-hushhorn_grazer-pb-11-1", "PB-11", ["hushhorn_grazer", "pale_witness"]), 30, now_ms=now_ms, primary_element="earth", player_max_hp=mhp, player_hp=mhp))
            self.assertFalse(self.engine.is_encounter_group_safe(_grp("roaming-hushhorn_grazer-pb-11-1", "PB-11", ["hushhorn_grazer", "hushhorn_grazer"]), 30, now_ms=now_ms, primary_element="earth", player_max_hp=mhp, player_hp=mhp))
            self.assertFalse(self.engine.is_encounter_group_safe(_grp("roaming-hushhorn_grazer-pb-11-1", "PB-11", ["hushhorn_grazer", "memory_leech"]), 30, now_ms=now_ms, primary_element="earth", player_max_hp=mhp, player_hp=mhp))

        # Old MW-06 old_wickroot pack-2 still blocked at Alt Lv14
        self.assertFalse(self.engine.is_encounter_group_safe(_grp("roaming-old_wickroot-mw-06-2", "MW-06", ["old_wickroot", "old_wickroot"]), 14, now_ms=now_ms, primary_element="air", player_max_hp=211))
        self.assertFalse(self.engine.is_encounter_group_safe(_grp("roaming-old_wickroot-mw-06-2", "MW-06", ["old_wickroot", "glasswing_crasher"]), 14, now_ms=now_ms, primary_element="air", player_max_hp=211))

        # 2) Solo packs MUST remain safe on PB-10 and PB-11
        self.assertTrue(self.engine.is_encounter_group_safe(_grp("roaming-hushhorn_grazer-pb-11-1", "PB-11", ["hushhorn_grazer"]), 30, now_ms=now_ms, primary_element="earth", player_max_hp=347, player_hp=347))
        self.assertTrue(self.engine.is_encounter_group_safe(_grp("roaming-pale_witness-pb-10-1", "PB-10", ["pale_witness"]), 30, now_ms=now_ms, primary_element="earth", player_max_hp=347, player_hp=347))
        self.assertTrue(self.engine.is_encounter_group_safe(_grp("roaming-memory_leech-pb-10-2", "PB-10", ["memory_leech"]), 30, now_ms=now_ms, primary_element="earth", player_max_hp=347, player_hp=347))

        # 3) V3.2 safe Amberhollow quest packs MUST remain safe at Lv29 (297) and Lv30 (347)
        for lv, mhp in ((29, 297), (30, 347)):
            self.assertTrue(self.engine.is_encounter_group_safe(_grp("ah08-q", "AH-08", ["barkmaw_stalker", "barkmaw_howler", "barkmaw_stalker"]), lv, now_ms=now_ms, primary_element="earth", player_max_hp=mhp, player_hp=mhp))
            self.assertTrue(self.engine.is_encounter_group_safe(_grp("ah18-q", "AH-18", ["sapcaller", "barkmaw_howler", "sapcaller"]), lv, now_ms=now_ms, primary_element="earth", player_max_hp=mhp, player_hp=mhp))
            self.assertTrue(self.engine.is_encounter_group_safe(_grp("ah12-q", "AH-12", ["barkmaw_pup", "amber_spitter", "barkmaw_pup", "amber_spitter"]), lv, now_ms=now_ms, primary_element="earth", player_max_hp=mhp, player_hp=mhp))
            self.assertTrue(self.engine.is_encounter_group_safe(_grp("ah11-q", "AH-11", ["resin_warden", "barkmaw_howler"]), lv, now_ms=now_ms, primary_element="earth", player_max_hp=mhp, player_hp=mhp))

        # 4) Allowed endgame non-dangerous duo (2x pale_witness) requires high HP (>=92%)
        duo_pw = _grp("pb10-2pw", "PB-10", ["pale_witness", "pale_witness"])
        self.assertTrue(self.engine.is_high_threat_encounter(duo_pw, 30, primary_element="earth", player_max_hp=347))
        self.assertFalse(self.engine.is_encounter_group_safe(duo_pw, 30, now_ms=now_ms, primary_element="earth", player_max_hp=347, player_hp=300))
        self.assertTrue(self.engine.is_encounter_group_safe(duo_pw, 30, now_ms=now_ms, primary_element="earth", player_max_hp=347, player_hp=335))

    def test_v41_roaming_loss_family_blacklist_blocks_all_same_family_and_expires(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            cid = "11111111"
            bot._activate_character(cid)
            now = 1_798_790_000

            lost_grp = {
                "id": "roaming-hushhorn_grazer-pb-11-1",
                "mapId": "PB-11",
                "encounterType": "hushhorn_grazer",
                "enemyEncounterTypes": ["hushhorn_grazer", "pale_witness"],
                "size": 2,
                "position": {"x": 10, "y": 10},
                "respawnAt": 0,
            }
            bot._record_overland_encounter_loss(cid, "PB-11", lost_grp, now=now)
            bl_active = bot._active_lost_encounter_keys(now=now + 60)
            self.assertIn("id:roaming-hushhorn_grazer-pb-11-1", bl_active)
            self.assertIn("sig:PB-11|hushhorn_grazer,pale_witness", bl_active)
            self.assertIn("fam:PB-11|hushhorn", bl_active)

            # Every hushhorn encounter on PB-11 (different id, solo, duo, mixed, bellower) MUST be blocked for 3h
            other_pb11_solo = {"id": "roaming-hushhorn_grazer-pb-11-2", "mapId": "PB-11", "encounterType": "hushhorn_grazer", "enemyEncounterTypes": ["hushhorn_grazer"], "size": 1, "respawnAt": 0}
            other_pb11_mixed = {"id": "roaming-pale_witness-pb-11-3", "mapId": "PB-11", "encounterType": "pale_witness", "enemyEncounterTypes": ["pale_witness", "hushhorn_grazer"], "size": 2, "respawnAt": 0}
            other_pb11_bellower = {"id": "roaming-hushhorn_bellower-pb-11-4", "mapId": "PB-11", "encounterType": "hushhorn_bellower", "enemyEncounterTypes": ["hushhorn_bellower"], "size": 1, "respawnAt": 0}
            unrelated_pb10_pw = {"id": "roaming-pale_witness-pb-10-2", "mapId": "PB-10", "encounterType": "pale_witness", "enemyEncounterTypes": ["pale_witness"], "size": 1, "respawnAt": 0}

            self.assertFalse(self.engine.is_encounter_group_safe(other_pb11_solo, 30, now_ms=1000, blacklisted_keys=bl_active, primary_element="earth", player_max_hp=347))
            self.assertFalse(self.engine.is_encounter_group_safe(other_pb11_mixed, 30, now_ms=1000, blacklisted_keys=bl_active, primary_element="earth", player_max_hp=347))
            self.assertFalse(self.engine.is_encounter_group_safe(other_pb11_bellower, 30, now_ms=1000, blacklisted_keys=bl_active, primary_element="earth", player_max_hp=347))
            # Unrelated map/monster remains safe
            self.assertTrue(self.engine.is_encounter_group_safe(unrelated_pb10_pw, 30, now_ms=1000, blacklisted_keys=bl_active, primary_element="earth", player_max_hp=347))
            # Planner immediately recognizes PB-11 hushhorn_grazer as fully blacklisted
            self.assertTrue(self.engine._is_target_signature_fully_blacklisted("PB-11", "hushhorn_grazer", 30, bl_active))

            # After 3h cooldown expires (10800s), blacklist clears and solo hushhorn_grazer on PB-11 opens back up
            bl_expired = bot._active_lost_encounter_keys(now=now + 10801)
            self.assertEqual(bl_expired, set())
            self.assertTrue(self.engine.is_encounter_group_safe(other_pb11_solo, 30, now_ms=1000, blacklisted_keys=bl_expired, primary_element="earth", player_max_hp=347))

    def test_v41_roaming_engage_gate_blocks_at_entry_and_pre_start(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bot = self._make_bot(Path(td))
            ch_pb10 = self._char("main-1", "HeroMain", level=30, hp=347, max_hp=347, map_id="PB-10")
            unsafe_pb10 = {
                "id": "roaming-pale_witness-pb-10-1", "mapId": "PB-10",
                "encounterType": "pale_witness",
                "enemyEncounterTypes": ["memory_leech", "pale_witness", "pale_witness"],
                "size": 3, "position": {"x": 10, "y": 10}, "respawnAt": 0,
            }
            calls = {"approach": 0, "start": 0}
            bot.client._record_movement_cooldown = lambda cid, c: 0.0  # type: ignore[method-assign]
            bot.client.wait_movement_ready = lambda cid, extra_jitter_s=0.12: 0.0  # type: ignore[method-assign]
            # Even when pushed_grp is None, entry gate MUST block unsafe group before approach/start
            bot.client.get_latest_encounter_group = lambda cid, mid, eid, snap=None: None  # type: ignore[method-assign]
            bot.client.approach_and_interact = lambda *a, **kw: calls.__setitem__("approach", calls["approach"] + 1) or {"character": dict(ch_pb10)}  # type: ignore[method-assign]
            bot.client.start_battle = lambda *a, **kw: calls.__setitem__("start", calls["start"] + 1) or {"battleId": "bad"}  # type: ignore[method-assign]

            res1 = bot._engage_encounter_group(ch_pb10, unsafe_pb10, "earth", ch_pb10["attributes"])
            self.assertEqual(res1.get("status"), "encounter_unsafe")
            self.assertEqual(calls["approach"], 0)
            self.assertEqual(calls["start"], 0)

            # Pre-start gate: safe solo at entry/approach, then mutates to unsafe [hushhorn_grazer, pale_witness] right before start_battle
            ch_pb11 = self._char("main-1", "HeroMain", level=30, hp=347, max_hp=347, map_id="PB-11")
            safe_solo = {
                "id": "roaming-hushhorn_grazer-pb-11-1", "mapId": "PB-11",
                "encounterType": "hushhorn_grazer",
                "enemyEncounterTypes": ["hushhorn_grazer"],
                "size": 1, "position": {"x": 10, "y": 10}, "respawnAt": 0,
            }
            mutated_duo = dict(safe_solo, enemyEncounterTypes=["hushhorn_grazer", "pale_witness"], size=2)
            lookups = {"n": 0}
            def mutate_on_pre_start(cid: str, mid: str, eid: str, snap: Any = None) -> Optional[dict[str, Any]]:
                lookups["n"] += 1
                # Call 1: before_approach (safe); Call 2: after_approach (safe); Call 3: pre_start (mutated unsafe!)
                return dict(safe_solo) if lookups["n"] <= 2 else dict(mutated_duo)

            bot.client.get_latest_encounter_group = mutate_on_pre_start  # type: ignore[method-assign]
            res2 = bot._engage_encounter_group(ch_pb11, safe_solo, "earth", ch_pb11["attributes"])
            self.assertEqual(res2.get("status"), "encounter_unsafe")
            self.assertEqual(calls["start"], 0)


if __name__ == "__main__":
    unittest.main()
