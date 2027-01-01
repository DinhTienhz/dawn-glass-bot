"""Configuration for DawnGlass Phase-1 Gold optimization bot."""
from __future__ import annotations

import os
from dataclasses import dataclass, field
from pathlib import Path
from typing import Optional

BOT_ROOT = Path(os.environ.get("DAWNGLASS_BOT_ROOT", str(Path(__file__).resolve().parent)))
CONFIG_DIR = Path(os.environ.get("DAWNGLASS_CONFIG_DIR", str(Path.home() / ".config" / "dawnglass")))
SECRETS_PATH = Path(os.environ.get("DAWNGLASS_ACCOUNT_PATH", str(CONFIG_DIR / "account.json")))
SESSION_PATH = Path(os.environ.get("DAWNGLASS_SESSION_PATH", str(CONFIG_DIR / "session.json")))
WALLET_KEY_PATH = Path(os.environ.get("DAWNGLASS_WALLET_KEY_PATH", str(CONFIG_DIR / "wallet.key")))
EXPECTED_WALLET_ADDRESS = os.environ.get("DAWNGLASS_EXPECTED_WALLET_ADDRESS", "")
GAME_DATA_PATH = BOT_ROOT / "data" / "game_data.json"
STATE_DIR = Path(os.environ.get("DAWNGLASS_STATE_DIR", str(BOT_ROOT / "state")))
LOGS_DIR = Path(os.environ.get("DAWNGLASS_LOGS_DIR", str(BOT_ROOT / "logs")))
CHROME_PROFILE_DIR = Path(os.environ.get("DAWNGLASS_CHROME_PROFILE_DIR", str(BOT_ROOT.parent / "chrome-profile")))

BASE_URL = os.environ.get("DAWNGLASS_BASE_URL", "https://dawnglass.online")
CHROME_BINARY = os.environ.get("DAWNGLASS_CHROME_BINARY", "/usr/bin/google-chrome")
# Dedicated CDP port strictly isolated from x-browser.service (9223)
CDP_PORT = 9225
HEADED_DISPLAY = ":78"


DEFAULT_ACTIVE_START_HOUR = 7
DEFAULT_ACTIVE_START_MINUTE = 10
DEFAULT_ACTIVE_END_HOUR = 2
DEFAULT_ACTIVE_END_MINUTE = 10


def parse_hhmm(value: str) -> tuple[int, int]:
    """Parse an HH:MM time string into (hour, minute), allowing 24:00 as full-day end."""
    raw = value.strip()
    parts = raw.split(":")
    if len(parts) != 2:
        raise ValueError(f"Invalid HH:MM time string: {value!r}")
    hour, minute = int(parts[0]), int(parts[1])
    if (0 <= hour <= 23 and 0 <= minute <= 59) or (hour == 24 and minute == 0):
        return hour, minute
    raise ValueError(f"Out-of-range HH:MM time string: {value!r}")


@dataclass
class ScheduleConfig:
    """Human-like active hours (supports minutes & overnight windows), sessions, and breaks."""
    timezone: str = "Asia/Ho_Chi_Minh"
    active_start_hour: int = DEFAULT_ACTIVE_START_HOUR      # 07:10 VN
    active_start_minute: Optional[int] = None               # 10 for default window; 0 when only hours overridden
    active_end_hour: int = DEFAULT_ACTIVE_END_HOUR          # 02:10 VN (rest 02:10-07:10 VN, NOT 24/7)
    active_end_minute: Optional[int] = None                 # 10 for default window; 0 when only hours overridden
    min_session_minutes: float = 20.0
    max_session_minutes: float = 40.0
    min_break_minutes: float = 5.0
    max_break_minutes: float = 15.0
    idle_min_break_seconds: float = 90.0    # V3.1: shorter break (1.5-3m) on temporary idle_no_safe_action
    idle_max_break_seconds: float = 180.0
    action_delay_min_s: float = 0.4
    action_delay_max_s: float = 3.0
    micro_pause_prob: float = 0.08
    micro_pause_min_s: float = 3.5
    micro_pause_max_s: float = 9.0
    random_side_action_prob: float = 0.14
    skip_tick_prob: float = 0.12  # Occasional natural idle skip

    def __post_init__(self) -> None:
        is_default_hours = (
            int(self.active_start_hour) == DEFAULT_ACTIVE_START_HOUR
            and int(self.active_end_hour) == DEFAULT_ACTIVE_END_HOUR
        )
        if self.active_start_minute is None:
            self.active_start_minute = DEFAULT_ACTIVE_START_MINUTE if is_default_hours else 0
        if self.active_end_minute is None:
            self.active_end_minute = DEFAULT_ACTIVE_END_MINUTE if is_default_hours else 0
        self.active_start_hour = int(self.active_start_hour)
        self.active_start_minute = int(self.active_start_minute)
        self.active_end_hour = int(self.active_end_hour)
        self.active_end_minute = int(self.active_end_minute)
        if not (0 <= self.active_start_hour <= 23 and 0 <= self.active_start_minute <= 59):
            raise ValueError(
                f"Invalid active start time: {self.active_start_hour:02d}:{self.active_start_minute:02d}"
            )
        if not (
            (0 <= self.active_end_hour <= 23 and 0 <= self.active_end_minute <= 59)
            or (self.active_end_hour == 24 and self.active_end_minute == 0)
        ):
            raise ValueError(
                f"Invalid active end time: {self.active_end_hour:02d}:{self.active_end_minute:02d}"
            )

    def start_minutes(self) -> int:
        return int(self.active_start_hour) * 60 + int(self.active_start_minute or 0)

    def end_minutes(self) -> int:
        return int(self.active_end_hour) * 60 + int(self.active_end_minute or 0)

    def is_full_day(self) -> bool:
        return self.start_minutes() == 0 and self.end_minutes() >= 1440

    def is_overnight(self) -> bool:
        return self.start_minutes() > self.end_minutes()

    def active_window_str(self) -> str:
        return (
            f"{int(self.active_start_hour):02d}:{int(self.active_start_minute or 0):02d}"
            f"-{int(self.active_end_hour):02d}:{int(self.active_end_minute or 0):02d}"
        )

    def rest_window_str(self) -> str:
        if self.is_full_day():
            return "none"
        return (
            f"{int(self.active_end_hour):02d}:{int(self.active_end_minute or 0):02d}"
            f"-{int(self.active_start_hour):02d}:{int(self.active_start_minute or 0):02d}"
        )


@dataclass
class EconomyPolicy:
    """Phase 1 F2P Gold optimization & anti-sink policy."""
    phase: int = 1
    allow_onchain_actions: bool = False          # HARD OFF in Phase 1
    allow_gold_exchange: bool = False            # HARD OFF in Phase 1
    allow_dawn_spend: bool = False               # HARD OFF in Phase 1
    allow_guild_creation: bool = False           # Avoid 10,000g sink
    max_bank_upgrade_cost: int = 500             # Only tier-1 (500g) if truly full; avoid 1500/4000/8000g
    max_backpack_upgrade_cost: int = 0           # Avoid backpack gold sinks early
    fortune_max_spins_per_day: int = 0           # 0 for pure gold; max 1 (50g) only if opted-in for Trail Horse
    fortune_max_spin_cost: int = 50              # Never pay >50g (turns 2+ are 75-275g negative EV)
    market_fee_rate: float = 0.01                # 1% upfront non-refundable listing fee
    memory_dust_cap: int = 999
    negligible_gold_gap: int = 0
    min_bank_deposit_gold: int = 150             # Sweep excess gold to shared Account Bank
    keep_pocket_gold: int = 60                   # Keep small pocket buffer for crafting/listing fees
    dismantle_batch_min_items: int = 3           # Proactive trip to Smithy when >= this many junk items
    bag_capacity_base: int = 20                  # Base inventory slots (bagUpgrades add capacity)
    bag_free_slots_reserve: int = 4              # Trip home when free slots <= reserve
    bag_overflow_bank_reserve_slots: int = 2     # Keep at least N free slots in Account Bank on overflow deposits
    bag_overflow_max_moves_per_cycle: int = 5    # Cap non-essential Bank deposits per cycle to avoid spam
    bag_overflow_target_free_slots: int = 4      # Target free bag slots when clearing a critically full bag
    bag_recoveries_keep_free_slots: int = 2      # V2.4: keep >=N free bag slots when claiming unmergeable recoveries
    bag_consume_energy_meal_max_energy: int = 999  # V2.4: allow out-of-combat energy meal consume to free tight bag slot
    bag_bank_consolidate_min_free_bag: int = 2   # V2.4: min free bag slots to pull Bank-mergeable stacks and free Bank slots
    craft_arbitrage_min_free_bag_after: int = 1  # V2.4: preserve >=1 free bag slot after craft arbitrage new-stack creation
    market_recoveries_warn_interval_s: int = 1800  # Throttle identical bag-full recovery WARN to once per 30m
    market_recoveries_max_claims_per_trip: int = 25  # V2.4: cap individual recovery claims per market trip
    town_hub_map: str = "LW-H0"                  # Shared hub for bank/smithy/market
    town_hub_min_interval_s: int = 300           # Avoid repeated productive town trips < 5 min apart
    smithy_backoff_s: int = 1800                 # Backoff when Smithy rejects dismantle
    # Phase 1B — Market selling / price intel / deliveries
    allow_market_buy: bool = False               # HARD OFF Phase 1 (purchase endpoint blocked in client)
    enable_market_selling: bool = True
    market_min_listing_total_gold: int = 20      # Avoid 1g fee > 5% on cheap lots
    market_min_net_profit_gold: int = 19         # Require positive net after listing fee
    market_min_volume: int = 1                   # Reject dead/troll volume==0 & week==None markets
    market_max_active_per_def: int = 2           # Prevent duplicate stack flooding (e.g. 5x singing_sap)
    market_max_over_week_ratio: float = 1.25     # Clamp overpriced asks toward week avg when liquid
    market_overpriced_week_min_volume: int = 5   # Require >=5 weekly sales before clamping asks to week avg
    market_price_cache_ttl_s: int = 1800
    market_sell_price_fresh_ttl_s: int = 300     # Refresh listing decision prices after 5m
    market_skip_log_cooldown_s: int = 1800       # Throttle repeated skip logs per (char, def, reason)
    market_max_net_fee_deficit_gold: int = 100   # Stricter liquidity when cumulative fees exceed sales by >100g
    market_max_listings_per_trip: int = 3
    market_max_cancels_per_trip: int = 4         # V4.0: allow multi-lot stale/overpriced cleanup per market visit
    market_reprice_min_age_hours: float = 72.0
    market_stale_overpriced_cancel_hours: float = 24.0
    market_stale_illiquid_cancel_hours: float = 36.0
    market_stale_above_floor_ratio: float = 1.0  # V4.1: cancel >36h lot if floor > 0 and price >= floor * 1.0 (keeps lots strictly below floor)
    market_stale_cancel_allow_bag_full: bool = True  # V4.0: allow stale >36h cancel when bag is full (routes to recoveries/bank)
    market_reprice_overpriced_ratio: float = 1.25
    market_max_reprices_per_item: int = 2
    market_sales_history_max: int = 100          # V3.0: retain last N recorded SOLD transactions
    market_acked_event_ids_max: int = 500        # V3.0: retain last N acked/recorded event IDs for dedupe
    market_other_chars_sync_interval_s: int = 600  # V3.3: throttle cross-char market maintenance at Town Hub (10m)
    market_reserve_keep_items: dict = field(default_factory=lambda: {
        "silverfin_chowder": 5,
        "silverfin_broth": 3,
    })
    # Phase 1C — Gathering & craft quests
    gather_opportunistic_enabled: bool = True
    gather_opportunistic_cooldown_s: int = 45
    gather_opportunistic_radius: int = 10
    gather_opportunistic_priority: list = field(default_factory=lambda: [
        "silverfin", "ember_eel", "glass_carp", "moss_fibre",
        "ironbark_log", "glass_quartz", "echo_copper", "memory_silver", "iron_ore", "oak_log",
    ])
    fallback_gather_max_hops: int = 6       # V3.1: max hops for cross-map fallback gather when current map depleted
    fallback_gather_map_cooldown_s: int = 120  # V3.1: temporary cooldown for a depleted fallback gather map
    fallback_side_quest_max_active: int = 6    # V3.1: cap active quests before accepting deferred side quests
    # Phase 1D — Craft arbitrage engine (profit-only, no auto-buy)
    enable_craft_arbitrage: bool = True
    craft_min_profit_margin: float = 0.15
    craft_min_net_profit_gold: int = 3
    craft_max_gold_fee_per_session: int = 120
    craft_max_batch_consumable: int = 10
    craft_max_recipes_per_town_trip: int = 2
    craft_max_price_fetches_per_trip: int = 20
    craft_skip_backoff_s: int = 1800
    craft_allow_self_supply: bool = True
    craft_max_inventory_stock: dict = field(default_factory=lambda: {
        "silverfin_chowder": 20,
        "silverfin_broth": 10,
        "rootglass_burrow_key": 2,
        "amberheart_vault_key": 2,
        "crownless_sanctuary_key": 1,
    })
    enable_alt_quest_pipeline: bool = True       # Up to 5 characters sharing Account Bank
    max_characters_per_account: int = 5
    # Phase 1E — Alt quest pipeline (slots 2..5)
    alt_pipeline_unlock_main_level: int = 15
    alt_max_count: int = 4
    alt_target_level_cap: int = 12
    alt_rotate_capped_alts: bool = True         # V3.3: keep rotating alts at/above cap by least-recently-played (never starve Lv12 alts)
    alt_session_ratio: float = 0.30
    alt_min_creation_gap_hours: float = 24.0
    allow_character_delete: bool = False        # HARD OFF Phase 1
    alt_keep_pocket_gold: int = 40
    alt_bank_item_reserve_slots: int = 5
    alt_min_gold_deposit: int = 10
    # Phase 1F — Dungeon & boss farm (Rootglass solo; AV/CS party-gated)
    enable_dungeon_farm: bool = True
    enable_dungeon_prep_self_supply: bool = True
    dungeon_vitality_respec_max_ratio: float = 0.45
    dungeon_target_max_hp: int = 248             # V2.2: Lv19+/retry boss Max HP target (12 Moving Sight shield/turn)
    dungeon_retry_min_max_hp: int = 240          # V2.2: minimum Max HP gate when retrying after a prior fail (level_bump > 0)
    dungeon_min_energy: int = 400
    dungeon_min_hp_meals: int = 14
    dungeon_min_session_minutes: int = 15
    dungeon_fail_cooldown_hours: int = 24
    dungeon_heal_target_hp_ratio: float = 0.92
    dungeon_boss_heal_target_hp_ratio: float = 0.98
    dungeon_emergency_leave_hp_ratio: float = 0.75
    dungeon_boss_emergency_leave_hp_ratio: float = 0.85
    dungeon_allow_rootglass_repeat: bool = True
    dungeon_trusted_party_names: tuple = ()
    primary_class: str = "farstrider"
    default_character_names: tuple[str, ...] = (
        "HeroMain",
        "AltOne",
        "AltTwo",
        "AltThree",
        "AltFour",
    )


@dataclass
class CombatPolicy:
    """Zero-death / zero-energy-loss survival & tactical rules."""
    min_hp_ratio_before_fight: float = 0.85      # Heal before fighting to avoid deaths
    critical_hp_ratio_heal_in_town: float = 0.90
    min_energy_to_fight: int = 150               # Preserve buffer (defeat costs 50 below Lv11, 100 at Lv11+)
    max_level_delta_above_player: int = 2        # Avoid lethal over-leveled encounters
    max_mid_tier_group_size_until_level: int = 18  # Cap Lv11+ monster packs at 2 until player > Lv18
    max_group_eff_hp_ratio: float = 2.25         # Reject multi-mob packs whose effective HP exceeds ratio * maxHp
    high_level_group_size4_min_level: int = 24   # V3.2: allow size-4 packs only at Lv>=24 under strict overlevel/resist/no-healer guards
    high_level_eff_hp_ratio_max: float = 2.55    # V3.2: conditional eff_hp ratio cap for well-overleveled size 2-3 packs (Lv>=24, 0 losses)
    high_level_size4_eff_hp_ratio_max: float = 2.50  # V3.2: conditional eff_hp ratio cap for well-overleveled size-4 packs (Lv>=24, 0 losses)
    high_level_overlevel_gap: int = 10           # V4.0: tightened from 8->10 so Lv30 vs Lv21 PB 2x grazer does not get 2.55x bonus (AH quests keep gap 11-16)
    high_level_size4_overlevel_gap: int = 10     # V3.2: min (player_level - max_mon_level) to unlock size-4 packs
    high_threat_min_hp_ratio: float = 0.92       # V3.2: require >=92% HP before engaging size-4 or high-eff (>2.25x) packs
    pack2_healer_min_overlevel_gap: int = 8      # V4.0: block size-2 packs containing Lv>=10 healer unless strongly overleveled
    pack2_near_level_min_monster_level: int = 10 # V4.0: min monster level for targeted pack-2 near-level tightening
    pack2_near_level_min_overlevel_gap: int = 3  # V4.0: block size-2 packs with Lv>=10 mob when (player_lv - max_mon_lv) < 3
    pack2_dangerous_ability_eff_hp_ratio: float = 1.65  # V4.1: tightened 1.80->1.65 so Lv30 maxHp=347 vs PB-11 [grazer,witness] (1.75x) is blocked
    pack2_endgame_dangerous_min_monster_level: int = 20  # V4.1: block size>=2 endgame packs with dangerous-ability mob when gap < 10
    pack3_near_level_min_monster_level: int = 20  # V4.1: block size>=3 endgame PB packs (Lv>=20) when gap < 10 (preserves AH Lv13-19 quest packs)
    pack3_near_level_min_overlevel_gap: int = 10  # V4.1: min overlevel gap required for size>=3 Lv>=20 packs
    pack2_near_level_eff_hp_ratio: float = 2.00  # V4.0: tighter eff-HP ratio for size-2 packs with Lv>=10 mob when gap < 8
    blacklist_roaming_family_on_loss: bool = True  # V4.1: roaming defeat blacklists (map_id, monster_family) for 3h
    avoid_high_resist_multi_mob_threshold: int = 20  # Reject multi-mob packs with high-resist near-level mobs
    healer_multi_mob_threat_bonus: float = 0.30  # Healer mobs (e.g. sapcaller) amplify multi-mob threat
    prefer_fountain_when_hops_leq: int = 2       # Free 5 HP/s Fountain at LW-H0 when close
    attempt_challenges: bool = True              # +20% / +35% / +50% XP & drop bonus
    lost_encounter_cooldown_s: int = 10800       # 3h blacklist for overland encounter/group signature after defeat
    aborted_encounter_cooldown_s: int = 10800    # 3h blacklist for overland encounter/group signature after battle_aborted
    aborted_battle_cooldown_s: int = 10800       # 3h persistent skip for aborted battle id/signature so it is never resumed
    battle_turn_limit: int = 120                 # Pre-turn-limit guard (abort/surrender before old 150-turn ceiling)
    battle_stall_rounds: int = 12                # Stalled combat guard: consecutive rounds without reducing enemy HP/shield
    battle_surrender_max_retries: int = 4        # V2.7: bounded surrender retries on NOT_YOUR_TURN / HTTP 422
    battle_surrender_wait_polls: int = 20        # V2.7: bounded get_battle polls waiting for own turn before surrender
    battle_reconcile_max_attempts: int = 3       # V2.7: bounded active-battle reconcile attempts before safe backoff
    battle_reconcile_backoff_s: float = 30.0     # V2.7: safe bounded backoff when active battle still cannot reconcile
    loss_reset_cooldown_s: int = 1800            # 30m before consecutive_losses decays without a win
    quest_blocked_cooldown_s: int = 300          # 5m temporary defer for blocked quest/hunt target (auto-recovers on live spawn/expiry)
    npc_unreachable_cooldown_s: int = 300        # 5m temporary defer when NPC/entity is unreachable (never abandons quest)
    no_safe_action_log_interval_s: int = 300     # 5m throttle between identical idle/no-safe-action logs
    preferred_professions: tuple[str, ...] = (
        "hunter_fisher",
        "miner",
        "woodworker",
    )


@dataclass
class BotConfig:
    base_url: str = BASE_URL
    secrets_path: Path = SECRETS_PATH
    session_path: Path = SESSION_PATH
    wallet_key_path: Path = WALLET_KEY_PATH
    expected_wallet_address: str = EXPECTED_WALLET_ADDRESS
    auth_mode: str = "wallet"  # "wallet" (off-chain SIWE) or "email"
    game_data_path: Path = GAME_DATA_PATH
    state_dir: Path = STATE_DIR
    logs_dir: Path = LOGS_DIR
    chrome_binary: str = CHROME_BINARY
    chrome_profile_dir: Path = CHROME_PROFILE_DIR
    cdp_port: int = CDP_PORT
    headed_display: str = HEADED_DISPLAY
    schedule: ScheduleConfig = field(default_factory=ScheduleConfig)
    economy: EconomyPolicy = field(default_factory=EconomyPolicy)
    combat: CombatPolicy = field(default_factory=CombatPolicy)

    @classmethod
    def from_env(cls) -> "BotConfig":
        cfg = cls()
        if os.getenv("DAWNGLASS_AUTH_MODE"):
            mode = os.environ["DAWNGLASS_AUTH_MODE"].strip().lower()
            if mode not in ("wallet", "email"):
                raise ValueError(f"Invalid DAWNGLASS_AUTH_MODE: {mode!r}")
            cfg.auth_mode = mode
        if os.getenv("DAWNGLASS_WALLET_KEY_PATH"):
            cfg.wallet_key_path = Path(os.environ["DAWNGLASS_WALLET_KEY_PATH"])
        if os.getenv("DAWNGLASS_SESSION_PATH"):
            cfg.session_path = Path(os.environ["DAWNGLASS_SESSION_PATH"])
        if os.getenv("DAWNGLASS_ACTIVE_START"):
            sh, sm = parse_hhmm(os.environ["DAWNGLASS_ACTIVE_START"])
            cfg.schedule.active_start_hour = sh
            cfg.schedule.active_start_minute = sm
        elif os.getenv("DAWNGLASS_ACTIVE_START_HOUR"):
            cfg.schedule.active_start_hour = int(os.environ["DAWNGLASS_ACTIVE_START_HOUR"])
            if not os.getenv("DAWNGLASS_ACTIVE_START_MINUTE"):
                cfg.schedule.active_start_minute = 0
        if os.getenv("DAWNGLASS_ACTIVE_START_MINUTE"):
            cfg.schedule.active_start_minute = int(os.environ["DAWNGLASS_ACTIVE_START_MINUTE"])
        if os.getenv("DAWNGLASS_ACTIVE_END"):
            eh, em = parse_hhmm(os.environ["DAWNGLASS_ACTIVE_END"])
            cfg.schedule.active_end_hour = eh
            cfg.schedule.active_end_minute = em
        elif os.getenv("DAWNGLASS_ACTIVE_END_HOUR"):
            cfg.schedule.active_end_hour = int(os.environ["DAWNGLASS_ACTIVE_END_HOUR"])
            if not os.getenv("DAWNGLASS_ACTIVE_END_MINUTE"):
                cfg.schedule.active_end_minute = 0
        if os.getenv("DAWNGLASS_ACTIVE_END_MINUTE"):
            cfg.schedule.active_end_minute = int(os.environ["DAWNGLASS_ACTIVE_END_MINUTE"])
        if os.getenv("DAWNGLASS_MIN_SESSION_MINUTES"):
            cfg.schedule.min_session_minutes = max(0.0, float(os.environ["DAWNGLASS_MIN_SESSION_MINUTES"]))
        if os.getenv("DAWNGLASS_MAX_SESSION_MINUTES"):
            cfg.schedule.max_session_minutes = max(
                cfg.schedule.min_session_minutes,
                float(os.environ["DAWNGLASS_MAX_SESSION_MINUTES"]),
            )
        elif cfg.schedule.max_session_minutes < cfg.schedule.min_session_minutes:
            cfg.schedule.max_session_minutes = cfg.schedule.min_session_minutes
        if os.getenv("DAWNGLASS_MIN_BREAK_MINUTES"):
            cfg.schedule.min_break_minutes = max(0.0, float(os.environ["DAWNGLASS_MIN_BREAK_MINUTES"]))
        if os.getenv("DAWNGLASS_MAX_BREAK_MINUTES"):
            cfg.schedule.max_break_minutes = max(
                cfg.schedule.min_break_minutes,
                float(os.environ["DAWNGLASS_MAX_BREAK_MINUTES"]),
            )
        elif cfg.schedule.max_break_minutes < cfg.schedule.min_break_minutes:
            cfg.schedule.max_break_minutes = cfg.schedule.min_break_minutes
        cfg.schedule.__post_init__()
        if os.getenv("DAWNGLASS_FORTUNE_DAILY_SPINS"):
            cfg.economy.fortune_max_spins_per_day = min(1, max(0, int(os.environ["DAWNGLASS_FORTUNE_DAILY_SPINS"])))
        if os.getenv("DAWNGLASS_CDP_PORT"):
            port = int(os.environ["DAWNGLASS_CDP_PORT"])
            if port == 9223:
                raise ValueError("Refusing CDP port 9223 (reserved for x-browser.service)")
            cfg.cdp_port = port
        return cfg
