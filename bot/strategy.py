"""Pure, testable decision engine for DawnGlass Phase-1 Gold optimization.

All formulas, stat weights, monsters, maps, spells, quests, and recipes come
directly from the extracted DawnGlass frontend bundle (`data/game_data.json`).
"""
from __future__ import annotations

import json
import math
import re
import time
from collections import deque
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

from .config import CombatPolicy, EconomyPolicy, GAME_DATA_PATH


# Exact stat weights from `equipmentComparison-CqlAlaO3.js`
STAT_WEIGHTS: dict[str, float] = {
    "earth": 1.00,
    "fire": 1.00,
    "air": 1.00,
    "water": 1.00,
    "vitality": 0.65,
    "power": 0.35,
}

# Exact dismantle Memory Dust yields (`ForgeWorkshop-D7Cry_4a.js`)
DISMANTLE_DUST_TABLE: dict[str, tuple[int, int, int]] = {
    "common": (2, 3, 4),      # Lv 1-10, Lv 11-20, Lv 21-30
    "uncommon": (5, 8, 10),
    "rare": (10, 15, 20),
}

# V2.5: Auto-dismantle rarity & quest-reward protection guardrails.
# Only common/uncommon non-protected junk equipment may ever be auto-dismantled.
# Equipment with rarity >= rare (rare, epic, legendary, mythic, unique, etc.) is NEVER auto-dismantled.
DISMANTLABLE_RARITIES: frozenset[str] = frozenset({"common", "uncommon"})
PROTECTED_DISMANTLE_RARITIES: frozenset[str] = frozenset({
    "rare",
    "epic",
    "legendary",
    "mythic",
    "unique",
    "ancient",
    "relic",
    "artifact",
})
# Explicit baseline set of special/unique quest-reward items (unioned dynamically with game_data.quests).
PROTECTED_QUEST_REWARD_IDS: frozenset[str] = frozenset({
    "rootglass_mask",
    "amberheart_signet",
    "crownless_loop",
    "patient_lantern_charm",
})


def is_protected_dismantle_rarity(rarity: Any) -> bool:
    """Return True if `rarity` is >= rare (or any non-empty rarity outside common/uncommon)."""
    r = str(rarity or "").strip().lower()
    if not r:
        return False
    return r in PROTECTED_DISMANTLE_RARITIES or r not in DISMANTLABLE_RARITIES


# Exact backpack upgrade parameters from `MarketInsights-BmA1fkO2.js`:
# base 20 slots, up to 4 upgrades of +10 slots each (max 60 slots).
BAG_SLOTS_PER_UPGRADE: int = 10
BAG_MAX_UPGRADES: int = 4


def bag_used_and_cap(
    char: dict[str, Any],
    *,
    base_capacity: int = 20,
    slots_per_upgrade: int = BAG_SLOTS_PER_UPGRADE,
    max_upgrades: int = BAG_MAX_UPGRADES,
) -> tuple[int, int]:
    """Compute `(bag_used, bag_cap)` consistently across strategy and bot runtime.

    Counts only non-equipped inventory entries with positive (or unspecified) quantity.
    Handles `bagUpgrades` as int/float/numeric-str/list/tuple/dict/None/bool and clamps
    upgrade tiers to `[0, max_upgrades]`.
    """
    inv = char.get("inventory") or []
    used = 0
    for item in inv:
        if not isinstance(item, dict) or item.get("equipped"):
            continue
        q = item.get("quantity")
        if q is None or int(q) > 0:
            used += 1
    bu = char.get("bagUpgrades")
    if isinstance(bu, bool) or bu is None:
        extra = 0
    elif isinstance(bu, (list, tuple, dict)):
        extra = len(bu)
    elif isinstance(bu, (int, float)) and math.isfinite(bu):
        extra = int(bu)
    elif isinstance(bu, str) and bu.strip().isdigit():
        extra = int(bu.strip())
    else:
        extra = 0
    extra = max(0, min(int(max_upgrades), extra))
    cap = int(base_capacity) + int(slots_per_upgrade) * extra
    return used, cap

# Curated research-backed progression spots (element weakness + gold/HP + XP/HP)
PROGRESSION_BRACKETS: list[dict[str, Any]] = [
    {
        "name": "Mosswake Starter (Quest + Mossling/Dewcap)",
        "min_level": 1,
        "max_level": 3,
        "recommended_element": "earth",
        "target_monsters": ["mossling", "dewcap", "capstalker"],
        "preferred_maps": ["MW-01", "MW-02", "MW-07"],
    },
    {
        "name": "Mosswake Optimal (Glasswing Family — Earth Weakness)",
        "min_level": 4,
        "max_level": 11,
        "recommended_element": "earth",
        "target_monsters": ["glasswing", "glasswing_needle", "glasswing_nibbler"],
        "preferred_maps": ["MW-08", "MW-11", "MW-15", "MW-19", "MW-09"],
    },
    {
        "name": "Amberhollow Air Farm (Amber Spitter / Sapcaller)",
        "min_level": 12,
        "max_level": 20,
        "recommended_element": "air",
        "target_monsters": ["sapcaller", "amber_spitter"],
        "preferred_maps": ["AH-02", "AH-09", "AH-12", "AH-16", "AH-07", "AH-04", "AH-14", "AH-18", "AH-23"],
    },
    {
        "name": "Pale Boughs Earth Endgame (Pale Witness / Memory Leech / Remnant Scribe)",
        "min_level": 21,
        "max_level": 30,
        "recommended_element": "earth",
        "target_monsters": ["remnant_scribe", "pale_witness", "memory_leech"],
        "preferred_maps": ["PB-07", "PB-08", "PB-10", "PB-03", "PB-05"],
    },
]

# Cheap HP/Energy consumables in priority order (Hunter-Fisher)
HP_MEALS: list[tuple[str, int, int]] = [
    ("silverfin_chowder", 40, 1),
    ("glazed_ember_eel", 100, 15),
    ("restorative_glass_carp", 200, 30),
]

ENERGY_MEALS: list[tuple[str, int, int]] = [
    ("silverfin_broth", 50, 1),
    ("moss_tea", 80, 5),
    ("ember_eel_skewer", 120, 16),
    ("resinheart_stew", 160, 20),
    ("glass_carp_supper", 200, 30),
    ("lantern_feast", 250, 35),
]


@dataclass
class HuntingPlan:
    bracket_name: str
    recommended_element: str
    target_monster_id: str
    target_map_id: str
    gold_per_hp: float
    xp_per_hp: float
    expected_element_bonus_pct: int


@dataclass
class SurvivalDecision:
    action: str  # "fight", "heal_fountain", "eat_hp_meal", "eat_energy_meal", "rest_energy"
    reason: str
    item_id: Optional[str] = None
    target_map_id: Optional[str] = None


@dataclass
class EquipmentDecision:
    item_id: str
    action: str  # "keep_equip", "keep_sell_market", "keep_reforge_candidate", "dismantle", "hold_dust_cap"
    score: float
    reason: str
    expected_dust: int = 0


@dataclass
class ActionPlan:
    """Next concrete play-loop step (quest accept/claim/objective, optimal hunting, gather, or idle)."""
    kind: str  # claim_quest, accept_quest, quest_visit, quest_lantern, quest_talk, quest_inspect, quest_harvest, quest_craft, quest_kill, hunt, gather, idle
    target_map_id: str
    reason: str
    quest_id: Optional[str] = None
    entity_id: Optional[str] = None
    entity_pos: Optional[dict[str, int]] = None
    adjacent: bool = False
    monster_id: Optional[str] = None
    resource_id: Optional[str] = None
    recipe_id: Optional[str] = None
    workshop_id: Optional[str] = None
    craft_quantity: int = 1
    dungeon_id: Optional[str] = None


ARENAS_DATA_PATH = GAME_DATA_PATH.parent / "arenas.json"
DEFAULT_ARENA_OBSTACLES: frozenset[tuple[int, int]] = frozenset({(6, 3), (6, 8), (7, 3), (7, 8)})


class GameCatalog:
    """Read-only wrapper over extracted `game_data.json` + arena/map walkability data with BFS pathfinding."""

    def __init__(
        self,
        data: dict[str, Any],
        arenas: Optional[dict[str, Any]] = None,
        map_walkability: Optional[dict[str, Any]] = None,
    ):
        self.raw = data
        self.fountain: dict[str, Any] = data["fountain"]
        self.classes: dict[str, Any] = data["classes"]
        self.spells: dict[str, Any] = data["spells"]
        self.monsters: dict[str, Any] = data["monsters"]
        self.challenges: dict[str, Any] = data["challenges"]
        self.quests: dict[str, Any] = data["quests"]
        self.recipes: dict[str, Any] = data["recipes"]
        self.items: dict[str, Any] = data["items"]
        self.maps: dict[str, Any] = data["maps"]
        self.professions: dict[str, Any] = data.get("professions") or {}
        self._resource_specs: dict[str, dict[str, Any]] = {}
        for m in self.maps.values():
            for r in m.get("resources") or []:
                rid = str(r.get("resourceId") or "")
                if rid and rid not in self._resource_specs:
                    self._resource_specs[rid] = dict(r)
        self.arenas: dict[str, dict[str, set[tuple[int, int]]]] = {}
        for aid, adef in (arenas or {}).items():
            self.arenas[str(aid)] = {
                "movement": {(int(p[0]), int(p[1])) for p in (adef.get("movement") or [])},
                "sight": {(int(p[0]), int(p[1])) for p in (adef.get("sight") or [])},
            }
        self.map_walkability: dict[str, dict[str, Any]] = {}
        for mid, wdef in (map_walkability or {}).items():
            if not isinstance(wdef, dict):
                continue
            b_cells: set[tuple[int, int]] = set()
            for item in wdef.get("blocked") or []:
                if isinstance(item, (list, tuple)) and len(item) >= 2:
                    b_cells.add((int(item[0]), int(item[1])))
                elif isinstance(item, str) and "," in item:
                    xs, ys = item.split(",", 1)
                    b_cells.add((int(xs), int(ys)))
            b_edges: set[tuple[int, int, int, int]] = set()
            for edge in wdef.get("blocked_edges") or []:
                if isinstance(edge, (list, tuple)) and len(edge) >= 4:
                    b_edges.add((int(edge[0]), int(edge[1]), int(edge[2]), int(edge[3])))
            self.map_walkability[str(mid)] = {
                "blocked": b_cells,
                "blocked_edges": b_edges,
            }
        self._default_reach_cache: dict[tuple[str, int, int], dict[tuple[int, int], int]] = {}
        self._map_path_cache: dict[tuple[str, str], list[str]] = {}
        self.quest_reward_item_ids, self.protected_quest_reward_ids = self._build_quest_reward_sets()

    def _build_quest_reward_sets(self) -> tuple[frozenset[str], frozenset[str]]:
        """Build cached sets of quest reward itemIds and special/unique protected quest rewards."""
        all_rewards: set[str] = set()
        protected: set[str] = set(PROTECTED_QUEST_REWARD_IDS)

        # Index items that drop from monsters or are crafted via recipes to distinguish unique quest rewards
        # from ordinary early-game common/uncommon mob drops (e.g., mossbound_ring from Mossling).
        monster_drop_ids: set[str] = set()
        for mdef in (self.monsters or {}).values():
            if not isinstance(mdef, dict):
                continue
            for drop in (mdef.get("drops") or mdef.get("loot") or []):
                if isinstance(drop, dict):
                    did = str(drop.get("itemId") or drop.get("id") or "").strip().lower()
                    if did:
                        monster_drop_ids.add(did)
        recipe_result_ids: set[str] = set()
        for rdef in (self.recipes or {}).values():
            if isinstance(rdef, dict):
                rid = str(rdef.get("resultItemId") or rdef.get("outputItemId") or "").strip().lower()
                if rid:
                    recipe_result_ids.add(rid)

        for qid, qdef in (self.quests or {}).items():
            if not isinstance(qdef, dict):
                continue
            qid_low = str(qid or "").strip().lower()
            is_expedition_quest = qid_low.endswith("_expedition")
            rewards = (qdef.get("rewards") or {}).get("items") or []
            for rew in rewards:
                if not isinstance(rew, dict):
                    continue
                raw_id = str(rew.get("itemId") or rew.get("item_id") or rew.get("id") or "").strip()
                if not raw_id:
                    continue
                iid_low = raw_id.lower()
                all_rewards.add(iid_low)
                idef = self.items.get(raw_id) or self.items.get(iid_low) or {}
                itype = str(idef.get("type") or "").strip().lower()
                irarity = str(idef.get("rarity") or "").strip().lower()
                is_unique_unobtainable = (
                    iid_low not in monster_drop_ids and iid_low not in recipe_result_ids
                )
                if (
                    is_protected_dismantle_rarity(irarity)
                    or idef.get("recyclable") is False
                    or bool(idef.get("bound"))
                    or itype in ("key", "card")
                    or is_expedition_quest
                    or is_unique_unobtainable
                ):
                    protected.add(iid_low)

        return frozenset(all_rewards), frozenset(protected)

    def is_protected_quest_reward(self, def_id: Any) -> bool:
        """Return True if `def_id` is a special/unique/expedition/rare quest reward (e.g. rootglass_mask)."""
        d = str(def_id or "").strip().lower()
        return bool(d) and d in self.protected_quest_reward_ids

    @classmethod
    def load(cls, path: Path = GAME_DATA_PATH) -> "GameCatalog":
        arenas_path = path.parent / "arenas.json"
        arenas = json.loads(arenas_path.read_text()) if arenas_path.exists() else {}
        walk_path = path.parent / "map_walkability.json"
        walk_data = json.loads(walk_path.read_text()) if walk_path.exists() else {}
        return cls(json.loads(path.read_text()), arenas=arenas, map_walkability=walk_data)

    def arena_obstacles(self, arena_id: Optional[str]) -> tuple[set[tuple[int, int]], set[tuple[int, int]]]:
        """Return (movement_blocked, sight_blocked) coordinates for a battle arena."""
        if arena_id and arena_id in self.arenas:
            a = self.arenas[arena_id]
            return set(a["movement"]), set(a["sight"])
        return set(DEFAULT_ARENA_OBSTACLES), set(DEFAULT_ARENA_OBSTACLES)

    def map_blocked_cells(
        self,
        map_id: str,
        *,
        include_resources: bool = True,
        include_npcs: bool = False,
        extra_blocked: Optional[set[tuple[int, int]]] = None,
    ) -> set[tuple[int, int]]:
        """Return blocked coordinates for `map_id` (static terrain/structures + optional resources/NPCs/extra)."""
        blocked: set[tuple[int, int]] = set()
        wdef = self.map_walkability.get(str(map_id))
        if wdef:
            blocked.update(wdef.get("blocked") or ())
        mdef = self.maps.get(str(map_id)) or {}
        for item in mdef.get("blocked") or []:
            if isinstance(item, (list, tuple)) and len(item) >= 2:
                blocked.add((int(item[0]), int(item[1])))
            elif isinstance(item, dict) and "x" in item and "y" in item:
                blocked.add((int(item["x"]), int(item["y"])))
            elif isinstance(item, str) and "," in item:
                xs, ys = item.split(",", 1)
                try:
                    blocked.add((int(xs), int(ys)))
                except ValueError:
                    pass
        if include_resources:
            for r in mdef.get("resources") or []:
                pos = r.get("position")
                if isinstance(pos, dict) and "x" in pos and "y" in pos:
                    blocked.add((int(pos["x"]), int(pos["y"])))
        if include_npcs:
            for n in mdef.get("npcs") or []:
                pos = n.get("position")
                if isinstance(pos, dict) and "x" in pos and "y" in pos:
                    blocked.add((int(pos["x"]), int(pos["y"])))
        if extra_blocked:
            blocked.update((int(p[0]), int(p[1])) for p in extra_blocked)
        return blocked

    def map_blocked_edges(self, map_id: str) -> set[tuple[int, int, int, int]]:
        """Return directed blocked terrain edges `(x1, y1, x2, y2)` for `map_id`."""
        wdef = self.map_walkability.get(str(map_id))
        if wdef and wdef.get("blocked_edges"):
            return set(wdef["blocked_edges"])
        return set()

    def bfs_reachable_cells(
        self,
        map_id: str,
        start_pos: dict[str, Any],
        *,
        blocked: Optional[set[tuple[int, int]]] = None,
        blocked_edges: Optional[set[tuple[int, int, int, int]]] = None,
        map_width: Optional[int] = None,
        map_height: Optional[int] = None,
        include_resources: bool = True,
    ) -> dict[tuple[int, int], int]:
        """Compute shortest orthogonal BFS distance from `start_pos` to all reachable cells on `map_id`."""
        if not isinstance(start_pos, dict) or "x" not in start_pos or "y" not in start_pos:
            return {}
        mdef = self.maps.get(str(map_id)) or {}
        w = int(map_width if map_width is not None else mdef.get("width", 24))
        h = int(map_height if map_height is not None else mdef.get("height", 24))
        sx, sy = int(start_pos["x"]), int(start_pos["y"])
        if not (0 <= sx < w and 0 <= sy < h):
            return {}
        b_cells = (
            set(blocked)
            if blocked is not None
            else self.map_blocked_cells(map_id, include_resources=include_resources)
        )
        b_edges = (
            set(blocked_edges)
            if blocked_edges is not None
            else self.map_blocked_edges(map_id)
        )
        dist: dict[tuple[int, int], int] = {(sx, sy): 0}
        q: deque[tuple[int, int]] = deque([(sx, sy)])
        while q:
            cx, cy = q.popleft()
            cd = dist[(cx, cy)]
            for nx, ny in ((cx + 1, cy), (cx, cy + 1), (cx - 1, cy), (cx, cy - 1)):
                if not (0 <= nx < w and 0 <= ny < h):
                    continue
                if (nx, ny) in dist or (nx, ny) in b_cells:
                    continue
                if b_edges and (cx, cy, nx, ny) in b_edges:
                    continue
                dist[(nx, ny)] = cd + 1
                q.append((nx, ny))
        return dist

    def choose_reachable_cells(
        self,
        map_id: str,
        target_pos: dict[str, Any],
        *,
        current_pos: Optional[dict[str, Any]] = None,
        adjacent: bool = False,
        blocked: Optional[set[tuple[int, int]]] = None,
        blocked_edges: Optional[set[tuple[int, int, int, int]]] = None,
        map_width: Optional[int] = None,
        map_height: Optional[int] = None,
        include_resources: bool = True,
        include_npcs: bool = False,
    ) -> list[tuple[int, int]]:
        """Return valid walkable destination cells for `target_pos`, filtered & sorted by BFS reachability."""
        if not isinstance(target_pos, dict) or "x" not in target_pos or "y" not in target_pos:
            return []
        mdef = self.maps.get(str(map_id)) or {}
        w = int(map_width if map_width is not None else mdef.get("width", 24))
        h = int(map_height if map_height is not None else mdef.get("height", 24))
        tx, ty = int(target_pos["x"]), int(target_pos["y"])
        b_cells = (
            set(blocked)
            if blocked is not None
            else self.map_blocked_cells(
                map_id, include_resources=include_resources, include_npcs=include_npcs
            )
        )
        b_edges = (
            set(blocked_edges)
            if blocked_edges is not None
            else self.map_blocked_edges(map_id)
        )

        neighbors = [
            (nx, ny)
            for nx, ny in ((tx, ty - 1), (tx + 1, ty), (tx, ty + 1), (tx - 1, ty))
            if 0 <= nx < w and 0 <= ny < h and (nx, ny) not in b_cells
        ]
        if adjacent:
            candidates = neighbors
        elif 0 <= tx < w and 0 <= ty < h and (tx, ty) not in b_cells:
            candidates = [(tx, ty)] + neighbors
        else:
            candidates = neighbors

        if not candidates:
            return []

        if isinstance(current_pos, dict) and "x" in current_pos and "y" in current_pos:
            reach = self.bfs_reachable_cells(
                map_id,
                current_pos,
                blocked=b_cells,
                blocked_edges=b_edges,
                map_width=w,
                map_height=h,
                include_resources=include_resources,
            )
            reachable = [pt for pt in candidates if pt in reach]
            if not adjacent and (tx, ty) in reachable:
                # Prefer exact target tile when walkable and reachable; else nearest BFS neighbor
                others = sorted([pt for pt in reachable if pt != (tx, ty)], key=lambda pt: (reach[pt], pt[1], pt[0]))
                return [(tx, ty)] + others
            reachable.sort(key=lambda pt: (reach[pt], pt[1], pt[0]))
            return reachable

        return candidates

    def shortest_map_route(
        self,
        start_map: str,
        goal_map: str,
        *,
        start_pos: Optional[dict[str, Any]] = None,
        goal_pos: Optional[dict[str, Any]] = None,
        adjacent: bool = False,
        extra_blocked_by_map: Optional[dict[str, set[tuple[int, int]]]] = None,
    ) -> Optional[list[dict[str, Any]]]:
        """Cell-connectivity-aware BFS across map transitions (avoids disconnected map peninsulas).

        Returns a list of hop dicts `[{"from_map", "to_map", "exit", "dest_pos"}, ...]`,
        `[]` if already on `goal_map` in a component reaching `goal_pos`, or `None` if unreachable.
        """
        if start_map not in self.maps or goal_map not in self.maps:
            return None
        if start_map == goal_map and goal_pos is None:
            return []

        extra_by_map = extra_blocked_by_map or {}
        use_shared_cache = not extra_by_map
        reach_cache: dict[tuple[str, int, int], dict[tuple[int, int], int]] = (
            self._default_reach_cache if use_shared_cache else {}
        )

        def _reach(mid: str, pos: dict[str, Any]) -> dict[tuple[int, int], int]:
            key = (mid, int(pos["x"]), int(pos["y"]))
            cached = reach_cache.get(key)
            if cached is not None:
                return cached
            b_cells = self.map_blocked_cells(
                mid, include_resources=True, extra_blocked=extra_by_map.get(mid)
            )
            res = self.bfs_reachable_cells(mid, pos, blocked=b_cells)
            reach_cache[key] = res
            return res

        def _goal_reached(mid: str, pos: dict[str, Any]) -> bool:
            if mid != goal_map:
                return False
            tgt = goal_pos if isinstance(goal_pos, dict) and "x" in goal_pos and "y" in goal_pos else self.maps[goal_map].get("spawn")
            if not isinstance(tgt, dict) or "x" not in tgt or "y" not in tgt:
                return True
            b_cells = self.map_blocked_cells(
                mid,
                include_resources=True,
                include_npcs=bool(adjacent and goal_pos is not None),
                extra_blocked=extra_by_map.get(mid),
            )
            cands = self.choose_reachable_cells(
                mid,
                tgt,
                current_pos=pos,
                adjacent=bool(adjacent and goal_pos is not None),
                blocked=b_cells,
            )
            return bool(cands)

        init_pos = (
            dict(start_pos)
            if isinstance(start_pos, dict) and "x" in start_pos and "y" in start_pos
            else dict(self.maps[start_map].get("spawn") or {"x": 12, "y": 12})
        )
        if _goal_reached(start_map, init_pos):
            return []

        q: deque[tuple[str, dict[str, Any], list[dict[str, Any]]]] = deque([(start_map, init_pos, [])])
        visited: set[tuple[str, int, int]] = {(start_map, int(init_pos["x"]), int(init_pos["y"]))}

        while q:
            cur_map, cur_pos, hops = q.popleft()
            dist_map = _reach(cur_map, cur_pos)
            for ex in self.maps[cur_map].get("exits", []):
                nxt = ex.get("destinationMapId")
                ex_pos = ex.get("position")
                if not nxt or nxt not in self.maps or not isinstance(ex_pos, dict):
                    continue
                ex_xy = (int(ex_pos["x"]), int(ex_pos["y"]))
                # Exit reachable if its tile or any orthogonal neighbor is BFS-reachable (exits are walkable tiles)
                if ex_xy not in dist_map:
                    continue
                dest_pos = ex.get("destination") or self.maps[nxt].get("spawn") or {"x": 12, "y": 12}
                if not isinstance(dest_pos, dict) or "x" not in dest_pos or "y" not in dest_pos:
                    dest_pos = {"x": 12, "y": 12}
                nxt_state = (str(nxt), int(dest_pos["x"]), int(dest_pos["y"]))
                if nxt_state in visited:
                    continue
                next_hops = hops + [{
                    "from_map": cur_map,
                    "to_map": str(nxt),
                    "exit": ex,
                    "dest_pos": {"x": int(dest_pos["x"]), "y": int(dest_pos["y"])},
                }]
                if _goal_reached(str(nxt), dest_pos):
                    return next_hops
                visited.add(nxt_state)
                q.append((str(nxt), {"x": int(dest_pos["x"]), "y": int(dest_pos["y"])}, next_hops))
        return None

    def shortest_map_path(
        self,
        start_map: str,
        goal_map: str,
        *,
        start_pos: Optional[dict[str, Any]] = None,
        goal_pos: Optional[dict[str, Any]] = None,
        adjacent: bool = False,
    ) -> list[str]:
        """BFS shortest sequence of map IDs from start_map to goal_map (component-aware when walkability loaded)."""
        if start_map == goal_map and goal_pos is None:
            return [start_map]
        if start_map not in self.maps or goal_map not in self.maps:
            return []
        use_cache = (start_pos is None and goal_pos is None and not adjacent)
        if use_cache:
            cached = self._map_path_cache.get((start_map, goal_map))
            if cached is not None:
                return list(cached)
        if self.map_walkability or start_pos is not None or goal_pos is not None:
            route = self.shortest_map_route(
                start_map,
                goal_map,
                start_pos=start_pos,
                goal_pos=goal_pos,
                adjacent=adjacent,
            )
            if route is not None:
                res = [start_map] + [h["to_map"] for h in route]
                if use_cache:
                    self._map_path_cache[(start_map, goal_map)] = list(res)
                return res
            if start_map == goal_map:
                return []
        # Fallback: pure map-graph BFS (for synthetic test catalogs without destination coords)
        if start_map == goal_map:
            return [start_map]
        q: deque[list[str]] = deque([[start_map]])
        seen = {start_map}
        while q:
            path = q.popleft()
            cur = path[-1]
            for ex in self.maps[cur].get("exits", []):
                nxt = ex.get("destinationMapId")
                if not nxt or nxt in seen or nxt not in self.maps:
                    continue
                if nxt == goal_map:
                    return path + [nxt]
                seen.add(nxt)
                q.append(path + [nxt])
        return []

    def map_hops(self, start_map: str, goal_map: str) -> int:
        p = self.shortest_map_path(start_map, goal_map)
        return len(p) - 1 if p else 999

    def maps_spawning_monster(self, monster_id: str) -> list[str]:
        return [
            mid for mid, m in self.maps.items()
            if monster_id in m.get("spawns", [])
        ]

    def find_entity_location(self, entity_id: str) -> Optional[tuple[str, dict[str, Any]]]:
        """Locate an NPC, lantern, vestige, service, workshop, or exit across all maps."""
        for mid, m in self.maps.items():
            for bucket in ("npcs", "workshops", "services", "resources", "exits"):
                for ent in m.get(bucket, []):
                    if ent.get("id") == entity_id:
                        return mid, ent
        return None

    def find_workshop(
        self, profession_id: str, prefer_outdoor: bool = True,
        preferred_maps: Optional[list[str]] = None,
    ) -> Optional[tuple[str, dict[str, Any]]]:
        """Find a workshop for profession_id: prefer outdoor/preferred maps, then DG-* interiors."""
        target = str(profession_id).lower()
        pref = [str(m) for m in (preferred_maps or ["LW-H0"])]
        pref_rank = {m: idx for idx, m in enumerate(pref)}
        outdoor: list[tuple[str, dict[str, Any]]] = []
        indoor: list[tuple[str, dict[str, Any]]] = []
        for mid, m in self.maps.items():
            for ws in m.get("workshops", []):
                if str(ws.get("professionId", "")).lower() != target:
                    continue
                if str(mid).upper().startswith("DG-"):
                    indoor.append((mid, ws))
                else:
                    outdoor.append((mid, ws))
        outdoor.sort(key=lambda item: (0 if item[0] in pref_rank else 1, pref_rank.get(item[0], 999)))
        indoor.sort(key=lambda item: (0 if item[0] in pref_rank else 1, pref_rank.get(item[0], 999)))
        order = outdoor + indoor if prefer_outdoor else indoor + outdoor
        return order[0] if order else None

    def find_service(
        self, service_id: str, preferred_maps: Optional[list[str]] = None,
    ) -> Optional[tuple[str, dict[str, Any]]]:
        """Find an outdoor service entity such as dawnglass-bank / dawnglass-market."""
        pref = [str(m) for m in (preferred_maps or ["LW-H0"])]
        found: list[tuple[str, dict[str, Any]]] = []
        for mid in pref + [m for m in self.maps if m not in pref]:
            for svc in self.maps.get(mid, {}).get("services", []):
                if svc.get("id") == service_id:
                    found.append((mid, svc))
        return found[0] if found else None

    def find_exit_to(
        self, destination_map_id: str, from_map: Optional[str] = None,
    ) -> Optional[tuple[str, dict[str, Any]]]:
        """Find an exit (map_id, exit_dict) whose destinationMapId matches."""
        mids = [from_map] if from_map else []
        mids += [m for m in self.maps if m not in mids]
        for mid in mids:
            if not mid or mid not in self.maps:
                continue
            for ex in self.maps[mid].get("exits", []):
                if ex.get("destinationMapId") == destination_map_id:
                    return mid, ex
        return None

    def maps_with_resource(self, resource_id: str) -> list[str]:
        return [
            mid for mid, m in self.maps.items()
            if any(r.get("resourceId") == resource_id for r in m.get("resources", []))
        ]

    def resource_spec(self, resource_id: str) -> Optional[dict[str, Any]]:
        return self._resource_specs.get(str(resource_id))

    def profession_level(self, char: dict[str, Any], profession_id: str) -> int:
        profs = char.get("professions")
        if isinstance(profs, dict):
            p = profs.get(profession_id) or {}
            return int(p.get("level") or 1)
        for p in profs or []:
            if isinstance(p, dict) and p.get("id") == profession_id:
                return int(p.get("level") or 1)
        return 1

    def recipe_for_item(self, item_id: str) -> Optional[dict[str, Any]]:
        r = self.recipes.get(str(item_id))
        if r:
            return r
        for rec in self.recipes.values():
            if str(rec.get("resultItemId") or "") == str(item_id):
                return rec
        return None

    def workshop_for_profession(self, profession_id: str) -> Optional[tuple[str, dict[str, Any]]]:
        ws = self.find_workshop(profession_id, prefer_outdoor=True)
        if ws:
            return ws
        prof = self.professions.get(profession_id) or {}
        wsid = str(prof.get("workshopId") or "")
        for mid, m in self.maps.items():
            for w in m.get("workshops") or []:
                if w.get("id") == wsid:
                    return mid, w
        return None

    def hydrate_quests(self, quest_progress: list[Any]) -> list[dict[str, Any]]:
        """Mirror frontend `c(e)` in `api-2OfxS1yM.js`: hydrate `questProgress` tuples using catalog."""
        out: list[dict[str, Any]] = []
        for entry in quest_progress or []:
            if not isinstance(entry, (list, tuple)) or len(entry) < 3:
                continue
            qid, status, counts = entry[0], entry[1], entry[2]
            qdef = self.quests.get(str(qid))
            if not qdef:
                continue
            objs = []
            for idx, obj in enumerate(qdef.get("objectives", [])):
                cur = int(counts[idx]) if isinstance(counts, (list, tuple)) and idx < len(counts) else 0
                objs.append({**obj, "current": cur})
            out.append({**qdef, "status": str(status), "objectives": objs})
        return out


# ---------------------------------------------------------------------------
# Battle Grid Geometry & Line-of-Sight (`src-BSBVqGDp.js` exact Bresenham)
# ---------------------------------------------------------------------------

def has_line_of_sight(
    src: dict[str, int],
    dst: dict[str, int],
    barriers: list[dict[str, int]],
    occupied: Optional[set[tuple[int, int]]] = None,
) -> bool:
    """Exact Bresenham LOS matching `B()` in `src-BSBVqGDp.js`."""
    x0, y0 = int(src["x"]), int(src["y"])
    x1, y1 = int(dst["x"]), int(dst["y"])
    dx = abs(x1 - x0)
    dy = abs(y1 - y0)
    sx = 1 if x0 < x1 else -1
    sy = 1 if y0 < y1 else -1
    err = dx - dy
    blocked = {(int(b["x"]), int(b["y"])) for b in (barriers or [])}
    if occupied:
        blocked |= occupied
    cx, cy = x0, y0
    while not (cx == x1 and cy == y1):
        e2 = 2 * err
        if e2 > -dy:
            err -= dy
            cx += sx
        if e2 < dx:
            err += dx
            cy += sy
        if not (cx == x1 and cy == y1) and (cx, cy) in blocked:
            return False
    return True


def battle_reachable_cells(
    start: dict[str, int],
    max_mp: int,
    blocked: set[tuple[int, int]],
    min_x: int = -4,
    min_y: int = -4,
    width: int = 20,
    height: int = 20,
) -> dict[tuple[int, int], int]:
    """BFS reachable cells within `max_mp` steps avoiding barriers and occupied units."""
    sx, sy = int(start["x"]), int(start["y"])
    if max_mp <= 0:
        return {}
    dist: dict[tuple[int, int], int] = {(sx, sy): 0}
    q: deque[tuple[int, int]] = deque([(sx, sy)])
    max_x = min_x + width
    max_y = min_y + height
    while q:
        x, y = q.popleft()
        d = dist[(x, y)]
        if d >= max_mp:
            continue
        for nx, ny in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
            if not (min_x <= nx < max_x and min_y <= ny < max_y):
                continue
            if (nx, ny) in blocked or (nx, ny) in dist:
                continue
            dist[(nx, ny)] = d + 1
            q.append((nx, ny))
    dist.pop((sx, sy), None)
    return dist


# ---------------------------------------------------------------------------
# Combat Math & Damage Formulas (exact from `src-BSBVqGDp.js`)
# ---------------------------------------------------------------------------

def compute_spell_damage(
    base_damage: int,
    element_stat: int,
    power_stat: int,
    target_resistance: int,
    spell_rank: int = 1,
    moving_sight_bonus: bool = False,
    boss_mod: float = 1.0,
) -> int:
    """Exact damage formula from `src-BSBVqGDp.js` + rank scaling from `src-xZgoGLBe.js`."""
    scaled_base = round(base_damage * (1.0 + (max(1, min(5, spell_rank)) - 1) * 0.2))
    raw = math.floor(scaled_base * (100 + element_stat + power_stat) / 100.0)
    if moving_sight_bonus:
        raw = math.floor(raw * 1.10)
    final = math.floor(raw * (1.0 - target_resistance / 100.0) * boss_mod)
    return max(1, final)


def energy_loss_on_defeat(level: int) -> int:
    """Exact rule: -50 Energy below Lv 11, -100 Energy at Lv 11+; winning costs 0."""
    return 50 if level < 11 else 100


def dismantle_dust_yield(rarity: str, item_level: int) -> int:
    """Exact Memory Dust yield when dismantling equipment (`ForgeWorkshop-D7Cry_4a.js`)."""
    r = rarity.lower()
    if r not in DISMANTLE_DUST_TABLE:
        return 0
    lv = max(1, int(item_level))
    tier_idx = max(0, math.ceil(lv / 10.0) - 1)
    base = DISMANTLE_DUST_TABLE[r][min(tier_idx, 2)]
    extra_per_tier = {"common": 1, "uncommon": 2, "rare": 5}[r]
    return base + max(0, tier_idx - 2) * extra_per_tier


def market_listing_fee(price_gold: int, fee_rate: float = 0.01) -> int:
    """Exact Market upfront non-refundable fee: ceil(1%), minimum 1 gold."""
    if price_gold <= 0:
        return 0
    return max(1, math.ceil(price_gold * fee_rate))


# ---------------------------------------------------------------------------
# Strategy Decision Engine
# ---------------------------------------------------------------------------

def effective_item_stats(
    item: dict[str, Any],
    item_def: Optional[dict[str, Any]] = None,
) -> dict[str, float]:
    """Extract complete effective stats for an equipment instance, including equipmentRoll affixes."""
    direct = item.get("stats") or item.get("bonuses")
    if isinstance(direct, dict) and direct:
        return {str(k): float(v or 0) for k, v in direct.items()}
    merged: dict[str, float] = {}
    base = (item_def or {}).get("bonuses") or {}
    if isinstance(base, dict):
        for k, v in base.items():
            merged[str(k)] = merged.get(str(k), 0.0) + float(v or 0)
    roll = item.get("equipmentRoll") or {}
    if isinstance(roll, dict):
        implicit = roll.get("implicit")
        if isinstance(implicit, dict):
            for k, v in implicit.items():
                merged[str(k)] = merged.get(str(k), 0.0) + float(v or 0)
        for aff in roll.get("affixes") or []:
            if isinstance(aff, dict) and aff.get("stat"):
                sk = str(aff["stat"]).lower()
                merged[sk] = merged.get(sk, 0.0) + float(aff.get("value") or 0)
    return merged


def resolve_own_player_unit(
    battle_state: dict[str, Any],
    char_id: Optional[str] = None,
) -> Optional[dict[str, Any]]:
    """Return the player unit owned by `char_id` in a battle snapshot.

    Matches the frontend protocol (`units["player:" + char.id] ?? units.player`
    or `unit.ownerCharacterId == char.id`). When `char_id` is supplied, never
    falls back to another player's `player:<other_uuid>` unit in co-op/stale
    battles so commands cannot trigger HTTP 403 BATTLE_UNIT_OWNERSHIP.
    """
    units = battle_state.get("units")
    if not isinstance(units, dict) or not units:
        return None
    if char_id:
        cid = str(char_id).strip()
        exact_key = f"player:{cid}"
        exact = units.get(exact_key)
        if isinstance(exact, dict):
            return exact
        for u in units.values():
            if not isinstance(u, dict):
                continue
            uid = str(u.get("id") or "")
            owner = str(u.get("ownerCharacterId") or u.get("characterId") or "")
            if uid == exact_key or (owner and owner == cid):
                return u
        # Legacy single-player / test snapshot keyed literally as "player" without conflicting owner
        legacy = units.get("player")
        if isinstance(legacy, dict):
            owner = str(legacy.get("ownerCharacterId") or legacy.get("characterId") or "")
            uid = str(legacy.get("id") or "player")
            if (not owner or owner == cid) and uid in ("player", exact_key):
                return legacy
        return None
    # Legacy callers without char_id (existing unit tests)
    if isinstance(units.get("player"), dict):
        return units["player"]
    alive_player = next(
        (u for u in units.values() if isinstance(u, dict) and u.get("team") == "player" and u.get("alive")),
        None,
    )
    if alive_player is not None:
        return alive_player
    return next(
        (u for u in units.values() if isinstance(u, dict) and u.get("team") == "player"),
        None,
    )


ROAMING_MONSTER_FAMILY_PREFIXES: tuple[str, ...] = ("hushhorn", "barkmaw", "glasswing")
_ROAMING_ENC_ID_RE = re.compile(r"^roaming-([a-z0-9_]+)-[a-z]{2,4}-[a-z0-9]+(?:-\d+)?$")


def monster_family(monster_id: str) -> str:
    """Map a monster id to its canonical family (e.g. hushhorn_grazer -> hushhorn, pale_witness -> pale_witness)."""
    mid = str(monster_id or "").strip().lower()
    if not mid:
        return ""
    for prefix in ROAMING_MONSTER_FAMILY_PREFIXES:
        if mid == prefix or mid.startswith(f"{prefix}_"):
            return prefix
    return mid


def extract_roaming_monster_id(encounter_id: str) -> str:
    """Extract `<monster>` from a roaming encounter id (`roaming-<monster>-<map>-<n>`)."""
    eid = str(encounter_id or "").strip().lower()
    if not eid:
        return ""
    m = _ROAMING_ENC_ID_RE.match(eid)
    return m.group(1) if m else ""


def encounter_group_families(group: dict[str, Any]) -> list[str]:
    """Return deduplicated monster families represented by an overland encounter group."""
    fams: list[str] = []
    seen: set[str] = set()
    candidates: list[str] = [str(e) for e in (group.get("enemyEncounterTypes") or []) if e]
    if group.get("encounterType"):
        candidates.append(str(group["encounterType"]))
    from_id = extract_roaming_monster_id(str(group.get("id") or ""))
    if from_id:
        candidates.append(from_id)
    for c in candidates:
        fam = monster_family(c)
        if fam and fam not in seen:
            seen.add(fam)
            fams.append(fam)
    return fams


def encounter_group_signature(group: dict[str, Any], map_id: Optional[str] = None) -> str:
    """Canonical signature for an overland encounter group (`mapId|sorted_enemies`)."""
    m = str(map_id or group.get("mapId") or "").strip()
    enemies = [str(e) for e in (group.get("enemyEncounterTypes") or []) if e]
    if not enemies and group.get("encounterType"):
        cnt = max(1, int(group.get("size") or 1))
        enemies = [str(group["encounterType"])] * cnt
    enemies.sort()
    body = ",".join(enemies)
    return f"{m}|{body}" if (m and body) else body


def is_encounter_blacklisted(
    group: dict[str, Any],
    blacklisted_keys: Optional[set[str]],
    map_id: Optional[str] = None,
) -> bool:
    """Return True if encounter id, group signature, or (map_id, monster_family) matches active loss blacklist."""
    if not blacklisted_keys:
        return False
    eid = str(group.get("id") or "").strip()
    if eid and (eid in blacklisted_keys or f"id:{eid}" in blacklisted_keys):
        return True
    sig = encounter_group_signature(group, map_id=map_id)
    if sig and (sig in blacklisted_keys or f"sig:{sig}" in blacklisted_keys):
        return True
    m = str(map_id or group.get("mapId") or "").strip()
    if m:
        m_up = m.upper()
        for fam in encounter_group_families(group):
            if f"fam:{m}|{fam}" in blacklisted_keys or f"fam:{m_up}|{fam}" in blacklisted_keys:
                return True
    return False


class StrategyEngine:
    """Pure decision engine for hunting, build respec, survival, quests, combat, and economy."""

    def __init__(
        self,
        catalog: GameCatalog,
        combat_policy: Optional[CombatPolicy] = None,
        economy_policy: Optional[EconomyPolicy] = None,
    ):
        self.catalog = catalog
        self.combat = combat_policy or CombatPolicy()
        self.economy = economy_policy or EconomyPolicy()

    def recommended_element_for_level(self, level: int) -> str:
        for b in PROGRESSION_BRACKETS:
            if b["min_level"] <= level <= b["max_level"]:
                return b["recommended_element"]
        return "earth"

    def should_respec_attributes(
        self,
        level: int,
        current_attrs: dict[str, int],
        *,
        target_element: Optional[str] = None,
        min_vitality_points: int = 0,
        max_vitality_ratio: float = 0.45,
        preserve_vitality: bool = False,
    ) -> Optional[dict[str, int]]:
        """Recommend free mono-element respec when element mismatches bracket or vitality needs lift."""
        target_elem = target_element or self.recommended_element_for_level(level)
        total_pts = sum(int(v) for v in current_attrs.values())
        if total_pts <= 0:
            return None
        base_vit = max(0, round(total_pts * 0.20))
        req_vit = max(0, int(min_vitality_points or 0))
        cur_vit = int(current_attrs.get("vitality", 0))
        max_vit = max(base_vit, int(math.floor(total_pts * max(0.20, min(0.50, float(max_vitality_ratio))))))
        floor_vit = max(base_vit, min(req_vit, max_vit))
        if preserve_vitality:
            floor_vit = max(floor_vit, min(cur_vit, max_vit))
        vit_pts = floor_vit
        elem_pts = total_pts - vit_pts
        cur_elem = int(current_attrs.get(target_elem, 0))
        min_elem_ratio = 0.65 if vit_pts <= base_vit else max(0.50, (elem_pts / total_pts) - 0.12)
        needs_elem_respec = cur_elem < int(total_pts * min_elem_ratio)
        needs_vit_respec = req_vit > base_vit and (cur_vit + 2 < min(req_vit, max_vit))
        if needs_elem_respec or needs_vit_respec:
            new_attrs = {"earth": 0, "fire": 0, "air": 0, "water": 0, "vitality": vit_pts}
            new_attrs[target_elem] = elem_pts
            return new_attrs
        return None

    def plan_attribute_allocation(
        self,
        level: int,
        current_attrs: dict[str, int],
        unspent_points: int,
        *,
        target_element: Optional[str] = None,
        min_vitality_points: int = 0,
        max_vitality_ratio: float = 0.45,
        preserve_vitality: bool = False,
    ) -> tuple[bool, Optional[dict[str, int]]]:
        """Return `(needs_reset, new_attrs_dict)` to allocate unspent points or switch mono-element."""
        respec = self.should_respec_attributes(
            level,
            current_attrs,
            target_element=target_element,
            min_vitality_points=min_vitality_points,
            max_vitality_ratio=max_vitality_ratio,
            preserve_vitality=preserve_vitality,
        )
        target_elem = target_element or self.recommended_element_for_level(level)
        cur_vit = int(current_attrs.get("vitality", 0))
        if respec is not None:
            # Include any unspent points in the reset allocation
            total = sum(int(v) for v in current_attrs.values()) + max(0, int(unspent_points))
            base_vit = max(0, round(total * 0.20))
            req_vit = max(0, int(min_vitality_points or 0))
            max_vit = max(base_vit, int(math.floor(total * max(0.20, min(0.50, float(max_vitality_ratio))))))
            vit_pts = max(base_vit, min(req_vit, max_vit))
            if preserve_vitality:
                vit_pts = max(vit_pts, min(cur_vit, max_vit))
            elem_pts = total - vit_pts
            new_attrs = {"earth": 0, "fire": 0, "air": 0, "water": 0, "vitality": vit_pts}
            new_attrs[target_elem] = elem_pts
            return True, new_attrs

        unspent = max(0, int(unspent_points))
        if unspent <= 0:
            return False, None

        base = {k: int(current_attrs.get(k, 0)) for k in ("earth", "fire", "air", "water", "vitality")}
        total = sum(base.values()) + unspent
        base_vit = max(0, round(total * 0.20))
        req_vit = max(0, int(min_vitality_points or 0))
        max_vit = max(base_vit, int(math.floor(total * max(0.20, min(0.50, float(max_vitality_ratio))))))
        desired_vit = max(base_vit, min(req_vit, max_vit))
        if preserve_vitality:
            desired_vit = max(desired_vit, min(cur_vit, max_vit))
        add_vit = min(unspent, max(0, desired_vit - base["vitality"]))
        add_elem = unspent - add_vit
        base["vitality"] += add_vit
        base[target_elem] += add_elem
        return False, base

    def choose_spell_to_upgrade(
        self,
        known_spell_ids: list[str],
        spell_ranks: dict[str, int],
        primary_element: str,
        spell_points: int,
    ) -> Optional[str]:
        """Pick highest-priority mono-element damage spell to rank up when spellPoints >= rank.

        Exact DawnGlass rule (`index-CqfobW-O.js`): upgrading a spell from rank `r` to `r+1`
        costs `r` Spell Points (1->2 costs 1, 2->3 costs 2, 3->4 costs 3, 4->5 costs 4).
        If our highest-priority known spell is below max rank (5) but needs more SP, we save
        points for it rather than failing with 422 INSUFFICIENT_SPELL_POINTS.
        """
        if spell_points <= 0:
            return None
        priority = (
            ["farstrider_thorn_volley", "farstrider_briar_pin", "farstrider_fleet_arrow"]
            if primary_element == "earth"
            else ["farstrider_fleet_arrow", "farstrider_windfall_execution", "farstrider_briar_pin", "farstrider_thorn_volley"]
        )
        for sid in priority:
            if sid not in known_spell_ids:
                continue
            rank = max(1, int(spell_ranks.get(sid, 1)))
            if rank >= 5:
                continue
            # Exact cost to upgrade from `rank` to `rank + 1` is `rank` Spell Points
            if spell_points >= rank:
                return sid
            # Save points for our top priority spell instead of spamming 422 or wasting on lower-priority spells
            return None
        return None

    def choose_hunting_spot(
        self,
        level: int,
        current_map: str = "LW-H0",
        primary_element: Optional[str] = None,
        *,
        char: Optional[dict[str, Any]] = None,
        blacklisted_keys: Optional[set[str]] = None,
        exclude_ids: Optional[set[str]] = None,
        consecutive_losses: int = 0,
        blocked_targets: Optional[set[tuple[str, str]]] = None,
        blocked_maps: Optional[set[str]] = None,
        now_ms: Optional[int] = None,
        allow_unsafe_fallback: bool = True,
        allow_lower_level_fallback: bool = True,
    ) -> Optional[HuntingPlan]:
        """Choose highest-efficiency safe hunting spot matching level & element weakness, avoiding blacklisted/blocked targets.

        V3.1: First searches the character's optimal level band `[max(1, level - 8), level + delta]`.
        If every target in that band is currently unsafe/blacklisted/blocked and `allow_lower_level_fallback=True`,
        performs a second safe pass over lower-level monsters `[1, level - 9]` using the exact same risk model
        (`is_encounter_group_safe`, blacklists, boss cap) before falling back to gather or idle.
        """
        elem = primary_element or self.recommended_element_for_level(level)
        bracket = PROGRESSION_BRACKETS[-1]
        for b in PROGRESSION_BRACKETS:
            if b["min_level"] <= level <= b["max_level"]:
                bracket = b
                break

        blocked_tgts = blocked_targets or set()
        blocked_mps = blocked_maps or set()
        now_t = int(time.time() * 1000) if now_ms is None else now_ms

        max_safe_lv = level + self.combat.max_level_delta_above_player
        candidates = list(bracket["target_monsters"])
        # Always consider all non-boss monsters within safe level band as fallback
        for mid, mon in self.catalog.monsters.items():
            if mid not in candidates and mon.get("hp", 9999) <= 450 and mon.get("level", 99) <= max_safe_lv:
                candidates.append(mid)

        def _pick_best_in_band(
            min_lv: int,
            max_lv: int,
            *,
            lower_tier_fallback: bool = False,
        ) -> Optional[HuntingPlan]:
            best_score = -1.0
            best_plan: Optional[HuntingPlan] = None
            for mon_id in candidates:
                mon = self.catalog.monsters.get(mon_id)
                if not mon:
                    continue
                mon_lv = int(mon.get("level", 99))
                if mon_lv > max_lv or mon_lv < min_lv:
                    continue
                spawn_maps = [
                    m for m in self.catalog.maps_spawning_monster(mon_id)
                    if self.catalog.map_hops(current_map, m) < 999
                ]
                if not spawn_maps:
                    continue

                # Filter spawn maps against live encounter safety, blacklists, and temporary blocks
                viable_live: list[str] = []
                viable_live_min_size: dict[str, int] = {}
                viable_unknown: list[str] = []
                for m in spawn_maps:
                    if m in blocked_mps or (m, mon_id) in blocked_tgts:
                        continue
                    if char is not None:
                        ev = self.evaluate_map_encounters(
                            char,
                            m,
                            target_monster_id=mon_id,
                            now_ms=now_t,
                            exclude_ids=exclude_ids,
                            blacklisted_keys=blacklisted_keys,
                            consecutive_losses=consecutive_losses,
                            primary_element=elem,
                        )
                        if ev["known"]:
                            if ev["safe_matching"]:
                                viable_live.append(m)
                                viable_live_min_size[m] = min(
                                    len(g.get("enemyEncounterTypes") or [g.get("encounterType")])
                                    for g in ev["safe_matching"]
                                )
                            continue
                    if self._is_target_signature_fully_blacklisted(
                        m, mon_id, level, blacklisted_keys, consecutive_losses=consecutive_losses
                    ):
                        continue
                    viable_unknown.append(m)

                viable_maps = viable_live + viable_unknown
                if not viable_maps:
                    continue

                hp = max(1, int(mon.get("hp", 1)))
                gold = float(mon.get("gold", 0))
                xp = float(mon.get("xp", 0))
                gold_per_hp = gold / hp
                xp_per_hp = xp / hp
                res = int(mon.get("resistances", {}).get(elem, 0))
                elem_mult = 1.0 - (res / 100.0)

                if lower_tier_fallback:
                    # Prefer maps with confirmed live safe solo/duo groups, then nearest hops
                    pool = viable_live or viable_maps
                    chosen_map = min(
                        pool,
                        key=lambda m: (
                            viable_live_min_size.get(m, 2),
                            self.catalog.map_hops(current_map, m),
                        ),
                    )
                    hops = self.catalog.map_hops(current_map, chosen_map)
                    live_bonus = 1.15 if chosen_map in viable_live else 1.0
                    min_sz = viable_live_min_size.get(chosen_map, 2)
                    size_safety_mult = 1.25 if min_sz <= 1 else (1.0 if min_sz == 2 else 0.70)
                    # Favor higher-level safe lower-tier targets (e.g. Amberhollow over Lv1 starter)
                    lv_proximity = 0.35 + 0.65 * (float(mon_lv) / float(max(1, level)))
                    score = (
                        (gold_per_hp * 10.0 + xp_per_hp * 0.35)
                        * elem_mult
                        * lv_proximity
                        * size_safety_mult
                        * live_bonus
                        / (1.0 + 0.03 * min(hops, 20))
                    )
                    b_name = f"Safe Lower-Tier Fallback ({bracket['name']})"
                else:
                    # Prefer bracket preferred_maps (and maps with confirmed live safe target) nearest to current_map
                    preferred_live = [m for m in bracket["preferred_maps"] if m in viable_live]
                    preferred_viable = [m for m in bracket["preferred_maps"] if m in viable_maps]
                    pool = preferred_live or preferred_viable or viable_live or viable_maps
                    chosen_map = min(
                        pool,
                        key=lambda m: self.catalog.map_hops(current_map, m),
                    )
                    hops = self.catalog.map_hops(current_map, chosen_map)
                    in_bracket_bonus = 1.35 if mon_id in bracket["target_monsters"] else 1.0
                    live_bonus = 1.05 if chosen_map in viable_live else 1.0
                    score = (
                        (gold_per_hp * 10.0 + xp_per_hp * 0.35)
                        * elem_mult
                        * in_bracket_bonus
                        * live_bonus
                        / (1.0 + 0.03 * min(hops, 20))
                    )
                    b_name = bracket["name"]

                if score > best_score:
                    best_score = score
                    best_plan = HuntingPlan(
                        bracket_name=b_name,
                        recommended_element=elem,
                        target_monster_id=mon_id,
                        target_map_id=chosen_map,
                        gold_per_hp=round(gold_per_hp, 4),
                        xp_per_hp=round(xp_per_hp, 4),
                        expected_element_bonus_pct=-res,
                    )
            return best_plan

        primary_min_lv = max(1, level - 8)
        best_plan = _pick_best_in_band(primary_min_lv, max_safe_lv, lower_tier_fallback=False)
        if best_plan is None and allow_lower_level_fallback and primary_min_lv > 1:
            best_plan = _pick_best_in_band(1, primary_min_lv - 1, lower_tier_fallback=True)

        if best_plan is None:
            if not allow_unsafe_fallback:
                return None
            # Ultimate safe fallback for legacy callers: MW-01 Mossling
            return HuntingPlan(
                bracket_name="Mosswake Safe Fallback",
                recommended_element=elem,
                target_monster_id="mossling",
                target_map_id="MW-01",
                gold_per_hp=round(3 / 44, 4),
                xp_per_hp=round(55 / 44, 4),
                expected_element_bonus_pct=0,
            )
        return best_plan

    def evaluate_survival(
        self,
        hp: int,
        max_hp: int,
        energy: int,
        level: int,
        current_map: str,
        inventory_counts: dict[str, int],
        *,
        hp_meal_reserve: int = 0,
    ) -> SurvivalDecision:
        """Enforce zero-death / zero-energy-loss discipline before every fight."""
        max_hp = max(1, max_hp)
        hp_ratio = hp / max_hp
        fountain_map = self.catalog.fountain["mapId"]
        hops_to_fountain = self.catalog.map_hops(current_map, fountain_map)

        # Energy safety buffer check (defeat costs 50 or 100 energy)
        min_energy = max(self.combat.min_energy_to_fight, energy_loss_on_defeat(level) * 2)
        if energy < min_energy:
            for item_id, _gain, _req_lv in ENERGY_MEALS:
                if inventory_counts.get(item_id, 0) > 0:
                    return SurvivalDecision(
                        action="eat_energy_meal",
                        reason=f"Energy {energy} < safety buffer {min_energy}; consuming {item_id}",
                        item_id=item_id,
                    )
            return SurvivalDecision(
                action="rest_energy",
                reason=f"Energy {energy} < safety buffer {min_energy} and no Energy meals; resting (2/min regen)",
            )

        # HP check before starting combat
        if hp_ratio < self.combat.min_hp_ratio_before_fight:
            # Free Fountain healing if close to LW-H0
            if hops_to_fountain <= self.combat.prefer_fountain_when_hops_leq:
                return SurvivalDecision(
                    action="heal_fountain",
                    reason=f"HP {hp}/{max_hp} ({hp_ratio:.0%}) < {self.combat.min_hp_ratio_before_fight:.0%}; free Fountain ({hops_to_fountain} hops)",
                    target_map_id=fountain_map,
                )
            # Otherwise eat cheapest suitable HP meal (respecting dungeon HP meal reserve)
            reserve = max(0, int(hp_meal_reserve or 0))
            total_hp_meals = sum(max(0, int(inventory_counts.get(mid, 0))) for mid, _, _ in HP_MEALS)
            if total_hp_meals > reserve:
                missing_hp = max_hp - hp
                for item_id, heal_amt, _req_lv in HP_MEALS:
                    if inventory_counts.get(item_id, 0) > 0 and (heal_amt >= missing_hp * 0.4 or item_id == "silverfin_chowder"):
                        return SurvivalDecision(
                            action="eat_hp_meal",
                            reason=f"HP {hp}/{max_hp} ({hp_ratio:.0%}) low away from town; eating {item_id} (+{heal_amt} HP)",
                            item_id=item_id,
                        )
            # Fall back to walking back to free Fountain instead of risking death or burning dungeon chowder reserve!
            return SurvivalDecision(
                action="heal_fountain",
                reason=f"HP {hp}/{max_hp} low and no spare HP meals above reserve; returning to Fountain to guarantee 0 deaths",
                target_map_id=fountain_map,
            )

        return SurvivalDecision(action="fight", reason=f"Safe to fight (HP {hp}/{max_hp}, Energy {energy})")

    def next_priority_quest(
        self,
        level: int,
        completed_quest_ids: set[str],
        active_quest_ids: set[str],
    ) -> Optional[dict[str, Any]]:
        """Pick next Mosswake/Amberhollow/Pale Boughs quest in optimal gold progression order."""
        # Continue active quests first (prefer main quests, then lowest level)
        active = [
            self.catalog.quests[qid]
            for qid in active_quest_ids
            if qid in self.catalog.quests
        ]
        if active:
            active.sort(key=lambda q: (0 if q.get("category") == "main" else 1, q.get("level", 99)))
            return active[0]

        # Otherwise find best available quest whose prerequisites are completed
        avail = []
        for qid, q in self.catalog.quests.items():
            if qid in completed_quest_ids or qid in active_quest_ids:
                continue
            if int(q.get("level", 99)) > level + 1:
                continue
            reqs = q.get("requires", [])
            if all(r in completed_quest_ids for r in reqs):
                avail.append(q)

        if not avail:
            return None
        # Prioritize Mosswake main chain (~875g + starter gear + Rootglass key), then highest gold/level
        avail.sort(
            key=lambda q: (
                0 if q.get("category") == "main" else 1,
                int(q.get("level", 99)),
                -int(q.get("rewards", {}).get("gold", 0)),
            )
        )
        return avail[0]

    def max_safe_group_size(self, level: int, consecutive_losses: int = 0) -> int:
        """Conservative group size limit to uphold zero-death discipline.

        Capped at <=2 through Lv10 (3-mob packs like 3x Wickroot at MW-05 are lethal
        at Lv8-10), <=3 through Lv23, conditionally <=4 at Lv>=24 (subject to strict
        over-level/no-healer/low-resist/eff-HP guards in is_encounter_group_safe),
        and tightened further after recent defeats.
        """
        size4_min_lv = int(getattr(self.combat, "high_level_group_size4_min_level", 24))
        if level <= 3:
            cap = 1
        elif level <= 10:
            cap = 2
        elif level >= size4_min_lv:
            cap = 4
        else:
            cap = 3
        if consecutive_losses >= 1:
            cap = min(cap, 2 if level >= 4 else 1)
        if consecutive_losses >= 2:
            cap = 1
        return cap

    def _is_target_signature_fully_blacklisted(
        self,
        map_id: str,
        monster_id: str,
        player_level: int,
        blacklisted_keys: Optional[set[str]],
        consecutive_losses: int = 0,
    ) -> bool:
        """Return True when monster family or every pure-monster pack signature up to max_safe_group_size is blacklisted."""
        if not blacklisted_keys or not map_id or not monster_id:
            return False
        fam = monster_family(monster_id)
        if fam and (
            f"fam:{map_id}|{fam}" in blacklisted_keys
            or f"fam:{str(map_id).upper()}|{fam}" in blacklisted_keys
        ):
            return True
        max_sz = self.max_safe_group_size(player_level, consecutive_losses=consecutive_losses)
        for sz in range(1, max_sz + 1):
            sig = f"{map_id}|{','.join([monster_id] * sz)}"
            if sig not in blacklisted_keys and f"sig:{sig}" not in blacklisted_keys:
                return False
        return True

    @staticmethod
    def _is_healer_monster(mon: dict[str, Any]) -> bool:
        for ab in mon.get("abilities") or []:
            low = str(ab).lower()
            if any(k in low for k in ("mend", "hymn", "heal", "sip", "dew")):
                return True
        return False

    @staticmethod
    def _is_dangerous_multi_mob_ability_monster(mon: dict[str, Any]) -> bool:
        """Return True if monster has AoE/hazard/poison/shield-lockdown abilities dangerous in multi-mob packs."""
        danger_tokens = (
            "sweep", "pool", "burst", "spill", "roots", "guard", "shield",
            "seal path", "rooted stance", "mute call", "hollow verse", "dissonance",
            "erase line", "rewrite ground", "poison", "venom", "toxic", "acid",
        )
        for ab in mon.get("abilities") or []:
            low = str(ab).lower()
            if any(k in low for k in danger_tokens):
                return True
        return False

    def encounter_group_effective_hp(
        self,
        enemies: list[str],
        primary_element: Optional[str] = None,
    ) -> float:
        """Estimate resistance- and healer-adjusted effective HP threat of an encounter group."""
        total = 0.0
        healer_bonus = float(getattr(self.combat, "healer_multi_mob_threat_bonus", 0.30))
        multi = len(enemies) >= 2
        for mid in enemies:
            mon = self.catalog.monsters.get(mid) or {}
            hp = float(mon.get("hp") or 0)
            if primary_element:
                res = int((mon.get("resistances") or {}).get(primary_element, 0))
                mult = max(0.5, 1.0 - (res / 100.0))
                eff = hp / mult
            else:
                eff = hp
            if multi and self._is_healer_monster(mon):
                eff *= (1.0 + healer_bonus)
            total += eff
        return round(total, 2)

    def is_high_threat_encounter(
        self,
        group: dict[str, Any],
        player_level: int,
        *,
        primary_element: Optional[str] = None,
        player_max_hp: Optional[int] = None,
    ) -> bool:
        """Return True for size-4 packs or multi-mob packs above the base 2.25x eff-HP ratio."""
        enemies = list(group.get("enemyEncounterTypes") or [])
        if not enemies and group.get("encounterType"):
            enemies = [str(group["encounterType"])]
        if len(enemies) >= 4:
            return True
        if len(enemies) >= 2:
            p2_endgame_lv = int(getattr(self.combat, "pack2_endgame_dangerous_min_monster_level", 20))
            overlevel_gap = int(getattr(self.combat, "high_level_overlevel_gap", 10))
            max_mlv = max((int((self.catalog.monsters.get(mid) or {}).get("level", 0)) for mid in enemies), default=0)
            if max_mlv >= p2_endgame_lv and (player_level - max_mlv) < overlevel_gap:
                return True
        if len(enemies) >= 2 and player_max_hp is not None and int(player_max_hp) > 0:
            elem = primary_element or self.recommended_element_for_level(player_level)
            eff_hp = self.encounter_group_effective_hp(enemies, primary_element=elem)
            base_ratio = float(getattr(self.combat, "max_group_eff_hp_ratio", 2.25))
            if eff_hp > float(player_max_hp) * base_ratio:
                return True
        return False

    def is_encounter_group_safe(
        self,
        group: dict[str, Any],
        player_level: int,
        now_ms: Optional[int] = None,
        *,
        blacklisted_keys: Optional[set[str]] = None,
        exclude_ids: Optional[set[str]] = None,
        consecutive_losses: int = 0,
        primary_element: Optional[str] = None,
        player_max_hp: Optional[int] = None,
        player_hp: Optional[int] = None,
    ) -> bool:
        """Return True iff the encounter group is spawned, not blacklisted/excluded, within safe level/size/threat."""
        now_t = int(time.time() * 1000) if now_ms is None else now_ms
        respawn_at = int(group.get("respawnAt") or 0)
        if respawn_at > now_t:
            return False
        if exclude_ids and str(group.get("id") or "") in exclude_ids:
            return False
        if is_encounter_blacklisted(group, blacklisted_keys):
            return False
        enemies = list(group.get("enemyEncounterTypes") or [])
        if not enemies and group.get("encounterType"):
            enemies = [str(group["encounterType"])]
        if not enemies:
            return False
        if len(enemies) > self.max_safe_group_size(player_level, consecutive_losses=consecutive_losses):
            return False
        max_safe_lv = player_level + self.combat.max_level_delta_above_player
        max_mon_lv = 0
        max_res = -999
        healer_count = 0
        danger_ability_count = 0
        raw_hp_total = 0.0
        elem = primary_element or self.recommended_element_for_level(player_level)
        high_res_thresh = int(getattr(self.combat, "avoid_high_resist_multi_mob_threshold", 20))
        for mid in enemies:
            mon = self.catalog.monsters.get(mid)
            if not mon:
                return False
            mlv = int(mon.get("level", 99))
            if mlv > max_safe_lv:
                return False
            max_mon_lv = max(max_mon_lv, mlv)
            mon_hp = int(mon.get("hp", 0))
            # Never engage dungeon bosses in roaming farm
            if mon_hp > 450:
                return False
            raw_hp_total += float(mon_hp)
            if elem:
                res_val = int((mon.get("resistances") or {}).get(elem, 0))
                if res_val > max_res:
                    max_res = res_val
            if self._is_healer_monster(mon):
                healer_count += 1
            if self._is_dangerous_multi_mob_ability_monster(mon):
                danger_ability_count += 1
        # Multi-mob risk model: eliminate Amberhollow 3-mob wipes & high-resist/healer/dangerous 2-mob traps
        if len(enemies) >= 2:
            mid_tier_cap_lv = int(getattr(self.combat, "max_mid_tier_group_size_until_level", 18))
            if len(enemies) >= 3 and player_level <= mid_tier_cap_lv and max_mon_lv >= 11:
                return False
            if elem and high_res_thresh > 0:
                for mid in enemies:
                    mon = self.catalog.monsters.get(mid) or {}
                    mlv = int(mon.get("level", 0))
                    res = int((mon.get("resistances") or {}).get(elem, 0))
                    if res >= high_res_thresh and mlv >= max(11, player_level - 1):
                        return False
            size4_min_lv = int(getattr(self.combat, "high_level_group_size4_min_level", 24))
            overlevel_gap = int(getattr(self.combat, "high_level_overlevel_gap", 10))
            size4_gap = int(getattr(self.combat, "high_level_size4_overlevel_gap", 10))
            level_gap = player_level - max_mon_lv
            p2_endgame_lv = int(getattr(self.combat, "pack2_endgame_dangerous_min_monster_level", 20))
            p3_min_lv = int(getattr(self.combat, "pack3_near_level_min_monster_level", 20))
            p3_gap = int(getattr(self.combat, "pack3_near_level_min_overlevel_gap", 10))
            # V4.1: Block endgame Pale Boughs (Lv>=20) pack-3+ when gap < 10 (e.g. PB-10 [memory_leech, pale_witness, pale_witness] & 3x pale_witness)
            if len(enemies) >= 3 and max_mon_lv >= p3_min_lv and level_gap < p3_gap:
                return False
            # V4.1: Block endgame Pale Boughs (Lv>=20) multi-mob packs containing a dangerous-ability mob (e.g. PB-11 hushhorn_grazer) when gap < 10
            if danger_ability_count >= 1 and max_mon_lv >= p2_endgame_lv and level_gap < overlevel_gap:
                return False
            if len(enemies) == 2:
                # V4.0 targeted pack-2 risk tightening (leaves solo packs & V3.2 AH quest packs intact)
                p2_min_lv = int(getattr(self.combat, "pack2_near_level_min_monster_level", 10))
                p2_healer_gap = int(getattr(self.combat, "pack2_healer_min_overlevel_gap", 8))
                p2_near_gap = int(getattr(self.combat, "pack2_near_level_min_overlevel_gap", 3))
                if healer_count >= 1 and max_mon_lv >= p2_min_lv and level_gap < p2_healer_gap:
                    return False
                if max_mon_lv >= p2_min_lv and level_gap < p2_near_gap:
                    return False
            if len(enemies) >= 4:
                # V3.2 strict gate for size-4 packs: high-level, 0 losses, strongly over-leveled,
                # zero healers, and no primary-element resistant mob (>= threshold).
                if player_level < size4_min_lv or consecutive_losses > 0:
                    return False
                if max_mon_lv > player_level - size4_gap:
                    return False
                if healer_count > 0:
                    return False
                if elem and high_res_thresh > 0 and max_res >= high_res_thresh:
                    return False
            if player_max_hp is not None and int(player_max_hp) > 0:
                eff_hp = self.encounter_group_effective_hp(enemies, primary_element=elem)
                base_ratio = float(getattr(self.combat, "max_group_eff_hp_ratio", 2.25))
                if len(enemies) == 2:
                    p2_min_lv = int(getattr(self.combat, "pack2_near_level_min_monster_level", 10))
                    p2_healer_gap = int(getattr(self.combat, "pack2_healer_min_overlevel_gap", 8))
                    p2_danger_ratio = float(getattr(self.combat, "pack2_dangerous_ability_eff_hp_ratio", 1.65))
                    p2_near_eff_ratio = float(getattr(self.combat, "pack2_near_level_eff_hp_ratio", 2.00))
                    if danger_ability_count >= 1 and max_mon_lv >= 8 and level_gap < overlevel_gap:
                        if max(eff_hp, raw_hp_total) > float(player_max_hp) * p2_danger_ratio:
                            return False
                    if max_mon_lv >= p2_min_lv and level_gap < p2_healer_gap:
                        if eff_hp > float(player_max_hp) * p2_near_eff_ratio:
                            return False
                if len(enemies) >= 4:
                    ratio = float(getattr(self.combat, "high_level_size4_eff_hp_ratio_max", 2.50))
                elif (
                    player_level >= size4_min_lv
                    and consecutive_losses == 0
                    and max_mon_lv <= player_level - overlevel_gap
                ):
                    ratio = max(base_ratio, float(getattr(self.combat, "high_level_eff_hp_ratio_max", 2.55)))
                else:
                    ratio = base_ratio
                # V4.1: For near-level pack-3+ (gap < 10), negative elemental resistance must not mask raw 3-mob HP threat
                threat_hp = max(eff_hp, raw_hp_total) if (len(enemies) >= 3 and level_gap < overlevel_gap) else eff_hp
                if threat_hp > float(player_max_hp) * ratio:
                    return False
                is_endgame_multi = max_mon_lv >= p2_endgame_lv and level_gap < overlevel_gap
                if player_hp is not None and (len(enemies) >= 4 or eff_hp > float(player_max_hp) * base_ratio or is_endgame_multi):
                    hi_hp_ratio = float(getattr(self.combat, "high_threat_min_hp_ratio", 0.92))
                    if int(player_hp) < int(float(player_max_hp) * hi_hp_ratio):
                        return False
        return True

    def evaluate_map_encounters(
        self,
        char: dict[str, Any],
        map_id: str,
        *,
        target_monster_id: Optional[str] = None,
        now_ms: Optional[int] = None,
        exclude_ids: Optional[set[str]] = None,
        blacklisted_keys: Optional[set[str]] = None,
        consecutive_losses: int = 0,
        primary_element: Optional[str] = None,
    ) -> dict[str, Any]:
        """Inspect live encounterGroups for `map_id` and classify safe/blacklisted/excluded/unsafe groups."""
        level = int(char.get("level", 1))
        char_max_hp = int(char.get("maxHp") or (char.get("derivedStats") or {}).get("maxHp") or 0) or None
        elem = primary_element or self.recommended_element_for_level(level)
        groups = (char.get("adventureQuest") or {}).get("encounterGroups") or []
        map_groups = [g for g in groups if g.get("mapId") == map_id]
        excluded = exclude_ids or set()
        now_t = int(time.time() * 1000) if now_ms is None else now_ms

        safe_matching: list[dict[str, Any]] = []
        safe_any: list[dict[str, Any]] = []
        blacklisted_matching: list[dict[str, Any]] = []
        blacklisted_any: list[dict[str, Any]] = []
        excluded_matching: list[dict[str, Any]] = []
        unsafe_matching: list[dict[str, Any]] = []
        respawning_matching: list[dict[str, Any]] = []

        for g in map_groups:
            enemies = list(g.get("enemyEncounterTypes") or ([g.get("encounterType")] if g.get("encounterType") else []))
            matches = (not target_monster_id) or (target_monster_id in enemies)
            gid = str(g.get("id") or "")
            if int(g.get("respawnAt") or 0) > now_t:
                if matches:
                    respawning_matching.append(g)
                continue
            if is_encounter_blacklisted(g, blacklisted_keys, map_id=map_id):
                blacklisted_any.append(g)
                if matches:
                    blacklisted_matching.append(g)
                continue
            if gid and gid in excluded:
                if matches and self.is_encounter_group_safe(
                    g,
                    level,
                    now_ms=now_t,
                    blacklisted_keys=blacklisted_keys,
                    consecutive_losses=consecutive_losses,
                    primary_element=elem,
                    player_max_hp=char_max_hp,
                ):
                    excluded_matching.append(g)
                continue
            if self.is_encounter_group_safe(
                g,
                level,
                now_ms=now_t,
                blacklisted_keys=blacklisted_keys,
                consecutive_losses=consecutive_losses,
                primary_element=elem,
                player_max_hp=char_max_hp,
            ):
                safe_any.append(g)
                if matches:
                    safe_matching.append(g)
            elif matches:
                unsafe_matching.append(g)

        return {
            "known": bool(map_groups),
            "total": len(map_groups),
            "safe_matching": safe_matching,
            "safe_any": safe_any,
            "blacklisted_matching": blacklisted_matching,
            "blacklisted_any": blacklisted_any,
            "excluded_matching": excluded_matching,
            "unsafe_matching": unsafe_matching,
            "respawning_matching": respawning_matching,
        }

    def choose_safe_encounter_group(
        self,
        char: dict[str, Any],
        *,
        target_monster_id: Optional[str] = None,
        now_ms: Optional[int] = None,
        exclude_ids: Optional[set[str]] = None,
        blacklisted_keys: Optional[set[str]] = None,
        consecutive_losses: int = 0,
        skipped_blacklisted_out: Optional[list[dict[str, Any]]] = None,
        require_target_match: bool = False,
        primary_element: Optional[str] = None,
    ) -> Optional[dict[str, Any]]:
        """Choose best safe encounter group on `char['currentMapId']`."""
        cur_map = str(char.get("currentMapId", "LW-H0"))
        level = int(char.get("level", 1))
        char_max_hp = int(char.get("maxHp") or (char.get("derivedStats") or {}).get("maxHp") or 0) or None
        elem = primary_element or self.recommended_element_for_level(level)
        pos = char.get("position") or {"x": 12, "y": 12}
        px, py = int(pos.get("x", 12)), int(pos.get("y", 12))
        groups = (char.get("adventureQuest") or {}).get("encounterGroups") or []
        excluded = exclude_ids or set()
        now_t = int(time.time() * 1000) if now_ms is None else now_ms
        on_map = []
        for g in groups:
            if g.get("mapId") != cur_map:
                continue
            if str(g.get("id") or "") in excluded:
                continue
            if int(g.get("respawnAt") or 0) > now_t:
                continue
            if is_encounter_blacklisted(g, blacklisted_keys, map_id=cur_map):
                if skipped_blacklisted_out is not None:
                    skipped_blacklisted_out.append(g)
                continue
            if self.is_encounter_group_safe(
                g,
                level,
                now_ms=now_t,
                blacklisted_keys=blacklisted_keys,
                consecutive_losses=consecutive_losses,
                primary_element=elem,
                player_max_hp=char_max_hp,
            ):
                if require_target_match and target_monster_id:
                    enemies = list(g.get("enemyEncounterTypes") or [g.get("encounterType")])
                    if target_monster_id not in enemies:
                        continue
                on_map.append(g)
        if not on_map:
            return None

        def sort_key(g: dict[str, Any]) -> tuple[int, int, float, int]:
            enemies = list(g.get("enemyEncounterTypes") or [g.get("encounterType")])
            matches_target = 0 if (target_monster_id and target_monster_id in enemies) else 1
            size = len(enemies)
            threat = self.encounter_group_effective_hp(enemies, primary_element=elem)
            gp = g.get("position") or {"x": px, "y": py}
            dist = abs(int(gp.get("x", px)) - px) + abs(int(gp.get("y", py)) - py)
            return (matches_target, size, threat, dist)

        on_map.sort(key=sort_key)
        return on_map[0]

    def _inventory_counts(self, char: dict[str, Any]) -> dict[str, int]:
        counts: dict[str, int] = {}
        for item in char.get("inventory") or []:
            if item.get("equipped"):
                continue
            def_id = str(item.get("definitionId") or item.get("itemId") or "")
            if not def_id:
                continue
            qty = item.get("quantity")
            counts[def_id] = counts.get(def_id, 0) + int(qty if qty is not None else 1)
        return counts

    def _plan_harvest_resource(
        self, char: dict[str, Any], resource_id: str, quest_id: Optional[str],
        cur_map: str, reason: str, *, allowed_maps: Optional[list[str]] = None,
    ) -> Optional[ActionPlan]:
        maps = self.catalog.maps_with_resource(resource_id)
        if allowed_maps:
            filtered = [m for m in maps if m in allowed_maps]
            if filtered:
                maps = filtered
        maps = [m for m in maps if self.catalog.map_hops(cur_map, m) < 999]
        if not maps:
            return None
        def _gather_score(m: str) -> tuple[float, int]:
            hops = self.catalog.map_hops(cur_map, m)
            cnt = len([
                r for r in self.catalog.maps[m].get("resources", [])
                if r.get("resourceId") == resource_id
            ])
            return (-(cnt / (hops * 8.0 + 15.0)), hops)

        best_map = min(maps, key=_gather_score)
        node = next(
            (r for r in self.catalog.maps[best_map].get("resources", []) if r.get("resourceId") == resource_id),
            None,
        )
        return ActionPlan(
            kind="quest_harvest",
            target_map_id=best_map,
            quest_id=quest_id,
            entity_id=(node.get("id") if node else None),
            entity_pos=(node.get("position") if node else None),
            adjacent=True,
            resource_id=resource_id,
            reason=f"{reason} on {best_map}",
        )

    def _plan_level_profession(
        self, char: dict[str, Any], prof: str, req_level: int,
        quest_id: Optional[str], cur_map: str, reason_target: str,
    ) -> Optional[ActionPlan]:
        """Gather the highest-XP accessible resource for `prof` to reach `req_level`."""
        plevel = self.catalog.profession_level(char, prof)
        candidates: list[tuple[int, int, str]] = []
        for rid, spec in (self.catalog._resource_specs or {}).items():
            if str(spec.get("professionId")) != prof:
                continue
            r_req = int(spec.get("requiredLevel") or 1)
            if r_req <= plevel and any(
                self.catalog.map_hops(cur_map, m) < 999 for m in self.catalog.maps_with_resource(rid)
            ):
                base_xp = int(spec.get("baseXp") or 8)
                candidates.append((r_req, base_xp, rid))
        candidates.sort(reverse=True)
        for _r_req, _xp, rid in candidates:
            plan = self._plan_harvest_resource(
                char, rid, quest_id, cur_map,
                f"Level {prof} to Lv{req_level} for {reason_target}",
            )
            if plan is not None:
                return plan
        return None

    def _plan_farm_drop_ingredient(
        self,
        char: dict[str, Any],
        item_id: str,
        quest_id: Optional[str],
        cur_map: str,
        recipe_id: str,
        have: int,
        need: int,
        *,
        blacklisted_keys: Optional[set[str]] = None,
        exclude_ids: Optional[set[str]] = None,
        consecutive_losses: int = 0,
        blocked_targets: Optional[set[tuple[str, str]]] = None,
        blocked_maps: Optional[set[str]] = None,
        now_ms: Optional[int] = None,
    ) -> Optional[ActionPlan]:
        """Plan hunting the safest highest-drop-rate non-boss monster that drops `item_id`."""
        level = int(char.get("level", 1))
        max_safe_lv = level + self.combat.max_level_delta_above_player
        blocked_tgts = blocked_targets or set()
        blocked_mps = blocked_maps or set()
        now_t = int(time.time() * 1000) if now_ms is None else now_ms
        best_choice: Optional[tuple[float, int, str, str]] = None
        for mon_id, mon in (self.catalog.monsters or {}).items():
            if int(mon.get("hp", 9999)) > 450:
                continue
            if int(mon.get("level", 99)) > max_safe_lv:
                continue
            chance = 0.0
            for d in mon.get("drops") or []:
                if str(d.get("itemId") or "") == item_id:
                    chance = max(chance, float(d.get("chance") or 0.0))
            if chance <= 0.0:
                continue
            spawn_maps = [
                m for m in self.catalog.maps_spawning_monster(mon_id)
                if self.catalog.map_hops(cur_map, m) < 999
            ]
            if not spawn_maps:
                continue
            viable_maps: list[str] = []
            for m in spawn_maps:
                ev = self.evaluate_map_encounters(
                    char,
                    m,
                    target_monster_id=mon_id,
                    now_ms=now_t,
                    exclude_ids=exclude_ids,
                    blacklisted_keys=blacklisted_keys,
                    consecutive_losses=consecutive_losses,
                )
                if ev["known"]:
                    if ev["safe_matching"]:
                        viable_maps.append(m)
                    continue
                if (m, mon_id) in blocked_tgts or m in blocked_mps:
                    continue
                if self._is_target_signature_fully_blacklisted(
                    m, mon_id, level, blacklisted_keys, consecutive_losses=consecutive_losses
                ):
                    continue
                viable_maps.append(m)
            if not viable_maps:
                continue
            best_map = min(viable_maps, key=lambda m: self.catalog.map_hops(cur_map, m))
            hops = self.catalog.map_hops(cur_map, best_map)
            hp = max(1, int(mon.get("hp", 50)))
            score = (chance / hp) / (1.0 + 0.08 * min(hops, 20))
            if best_choice is None or score > best_choice[0]:
                best_choice = (score, hops, mon_id, best_map)
        if best_choice is None:
            return None
        _, _, mon_id, best_map = best_choice
        return ActionPlan(
            kind="quest_kill",
            target_map_id=best_map,
            quest_id=quest_id,
            monster_id=mon_id,
            reason=f"Farm {mon_id} for {item_id} ({have}/{need}) for {recipe_id} on {best_map}",
        )

    def plan_craft_for_item(
        self,
        char: dict[str, Any],
        item_id: str,
        quest_id: Optional[str],
        cur_map: str,
        depth: int = 0,
        _visited: Optional[frozenset[str]] = None,
        *,
        blacklisted_keys: Optional[set[str]] = None,
        exclude_ids: Optional[set[str]] = None,
        consecutive_losses: int = 0,
        blocked_targets: Optional[set[tuple[str, str]]] = None,
        blocked_maps: Optional[set[str]] = None,
        now_ms: Optional[int] = None,
    ) -> Optional[ActionPlan]:
        """Plan the first concrete step toward crafting item_id (or gathering/farming its ingredients).

        Returns quest_craft when every ingredient is present, quest_harvest when a raw material
        (or profession leveling) is needed first, quest_kill when a monster-drop ingredient is
        missing, or None when the item is not craftable.
        """
        if depth > 4:
            return None
        recipe = self.catalog.recipe_for_item(item_id)
        if not recipe:
            return None
        rec_id = str(recipe["id"])
        visited = _visited or frozenset()
        if rec_id in visited:
            return None
        next_visited = visited | {rec_id}
        prof = str(recipe.get("professionId") or "")
        req_level = int(recipe.get("requiredLevel") or 1)
        plevel = self.catalog.profession_level(char, prof)
        if plevel < req_level:
            return self._plan_level_profession(char, prof, req_level, quest_id, cur_map, rec_id)
        counts = self._inventory_counts(char)
        for ing in recipe.get("ingredients") or []:
            iid = str(ing.get("itemId") or "")
            need = int(ing.get("quantity") or 1)
            have = counts.get(iid, 0)
            if have >= need:
                continue
            sub_recipe = self.catalog.recipe_for_item(iid)
            if sub_recipe:
                sub = self.plan_craft_for_item(
                    char,
                    iid,
                    quest_id,
                    cur_map,
                    depth + 1,
                    _visited=next_visited,
                    blacklisted_keys=blacklisted_keys,
                    exclude_ids=exclude_ids,
                    consecutive_losses=consecutive_losses,
                    blocked_targets=blocked_targets,
                    blocked_maps=blocked_maps,
                    now_ms=now_ms,
                )
                if sub:
                    return sub
            spec = self.catalog.resource_spec(iid)
            if spec:
                spec_prof = str(spec.get("professionId") or "")
                spec_req = int(spec.get("requiredLevel") or 1)
                if self.catalog.profession_level(char, spec_prof) >= spec_req:
                    plan = self._plan_harvest_resource(
                        char, iid, quest_id, cur_map,
                        f"Gather {iid} for {rec_id} ({have}/{need})",
                    )
                    if plan:
                        return plan
                else:
                    lvl_plan = self._plan_level_profession(char, spec_prof, spec_req, quest_id, cur_map, iid)
                    if lvl_plan:
                        return lvl_plan
            drop_plan = self._plan_farm_drop_ingredient(
                char,
                iid,
                quest_id,
                cur_map,
                rec_id,
                have,
                need,
                blacklisted_keys=blacklisted_keys,
                exclude_ids=exclude_ids,
                consecutive_losses=consecutive_losses,
                blocked_targets=blocked_targets,
                blocked_maps=blocked_maps,
                now_ms=now_ms,
            )
            if drop_plan:
                return drop_plan
            return None
        gold_cost = int(recipe.get("goldCost") or 0)
        if gold_cost > 0 and int(char.get("gold") or 0) < gold_cost:
            return None
        ws = self.catalog.workshop_for_profession(prof)
        return ActionPlan(
            kind="quest_craft",
            target_map_id=(ws[0] if ws else cur_map),
            quest_id=quest_id,
            recipe_id=rec_id,
            workshop_id=(str(ws[1].get("id") or f"{prof}-workshop") if ws else f"{prof}-workshop"),
            craft_quantity=1,
            reason=f"Quest '{quest_id}': craft {rec_id} at {prof} workshop",
        )

    def plan_cross_map_fallback_gather(
        self,
        char: dict[str, Any],
        cur_map: str,
        *,
        excluded_entity_ids: Optional[set[str]] = None,
        blocked_maps: Optional[set[str]] = None,
        max_hops: Optional[int] = None,
    ) -> Optional[ActionPlan]:
        """V3.1: Pick a nearby reachable outdoor map with safe gatherable nodes when `cur_map` is depleted."""
        excluded_eids = set(excluded_entity_ids or set())
        blocked_mps = set(blocked_maps or set())
        hop_cap = max(
            1,
            int(
                max_hops
                if max_hops is not None
                else getattr(self.economy, "fallback_gather_max_hops", 6)
            ),
        )
        counts = self._inventory_counts(char)
        used, bag_cap = bag_used_and_cap(
            char,
            base_capacity=int(self.economy.bag_capacity_base),
        )
        prio_list = [str(r) for r in (self.economy.gather_opportunistic_priority or [])]
        prio_rank = {r: idx for idx, r in enumerate(prio_list)}

        best_choice: Optional[tuple[float, int, str, dict[str, Any], int]] = None
        for mid, mdef in self.catalog.maps.items():
            mid_str = str(mid)
            if mid_str == cur_map or mid_str in blocked_mps:
                continue
            mid_up = mid_str.upper()
            if mid_up.startswith(("RB-", "AV-", "CS-", "DG-")):
                continue
            resources = mdef.get("resources") or []
            if not resources:
                continue
            hops = self.catalog.map_hops(cur_map, mid_str)
            if hops <= 0 or hops > hop_cap or hops >= 999:
                continue

            eligible: list[tuple[int, dict[str, Any]]] = []
            for r in resources:
                eid = str(r.get("id") or "")
                if eid and eid in excluded_eids:
                    continue
                rid = str(r.get("resourceId") or "")
                if not rid:
                    continue
                req_lv = int(r.get("requiredLevel") or 1)
                if self.catalog.profession_level(char, str(r.get("professionId") or "")) < req_lv:
                    continue
                have_stack = counts.get(rid, 0)
                if have_stack >= 990 or (have_stack <= 0 and used >= bag_cap):
                    continue
                eligible.append((prio_rank.get(rid, len(prio_list) + 5), r))
            if not eligible:
                continue

            eligible.sort(key=lambda item: (item[0], str(item[1].get("id") or "")))
            best_prio, best_node = eligible[0]
            best_rid = str(best_node.get("resourceId") or "")
            # Higher priority resources (e.g. silverfin, ember_eel, moss_fibre, ironbark_log) & more nodes win
            prio_weight = max(1.0, float(len(prio_list) + 6 - best_prio))
            matching_cnt = sum(1 for _, r in eligible if str(r.get("resourceId") or "") == best_rid)
            total_cnt = len(eligible)
            score = (prio_weight * (1.0 + 0.15 * min(matching_cnt, 15)) + 0.05 * min(total_cnt, 40)) / (1.0 + 0.45 * hops)
            if best_choice is None or score > best_choice[0]:
                best_choice = (score, hops, mid_str, best_node, total_cnt)

        if best_choice is None:
            return None
        _score, hops, best_map, best_node, total_cnt = best_choice
        rid = str(best_node.get("resourceId") or "")
        pos = best_node.get("position")
        ent_pos = {"x": int(pos["x"]), "y": int(pos["y"])} if isinstance(pos, dict) and "x" in pos and "y" in pos else None
        return ActionPlan(
            kind="gather",
            target_map_id=best_map,
            entity_id=(str(best_node["id"]) if best_node.get("id") else None),
            entity_pos=ent_pos,
            adjacent=True,
            resource_id=rid,
            reason=f"Cross-map fallback gather {rid} on {best_map} ({hops} hops, {total_cnt} nodes)",
        )

    def _plan_fallback_gather(
        self,
        char: dict[str, Any],
        world: Optional[dict[str, Any]],
        cur_map: str,
        *,
        now_ms: Optional[int] = None,
        excluded_entity_ids: Optional[set[str]] = None,
        blocked_maps: Optional[set[str]] = None,
        allow_cross_map: bool = False,
        max_hops: Optional[int] = None,
    ) -> Optional[ActionPlan]:
        """Fallback to gathering a live available resource on `cur_map`, optionally expanding to nearby maps."""
        excluded_eids = set(excluded_entity_ids or set())
        if isinstance(world, dict):
            world_entities = list(world.get("adventureEntities") or [])
            if world_entities:
                mdef = self.catalog.maps.get(cur_map) or {}
                res_by_id = {str(r.get("id") or ""): r for r in (mdef.get("resources") or []) if r.get("id")}
                res_by_pos = {
                    (int(r["position"]["x"]), int(r["position"]["y"])): r
                    for r in (mdef.get("resources") or [])
                    if isinstance(r.get("position"), dict) and "x" in r["position"] and "y" in r["position"]
                }
                pos = char.get("position") or {"x": 12, "y": 12}
                px, py = int(pos.get("x", 12)), int(pos.get("y", 12))
                now_t = int(time.time() * 1000) if now_ms is None else now_ms
                counts = self._inventory_counts(char)
                used, bag_cap = bag_used_and_cap(
                    char,
                    base_capacity=int(self.economy.bag_capacity_base),
                )
                prio_list = [str(r) for r in (self.economy.gather_opportunistic_priority or [])]
                prio_rank = {r: idx for idx, r in enumerate(prio_list)}
                best: Optional[tuple[int, int, dict[str, Any], dict[str, Any]]] = None
                for ent in world_entities:
                    if ent.get("kind") != "resource" or ent.get("available") is False:
                        continue
                    avail_at = int(ent.get("availableAt") or 0)
                    if avail_at and avail_at > now_t:
                        continue
                    if "x" not in ent or "y" not in ent:
                        continue
                    eid = str(ent.get("id") or "")
                    if eid and eid in excluded_eids:
                        continue
                    spec = res_by_id.get(eid) or res_by_pos.get((int(ent["x"]), int(ent["y"])))
                    if not spec:
                        continue
                    rid = str(spec.get("resourceId") or "")
                    if not rid:
                        continue
                    req_lv = int(spec.get("requiredLevel") or 1)
                    if self.catalog.profession_level(char, str(spec.get("professionId") or "")) < req_lv:
                        continue
                    have_stack = counts.get(rid, 0)
                    if have_stack >= 990 or (have_stack <= 0 and used >= bag_cap):
                        continue
                    dist = abs(int(ent["x"]) - px) + abs(int(ent["y"]) - py)
                    pr = prio_rank.get(rid, len(prio_list) + 5)
                    key = (pr, dist)
                    if best is None or key < (best[0], best[1]):
                        best = (pr, dist, ent, spec)
                if best is not None:
                    _pr, dist, ent, spec = best
                    return ActionPlan(
                        kind="gather",
                        target_map_id=cur_map,
                        entity_id=str(ent["id"]),
                        entity_pos={"x": int(ent["x"]), "y": int(ent["y"])},
                        adjacent=True,
                        resource_id=str(spec.get("resourceId") or ""),
                        reason=f"Fallback gather {spec.get('resourceId')} on {cur_map} ({dist} tiles)",
                    )
        if allow_cross_map:
            return self.plan_cross_map_fallback_gather(
                char,
                cur_map,
                excluded_entity_ids=excluded_eids,
                blocked_maps=blocked_maps,
                max_hops=max_hops,
            )
        return None

    def plan_next_action(
        self,
        char: dict[str, Any],
        world: Optional[dict[str, Any]] = None,
        *,
        primary_element: Optional[str] = None,
        blacklisted_keys: Optional[set[str]] = None,
        exclude_ids: Optional[set[str]] = None,
        consecutive_losses: int = 0,
        blocked_quest_ids: Optional[set[str]] = None,
        blocked_targets: Optional[set[tuple[str, str]]] = None,
        blocked_maps: Optional[set[str]] = None,
        excluded_entity_ids: Optional[set[str]] = None,
        blocked_gather_maps: Optional[set[str]] = None,
        now_ms: Optional[int] = None,
        blocked_quests_out: Optional[list[dict[str, Any]]] = None,
        unblocked_quests_out: Optional[list[str]] = None,
    ) -> ActionPlan:
        """Decide the single next concrete gameplay step: claim -> accept -> active objective -> safe hunt -> gather/idle."""
        level = int(char.get("level", 1))
        cur_map = str(char.get("currentMapId", "LW-H0"))
        elem = primary_element or self.recommended_element_for_level(level)
        blocked_qids = set(blocked_quest_ids or set())
        blocked_tgts = set(blocked_targets or set())
        blocked_mps = set(blocked_maps or set())
        now_t = int(time.time() * 1000) if now_ms is None else now_ms

        quests = char.get("quests")
        if quests is None and char.get("questProgress"):
            quests = self.catalog.hydrate_quests(char["questProgress"])
        quests = quests or []

        world_entities = list((world or {}).get("adventureEntities") or [])

        def _find_live_world_entity(ent_id: str) -> Optional[dict[str, Any]]:
            for e in world_entities:
                if e.get("id") == ent_id and "x" in e and "y" in e:
                    return e
            return None

        # 1. Turn in any ready ("return") quest first (skip temporarily deferred/unreachable quests)!
        ready = [q for q in quests if q.get("status") == "return" and str(q["id"]) not in blocked_qids]
        if ready:
            ready.sort(key=lambda q: (0 if q.get("category") == "main" else 1, int(q.get("level", 99))))
            for q in ready:
                loc = self.catalog.find_entity_location(str(q.get("turnIn", "")))
                if loc:
                    mid, ent = loc
                    ent_pos = ent.get("position")
                    if mid == cur_map:
                        live_ent = _find_live_world_entity(str(ent["id"]))
                        if live_ent is not None:
                            ent_pos = {"x": int(live_ent["x"]), "y": int(live_ent["y"])}
                    return ActionPlan(
                        kind="claim_quest",
                        target_map_id=mid,
                        quest_id=q["id"],
                        entity_id=ent["id"],
                        entity_pos=ent_pos,
                        adjacent=True,
                        reason=f"Turn in completed quest '{q['id']}' to {ent.get('name', ent['id'])} on {mid}",
                    )

        # 1.5. Zero-hop ready craft: if already standing on the workshop map (e.g. LW-H0)
        #      with all materials & profession level ready for an active craft quest, craft it
        #      immediately before accepting new quests or leaving town!
        active_for_craft = [q for q in quests if q.get("status") == "active" and str(q["id"]) not in blocked_qids]
        active_for_craft.sort(key=lambda q: (0 if q.get("category") == "main" else 1, int(q.get("level", 99))))
        for q in active_for_craft:
            for obj in q.get("objectives", []):
                if str(obj.get("kind", "")) != "craft":
                    continue
                if int(obj.get("current", 0)) >= int(obj.get("quantity", 1)):
                    continue
                craft_plan = self.plan_craft_for_item(char, str(obj.get("target", "")), q["id"], cur_map)
                if craft_plan is not None and craft_plan.kind == "quest_craft" and craft_plan.target_map_id == cur_map:
                    return craft_plan

        # 2. Accept high-priority available quests:
        #    - Always accept available MAIN story quests immediately
        #    - Accept available SIDE quests immediately only if giver is on our current map (avoids wandering
        #      across distant maps to collect side quests while an active main quest is waiting)
        avail = [
            q for q in quests
            if q.get("status") == "available"
            and str(q["id"]) not in blocked_qids
            and int(q.get("level", 99)) <= level + 1
            and not any(o.get("kind") == "clear" for o in q.get("objectives", []))
        ]
        avail_immediate = []
        avail_deferred_side = []
        for q in avail:
            loc = self.catalog.find_entity_location(str(q.get("giver", "")))
            if not loc:
                continue
            mid, ent = loc
            if q.get("category") == "main" or mid == cur_map:
                avail_immediate.append((q, mid, ent))
            else:
                avail_deferred_side.append((q, mid, ent))

        if avail_immediate:
            avail_immediate.sort(
                key=lambda item: (
                    0 if item[0].get("category") == "main" else 1,
                    int(item[0].get("level", 99)),
                    -int((item[0].get("rewards") or {}).get("gold", 0)),
                )
            )
            q, mid, ent = avail_immediate[0]
            ent_pos = ent.get("position")
            if mid == cur_map:
                live_ent = _find_live_world_entity(str(ent["id"]))
                if live_ent is not None:
                    ent_pos = {"x": int(live_ent["x"]), "y": int(live_ent["y"])}
            return ActionPlan(
                kind="accept_quest",
                target_map_id=mid,
                quest_id=q["id"],
                entity_id=ent["id"],
                entity_pos=ent_pos,
                adjacent=True,
                reason=f"Accept quest '{q['id']}' ({q.get('name')}) from {ent.get('name', ent['id'])} on {mid}",
            )

        # 3. Advance active quests (prefer main story, then lowest level)
        def _find_live_resource_entity(resource_id: str) -> Optional[dict[str, Any]]:
            item_name = str((self.catalog.items.get(resource_id) or {}).get("name", "")).lower()
            pos = char.get("position") or {"x": 12, "y": 12}
            px, py = int(pos.get("x", 12)), int(pos.get("y", 12))
            now_ms = int(time.time() * 1000)
            matches = []
            for e in world_entities:
                if e.get("kind") != "resource" or e.get("available") is False:
                    continue
                avail_at = int(e.get("availableAt") or 0)
                if avail_at and avail_at > now_ms:
                    continue
                eid = str(e.get("id") or "")
                ename = str(e.get("name") or "").lower()
                if resource_id in eid or (item_name and item_name == ename):
                    if "x" in e and "y" in e:
                        dist = abs(int(e["x"]) - px) + abs(int(e["y"]) - py)
                        matches.append((dist, e))
            if not matches:
                return None
            matches.sort(key=lambda t: t[0])
            return matches[0][1]

        active = [q for q in quests if q.get("status") == "active"]
        active.sort(key=lambda q: (0 if q.get("category") == "main" else 1, int(q.get("level", 99))))
        for q in active:
            for obj in q.get("objectives", []):
                cur_cnt = int(obj.get("current", 0))
                req_cnt = int(obj.get("quantity", 1))
                if cur_cnt >= req_cnt:
                    continue
                okind = str(obj.get("kind", ""))
                target = str(obj.get("target", ""))

                if okind == "visit" and target in self.catalog.maps:
                    return ActionPlan(
                        kind="quest_visit",
                        target_map_id=target,
                        quest_id=q["id"],
                        reason=f"Quest '{q['id']}': visit {target}",
                    )
                if okind == "lantern":
                    if str(q["id"]) in blocked_qids:
                        break
                    live_ent = _find_live_world_entity(target)
                    if live_ent and live_ent.get("available") is not False:
                        return ActionPlan(
                            kind="quest_lantern",
                            target_map_id=cur_map,
                            quest_id=q["id"],
                            entity_id=target,
                            entity_pos={"x": int(live_ent["x"]), "y": int(live_ent["y"])},
                            adjacent=False,
                            reason=f"Quest '{q['id']}': wake lantern {target} on {cur_map}",
                        )
                    loc = self.catalog.find_entity_location(target)
                    if loc:
                        mid, ent = loc
                        return ActionPlan(
                            kind="quest_lantern",
                            target_map_id=mid,
                            quest_id=q["id"],
                            entity_id=ent["id"],
                            entity_pos=ent.get("position"),
                            adjacent=False,
                            reason=f"Quest '{q['id']}': wake lantern {target} on {mid}",
                        )
                if okind == "talk":
                    if str(q["id"]) in blocked_qids:
                        break
                    loc = self.catalog.find_entity_location(target)
                    if loc:
                        mid, ent = loc
                        ent_pos = ent.get("position")
                        if mid == cur_map:
                            live_ent = _find_live_world_entity(str(ent["id"]))
                            if live_ent is not None:
                                ent_pos = {"x": int(live_ent["x"]), "y": int(live_ent["y"])}
                        return ActionPlan(
                            kind="quest_talk",
                            target_map_id=mid,
                            quest_id=q["id"],
                            entity_id=ent["id"],
                            entity_pos=ent_pos,
                            adjacent=True,
                            reason=f"Quest '{q['id']}': speak with {target} on {mid}",
                        )
                if okind == "inspect":
                    if str(q["id"]) in blocked_qids:
                        break
                    live_ent = _find_live_world_entity(target)
                    if live_ent:
                        return ActionPlan(
                            kind="quest_inspect",
                            target_map_id=cur_map,
                            quest_id=q["id"],
                            entity_id=target,
                            entity_pos={"x": int(live_ent["x"]), "y": int(live_ent["y"])},
                            adjacent=True,
                            reason=f"Quest '{q['id']}': inspect {target} on {cur_map}",
                        )
                    loc = self.catalog.find_entity_location(target)
                    if loc:
                        mid, ent = loc
                        return ActionPlan(
                            kind="quest_inspect",
                            target_map_id=mid,
                            quest_id=q["id"],
                            entity_id=ent["id"],
                            entity_pos=ent.get("position"),
                            adjacent=True,
                            reason=f"Quest '{q['id']}': inspect {target} on {mid}",
                        )
                    # All vestige `trace_<npc>` entities live on the same map as `<npc>` (`src-xZgoGLBe.js`)
                    if target.startswith("trace_"):
                        npc_loc = self.catalog.find_entity_location(target[len("trace_"):])
                        if npc_loc and npc_loc[0] != cur_map:
                            mid, _ = npc_loc
                            return ActionPlan(
                                kind="quest_inspect",
                                target_map_id=mid,
                                quest_id=q["id"],
                                entity_id=target,
                                entity_pos=None,
                                adjacent=True,
                                reason=f"Quest '{q['id']}': travel to {mid} to inspect {target}",
                            )
                if okind == "kill":
                    mon = self.catalog.monsters.get(target)
                    if mon and int(mon.get("level", 99)) > level + self.combat.max_level_delta_above_player:
                        # Monster too high level yet -> grind safer spot first!
                        break
                    spawn_maps = set(self.catalog.maps_spawning_monster(target))
                    allowed_maps = [m for m in (obj.get("maps") or []) if m in self.catalog.maps]
                    if allowed_maps and spawn_maps:
                        # Restrict quest map list to maps that actually spawn the target monster
                        # (e.g. roots_across_road lists MW-02 & MW-03, but only MW-03 spawns rootsnare)
                        spawn_allowed = [m for m in allowed_maps if m in spawn_maps]
                        if spawn_allowed:
                            allowed_maps = spawn_allowed
                    elif not allowed_maps:
                        allowed_maps = sorted(spawn_maps)
                    allowed_maps = [m for m in allowed_maps if self.catalog.map_hops(cur_map, m) < 999]
                    if not allowed_maps:
                        break

                    qid = str(q["id"])
                    maps_with_live_target: list[str] = []
                    maps_unknown_viable: list[str] = []
                    maps_toofar_same_map: list[str] = []
                    saw_blacklisted = False
                    saw_unsafe = False
                    saw_respawning = False
                    saw_excluded = False

                    for m in allowed_maps:
                        ev = self.evaluate_map_encounters(
                            char,
                            m,
                            target_monster_id=target,
                            now_ms=now_t,
                            exclude_ids=exclude_ids,
                            blacklisted_keys=blacklisted_keys,
                            consecutive_losses=consecutive_losses,
                            primary_element=elem,
                        )
                        if ev["known"]:
                            if ev["safe_matching"]:
                                maps_with_live_target.append(m)
                            else:
                                if ev["blacklisted_matching"] or ev["blacklisted_any"]:
                                    saw_blacklisted = True
                                if ev["unsafe_matching"]:
                                    saw_unsafe = True
                                if ev["respawning_matching"]:
                                    saw_respawning = True
                                if ev["excluded_matching"]:
                                    saw_excluded = True
                                    # Temporary too_far on current map with another safe mob on map
                                    if m == cur_map and ev["safe_any"] and not ev["blacklisted_matching"]:
                                        maps_toofar_same_map.append(m)
                        else:
                            if qid in blocked_qids:
                                continue
                            if (m, target) in blocked_tgts or m in blocked_mps:
                                continue
                            if self._is_target_signature_fully_blacklisted(
                                m, target, level, blacklisted_keys, consecutive_losses=consecutive_losses
                            ):
                                saw_blacklisted = True
                                continue
                            maps_unknown_viable.append(m)

                    if maps_with_live_target:
                        if qid in blocked_qids and unblocked_quests_out is not None and qid not in unblocked_quests_out:
                            unblocked_quests_out.append(qid)
                        best_map = min(maps_with_live_target, key=lambda m: self.catalog.map_hops(cur_map, m))
                        return ActionPlan(
                            kind="quest_kill",
                            target_map_id=best_map,
                            quest_id=qid,
                            monster_id=target,
                            reason=f"Quest '{qid}': hunt {target} ({cur_cnt}/{req_cnt}) on {best_map}",
                        )
                    if maps_unknown_viable:
                        best_map = min(maps_unknown_viable, key=lambda m: self.catalog.map_hops(cur_map, m))
                        return ActionPlan(
                            kind="quest_kill",
                            target_map_id=best_map,
                            quest_id=qid,
                            monster_id=target,
                            reason=f"Quest '{qid}': hunt {target} ({cur_cnt}/{req_cnt}) on {best_map}",
                        )
                    if maps_toofar_same_map and qid not in blocked_qids:
                        best_map = maps_toofar_same_map[0]
                        return ActionPlan(
                            kind="quest_kill",
                            target_map_id=best_map,
                            quest_id=qid,
                            monster_id=target,
                            reason=f"Quest '{qid}': hunt {target} ({cur_cnt}/{req_cnt}) on {best_map}",
                        )

                    # All allowed maps for this quest kill target currently lack a safe encounter -> defer temporarily
                    if blocked_quests_out is not None and (
                        saw_blacklisted
                        or saw_unsafe
                        or saw_excluded
                        or saw_respawning
                        or qid not in blocked_qids
                    ):
                        if saw_blacklisted and saw_unsafe:
                            block_reason = "blacklisted_and_unsafe"
                        elif saw_blacklisted:
                            block_reason = "blacklisted"
                        elif saw_unsafe:
                            block_reason = "unsafe_group_size_or_level"
                        elif saw_excluded:
                            block_reason = "too_far_excluded"
                        elif saw_respawning:
                            block_reason = "respawning"
                        else:
                            block_reason = "no_safe_encounter_available"
                        blocked_quests_out.append({
                            "quest_id": qid,
                            "map_id": allowed_maps[0],
                            "monster_id": target,
                            "reason": block_reason,
                        })
                    break
                if okind == "harvest":
                    spec = self.catalog.resource_spec(target)
                    if spec:
                        spec_prof = str(spec.get("professionId") or "")
                        spec_req = int(spec.get("requiredLevel") or 1)
                        if self.catalog.profession_level(char, spec_prof) < spec_req:
                            lvl_plan = self._plan_level_profession(char, spec_prof, spec_req, q["id"], cur_map, target)
                            if lvl_plan is not None:
                                return lvl_plan
                            continue
                    allowed_maps = [m for m in (obj.get("maps") or []) if m in self.catalog.maps]
                    if not allowed_maps or cur_map in allowed_maps:
                        live_res = _find_live_resource_entity(target)
                        if live_res:
                            return ActionPlan(
                                kind="quest_harvest",
                                target_map_id=cur_map,
                                quest_id=q["id"],
                                entity_id=str(live_res["id"]),
                                entity_pos={"x": int(live_res["x"]), "y": int(live_res["y"])},
                                adjacent=True,
                                resource_id=target,
                                reason=f"Quest '{q['id']}': gather {target} ({cur_cnt}/{req_cnt}) on {cur_map}",
                            )
                    res_maps = [m for m in self.catalog.maps_with_resource(target) if (not allowed_maps or m in allowed_maps)]
                    if res_maps:
                        best_map = min(res_maps, key=lambda m: self.catalog.map_hops(cur_map, m))
                        node = next(
                            (r for r in self.catalog.maps[best_map].get("resources", []) if r.get("resourceId") == target),
                            None,
                        )
                        if node:
                            return ActionPlan(
                                kind="quest_harvest",
                                target_map_id=best_map,
                                quest_id=q["id"],
                                entity_id=node["id"],
                                entity_pos=node.get("position"),
                                adjacent=True,
                                resource_id=target,
                                reason=f"Quest '{q['id']}': gather {target} ({cur_cnt}/{req_cnt}) on {best_map}",
                            )
                    elif allowed_maps:
                        other_maps = [m for m in allowed_maps if m != cur_map]
                        if other_maps:
                            best_map = min(other_maps, key=lambda m: self.catalog.map_hops(cur_map, m))
                            return ActionPlan(
                                kind="quest_harvest",
                                target_map_id=best_map,
                                quest_id=q["id"],
                                entity_id=None,
                                entity_pos=None,
                                adjacent=True,
                                resource_id=target,
                                reason=f"Quest '{q['id']}': travel to {best_map} to gather {target} ({cur_cnt}/{req_cnt})",
                            )
                if okind == "craft":
                    craft_plan = self.plan_craft_for_item(
                        char,
                        target,
                        q["id"],
                        cur_map,
                        blacklisted_keys=blacklisted_keys,
                        exclude_ids=exclude_ids,
                        consecutive_losses=consecutive_losses,
                        blocked_targets=blocked_tgts,
                        blocked_maps=blocked_mps,
                        now_ms=now_t,
                    )
                    if craft_plan is not None:
                        return craft_plan

        # 3.5. V3.1 Fallback (a): Accept nearest reachable deferred available side quest when active quests
        #      are completed or blocked (bounded by fallback_side_quest_max_active so quest log cannot bloat).
        max_active_side = max(1, int(getattr(self.economy, "fallback_side_quest_max_active", 6)))
        if avail_deferred_side and len(active) < max_active_side:
            reachable_side: list[tuple[int, int, int, dict[str, Any], str, dict[str, Any]]] = []
            for q, mid, ent in avail_deferred_side:
                if str(q["id"]) in blocked_qids or mid in blocked_mps:
                    continue
                hops = self.catalog.map_hops(cur_map, mid)
                if hops >= 999:
                    continue
                gold_rew = int((q.get("rewards") or {}).get("gold", 0))
                reachable_side.append((hops, int(q.get("level", 99)), -gold_rew, q, mid, ent))
            if reachable_side:
                reachable_side.sort(key=lambda item: (item[0], item[1], item[2]))
                hops, _qlv, _ng, q, mid, ent = reachable_side[0]
                return ActionPlan(
                    kind="accept_quest",
                    target_map_id=mid,
                    quest_id=q["id"],
                    entity_id=ent["id"],
                    entity_pos=ent.get("position"),
                    adjacent=True,
                    reason=f"Fallback accept side quest '{q['id']}' ({q.get('name')}) from {ent.get('name', ent['id'])} on {mid} ({hops} hops)",
                )

        # 4. V3.1 Fallback (b): Optimal gold/XP hunting spot for current level & element bracket
        #    (Pass 1: current bracket; Pass 2: safe lower-tier maps using exact risk model & blacklists)
        hunt = self.choose_hunting_spot(
            level,
            cur_map,
            elem,
            char=char,
            blacklisted_keys=blacklisted_keys,
            exclude_ids=exclude_ids,
            consecutive_losses=consecutive_losses,
            blocked_targets=blocked_tgts,
            blocked_maps=blocked_mps,
            now_ms=now_t,
            allow_unsafe_fallback=False,
            allow_lower_level_fallback=True,
        )
        if hunt is not None:
            return ActionPlan(
                kind="hunt",
                target_map_id=hunt.target_map_id,
                monster_id=hunt.target_monster_id,
                reason=f"Farm {hunt.target_monster_id} on {hunt.target_map_id} ({hunt.bracket_name})",
            )

        # 5. V3.1 Fallback (c): Non-combat safe gather on current map, expanding to nearby reachable maps
        #    when the live world snapshot shows current-map nodes are depleted/contested
        has_live_world_snapshot = isinstance(world, dict) and bool(world.get("adventureEntities"))
        gather_blocked_mps = blocked_mps | set(blocked_gather_maps or set())
        gather_fb = self._plan_fallback_gather(
            char,
            world,
            cur_map,
            now_ms=now_t,
            excluded_entity_ids=excluded_entity_ids,
            blocked_maps=gather_blocked_mps,
            allow_cross_map=has_live_world_snapshot,
        )
        if gather_fb is not None:
            return gather_fb

        # 6. No safe quest, hunt, or gather action available right now -> clean idle
        return ActionPlan(
            kind="idle",
            target_map_id=cur_map,
            reason="No safe quest, hunt, or gather action available (all targets blocked/blacklisted)",
        )

    def evaluate_equipment(
        self,
        item: dict[str, Any],
        primary_element: str,
        current_equipped_score: float = 0.0,
        current_dust: int = 0,
        player_level: Optional[int] = None,
        *,
        vitality_weight: Optional[float] = None,
    ) -> EquipmentDecision:
        """Classify equipment: equip upgrade, keep/sell Rare 2-3 slot or T3/T4 mono-element, or dismantle."""
        item_id = str(item.get("id") or item.get("itemId") or item.get("definitionId") or "unknown")
        def_id = str(item.get("definitionId") or item.get("itemId") or "")
        item_def = self.catalog.items.get(def_id) or {}

        inst_rarity = str(item.get("rarity") or "").strip().lower()
        def_rarity = str(item_def.get("rarity") or "").strip().lower()
        rarity = inst_rarity or def_rarity or "common"
        slot = str(item.get("slot") or item_def.get("slot") or "").lower()
        explicit_type = item_def.get("type") or item.get("kind") or item.get("type")
        item_type = str(explicit_type).lower() if explicit_type else "equipment"
        item_level = int(
            item.get("level")
            or item.get("itemLevel")
            or (item.get("equipmentRoll") or {}).get("itemLevel")
            or item_def.get("itemLevel")
            or 1
        )
        req_level = int(item.get("requiredCharacterLevel") or item_def.get("requiredCharacterLevel") or 1)
        card_slots = int(item.get("cardSlots", 0))
        inserted_cards = item.get("cards") or item.get("insertedCards") or []
        favorite = bool(item.get("favorite", False))
        bound = bool(item.get("bound", False) or item_def.get("bound", False))
        recyclable = item.get("recyclable", item_def.get("recyclable", True)) is not False
        stats = effective_item_stats(item, item_def)
        # Support both live API `equipmentRoll.affixes` (integer tiers 1..4) and legacy `rolls`
        roll_affixes = (item.get("equipmentRoll") or {}).get("affixes") or []
        rolls = list(roll_affixes) + list(item.get("rolls", []) or [])

        # Score using exact bundle weights (mono-element 1.0, vit 0.65 [or boosted for dungeon HP], power 0.35)
        vit_w = float(vitality_weight) if vitality_weight is not None else STAT_WEIGHTS["vitality"]
        score = 0.0
        for stat_name, val in stats.items():
            v = float(val or 0)
            if stat_name == primary_element:
                score += v * STAT_WEIGHTS[stat_name]
            elif stat_name == "vitality":
                score += v * vit_w
            elif stat_name == "power":
                score += v * STAT_WEIGHTS["power"]
            elif stat_name in STAT_WEIGHTS:
                # Off-element stat has low value for mono-element build
                score += v * 0.15

        # Never dismantle already-equipped items
        if item.get("equipped"):
            return EquipmentDecision(
                item_id=item_id,
                action="keep_equipped",
                score=round(score, 2),
                reason="Currently equipped item — never dismantle",
            )

        # Never dismantle favorites or items with inserted Monster Cards (dismantle destroys cards!)
        if favorite or len(inserted_cards) > 0:
            return EquipmentDecision(
                item_id=item_id,
                action="keep_reforge_candidate",
                score=round(score, 2),
                reason="Protected item (favorite or has inserted Monster Card — never dismantle)",
            )

        # Direct upgrade for current character (only if character meets requiredCharacterLevel)
        can_equip_now = player_level is None or player_level >= req_level
        if score > current_equipped_score * 1.05 and score > 0:
            if can_equip_now:
                return EquipmentDecision(
                    item_id=item_id,
                    action="keep_equip",
                    score=round(score, 2),
                    reason=f"Stat upgrade ({score:.1f} > {current_equipped_score:.1f}) for {primary_element} build",
                )
            return EquipmentDecision(
                item_id=item_id,
                action="keep_future_upgrade",
                score=round(score, 2),
                reason=f"Future stat upgrade ({score:.1f} > {current_equipped_score:.1f}); requires Lv{req_level}",
            )

        # Never dismantle non-equipment, bound/quest items, non-recyclable items, mounts, or pets (e.g. Hearth Hound / Trail Horse)
        if item_type != "equipment" or bound or not recyclable or slot in ("mount", "pet"):
            return EquipmentDecision(
                item_id=item_id,
                action="keep_protected",
                score=round(score, 2),
                reason=f"Protected item (type={item_type}, slot={slot or 'none'}, bound={bound}, recyclable={recyclable}) — never dismantle",
            )

        # V2.5: Never auto-dismantle special/unique quest-reward items (e.g. rootglass_mask, amberheart_signet, crownless_loop)
        if self.catalog.is_protected_quest_reward(def_id):
            return EquipmentDecision(
                item_id=item_id,
                action="keep_protected",
                score=round(score, 2),
                reason=f"Protected quest-reward item ({def_id}, rarity={rarity}) — never auto-dismantle",
                expected_dust=0,
            )

        # High-value Rare 2-3 card slots (15% / 5% roll) -> keep/reforge/sell on Market!
        if rarity == "rare" and card_slots >= 2:
            return EquipmentDecision(
                item_id=item_id,
                action="keep_sell_market" if item_level < 20 else "keep_reforge_candidate",
                score=round(score, 2),
                reason=f"High-value Rare with {card_slots} card slots (preserved across reforge)",
            )

        # Rare with T3/T4 mono-element roll -> keep/sell on Market
        def _is_t3_t4(tier_val: Any) -> bool:
            if isinstance(tier_val, int):
                return tier_val >= 3
            return str(tier_val).strip().upper() in ("3", "4", "T3", "T4", "SUPERIOR", "EXCEPTIONAL")

        has_t3_t4_elem = any(
            _is_t3_t4(r.get("tier", ""))
            and str(r.get("stat", "")).lower() in ("earth", "fire", "air", "water")
            for r in rolls
        )
        if rarity == "rare" and has_t3_t4_elem:
            return EquipmentDecision(
                item_id=item_id,
                action="keep_sell_market",
                score=round(score, 2),
                reason="Rare item with T3/T4 mono-element roll — sell on Market (1% fee)",
            )

        # V2.5: Never auto-dismantle equipment with rarity >= rare (rare, epic, legendary, mythic, ...)
        if is_protected_dismantle_rarity(rarity) or is_protected_dismantle_rarity(def_rarity):
            eff_rarity = rarity if is_protected_dismantle_rarity(rarity) else def_rarity
            return EquipmentDecision(
                item_id=item_id,
                action="keep_protected",
                score=round(score, 2),
                reason=f"Protected rarity ({eff_rarity} >= rare) — never auto-dismantle",
                expected_dust=0,
            )

        # Otherwise dismantle junk into Memory Dust (respecting 999 cap)
        dust = dismantle_dust_yield(rarity, item_level)
        if dust <= 0:
            return EquipmentDecision(
                item_id=item_id,
                action="keep_protected",
                score=round(score, 2),
                reason=f"Zero dismantle dust yield for rarity={rarity} lv={item_level}",
                expected_dust=0,
            )
        if current_dust + dust > self.economy.memory_dust_cap:
            return EquipmentDecision(
                item_id=item_id,
                action="hold_dust_cap",
                score=round(score, 2),
                reason=f"Memory Dust near cap ({current_dust}+{dust} > {self.economy.memory_dust_cap}); sell Dust first",
                expected_dust=dust,
            )

        return EquipmentDecision(
            item_id=item_id,
            action="dismantle",
            score=round(score, 2),
            reason=f"Junk {rarity} Lv{item_level} ({card_slots} slots) -> dismantle for +{dust} Memory Dust",
            expected_dust=dust,
        )

    def should_allow_gold_spend(self, purpose: str, cost_gold: int, extra: Optional[dict[str, Any]] = None) -> tuple[bool, str]:
        """Strict Phase-1 anti-sink & no-onchain guard."""
        extra = extra or {}
        p = purpose.lower()

        if p in ("gold_exchange", "dawn_buy", "dawn_sell", "onchain_tx", "wallet_sign"):
            return False, "BLOCKED: Phase 1 forbids Gold Exchange / $DAWN / on-chain actions"

        if p == "guild_create":
            return False, "BLOCKED: Guild creation (10,000g) is a prohibited early gold sink"

        if p == "bank_expand":
            if cost_gold <= self.economy.max_bank_upgrade_cost and extra.get("bank_full", False):
                return True, f"Allowed Tier-1 bank expansion ({cost_gold}g) because Account Bank is full"
            return False, f"BLOCKED: Bank expansion ({cost_gold}g) exceeds policy cap ({self.economy.max_bank_upgrade_cost}g)"

        if p == "backpack_expand":
            if cost_gold <= self.economy.max_backpack_upgrade_cost:
                return True, "Allowed backpack expansion within policy"
            return False, f"BLOCKED: Backpack expansion ({cost_gold}g) avoided early"

        if p == "fortune_spin":
            spins_today = int(extra.get("spins_today", 0))
            has_horse = bool(extra.get("has_trail_horse", False))
            if has_horse:
                return False, "BLOCKED: Already own Trail Horse; Fortune Pavilion is negative EV"
            if spins_today >= self.economy.fortune_max_spins_per_day:
                return False, f"BLOCKED: Daily Fortune spin cap ({self.economy.fortune_max_spins_per_day}) reached"
            if cost_gold > self.economy.fortune_max_spin_cost:
                return False, f"BLOCKED: Spin cost {cost_gold}g > max {self.economy.fortune_max_spin_cost}g"
            return True, "Allowed single 50g daily Fortune spin for Trail Horse ticket"

        if p == "market_list":
            fee = market_listing_fee(int(extra.get("list_price", cost_gold)), self.economy.market_fee_rate)
            return True, f"Allowed Market listing (upfront 1% fee = {fee}g)"

        return False, f"BLOCKED: Unapproved gold spend category '{purpose}'"

    def evaluate_craft_arbitrage(
        self,
        expected_sell_price: int,
        material_cost_gold: int,
        craft_fee_gold: int = 0,
        min_profit_margin: float = 0.15,
    ) -> tuple[bool, int, float]:
        """Check whether crafting & selling on Market (1% upfront fee) is profitable."""
        fee = market_listing_fee(expected_sell_price, self.economy.market_fee_rate)
        total_cost = material_cost_gold + craft_fee_gold + fee
        net_profit = expected_sell_price - total_cost
        margin = net_profit / max(1, total_cost)
        return (net_profit > 0 and margin >= min_profit_margin), net_profit, round(margin, 4)

    def choose_battle_action(
        self,
        battle_state: dict[str, Any],
        primary_element: str,
        player_attrs: Optional[dict[str, int]] = None,
        rejected_keys: Optional[set[str]] = None,
        priority_monster_ids: Optional[list[str]] = None,
        char_id: Optional[str] = None,
    ) -> dict[str, Any]:
        """Choose next tactical battle command for Farstrider with LOS, barrier, & Challenge awareness."""
        rejected = rejected_keys or set()
        phase = battle_state.get("phase")
        units = battle_state.get("units", {}) or {}
        player = resolve_own_player_unit(battle_state, char_id=char_id)
        if phase == "PLACEMENT":
            if char_id and units and player is None:
                return {"type": "battle.noop", "reason": "own_unit_not_found"}
            return {"type": "battle.ready"}

        if player is None:
            if char_id:
                return {"type": "battle.noop", "reason": "own_unit_not_found"}
            return {"type": "battle.end_turn", "unitId": "player"}

        enemies = [u for u in units.values() if u.get("team") != "player" and u.get("alive")]
        if not player.get("alive", True) or not enemies:
            return {"type": "battle.end_turn", "unitId": str(player.get("id") or (f"player:{char_id}" if char_id else "player"))}

        player_id = str(player.get("id") or (f"player:{char_id}" if char_id else "player"))
        ap = int(player.get("ap", 0))
        mp = int(player.get("mp", 0))
        px, py = int(player["position"]["x"]), int(player["position"]["y"])
        walked_this_turn = int(player.get("walkedThisTurn", 0))
        casts_this_turn_map = player.get("castsThisTurn") or {}
        casts_on_target_map = player.get("castsOnTarget") or {}
        # Legacy test compatibility (`spellsCastThisTurn` list)
        legacy_casts = set(player.get("spellsCastThisTurn") or [])

        barriers = list(battle_state.get("barriers") or [])
        barrier_set = {(int(b["x"]), int(b["y"])) for b in barriers}
        arena_move_obs, arena_sight_obs = self.catalog.arena_obstacles(battle_state.get("arenaId"))
        other_units_pos = {
            (int(u["position"]["x"]), int(u["position"]["y"]))
            for u in units.values()
            if u.get("alive") and u.get("id") != player_id
        }
        move_blocked = barrier_set | arena_move_obs | other_units_pos
        spell_ranks = player.get("spellRanks") or battle_state.get("spellRanks") or {}

        challenge = battle_state.get("challenge") or {}
        ch_id = challenge.get("id", "")
        challenge_active = bool(
            self.combat.attempt_challenges
            and ch_id
            and str(challenge.get("status") or "").lower() not in ("failed", "completed")
        )
        marked_enemy_id = challenge.get("targetUnitId")

        # Collect active boss telegraph danger cells (Vitralis Shattering Brood, Matron Heartbreak, Stag Fading Memories)
        danger_cells: set[tuple[int, int]] = set()
        for u in units.values():
            if not u.get("alive") or u.get("team") == "player":
                continue
            for boss_key in ("vitralis", "matron", "stag"):
                binfo = u.get(boss_key)
                if isinstance(binfo, dict):
                    warn = binfo.get("warning")
                    if isinstance(warn, dict):
                        for cell in (warn.get("cells") or []):
                            if isinstance(cell, dict) and "x" in cell and "y" in cell:
                                danger_cells.add((int(cell["x"]), int(cell["y"])))

        # Detect live Broodmother Vitralis and whether her Refraction carapace is already cracked
        vitralis_unit = next(
            (u for u in enemies if isinstance(u.get("vitralis"), dict)),
            None,
        )
        vitralis_cracked = False
        if vitralis_unit is not None:
            v_info = vitralis_unit.get("vitralis") or {}
            vitralis_cracked = int(v_info.get("fissuredUntil") or 0) > int(vitralis_unit.get("turnsStarted") or 0)

        # Determine target priority respecting First Mark / Last Mark challenges & Vitralis Egg/Hatchling mechanics
        prior_ids = [str(x) for x in (priority_monster_ids or [])]

        def _is_egg_adjacent_to_vitralis(e: dict[str, Any]) -> bool:
            if vitralis_unit is None:
                return False
            vp = vitralis_unit.get("position") or {}
            ep = e.get("position") or {}
            if "x" not in vp or "y" not in vp or "x" not in ep or "y" not in ep:
                return False
            return abs(int(ep["x"]) - int(vp["x"])) + abs(int(ep["y"]) - int(vp["y"])) == 1

        def _enemy_prio_rank(e: dict[str, Any]) -> int:
            summon = e.get("summon")
            if isinstance(summon, dict):
                skind = str(summon.get("kind") or "")
                if skind == "egg":
                    # Adjacent Glass Egg cracks Vitralis's 40% Refraction + 25% Air res -> top priority!
                    if vitralis_unit is not None and not vitralis_cracked and _is_egg_adjacent_to_vitralis(e):
                        return -2
                    return -1
                if skind == "hatchling":
                    # Glasswing Hatchling (24 HP, 14 dmg/turn) -> eliminate ahead of boss!
                    return -1
            if not prior_ids:
                return 0
            mon = str(
                e.get("encounterType")
                or e.get("monsterId")
                or e.get("monsterType")
                or e.get("type")
                or e.get("kind")
                or ""
            )
            if mon in prior_ids:
                return prior_ids.index(mon)
            return len(prior_ids)

        def enemy_sort_key(e: dict[str, Any]) -> tuple[int, int, int, int]:
            eid = e.get("id", "")
            mark_rank = 0
            if challenge_active and marked_enemy_id:
                if ch_id == "first_mark":
                    mark_rank = -1 if eid == marked_enemy_id else 1
                elif ch_id == "last_mark" and len(enemies) > 1:
                    mark_rank = 1 if eid == marked_enemy_id else -1
            prio_rank = _enemy_prio_rank(e)
            dist = abs(int(e["position"]["x"]) - px) + abs(int(e["position"]["y"]) - py)
            return (mark_rank, prio_rank, int(e.get("hp", 9999)), dist)

        enemies.sort(key=enemy_sort_key)
        target = enemies[0]
        tx, ty = int(target["position"]["x"]), int(target["position"]["y"])
        dist = abs(tx - px) + abs(ty - py)

        # Challenge: Measured Steps -> max 1 MP walk per turn
        max_walk_allowed = 1 if (challenge_active and ch_id == "measured_steps") else mp
        remaining_walk = max(0, min(mp, max_walk_allowed - walked_this_turn))
        reachable = battle_reachable_cells(player["position"], remaining_walk, move_blocked)

        known_spells = (
            player.get("knownSpellIds")
            or battle_state.get("knownSpellIds")
            or player.get("spells")
            or ["farstrider_fleet_arrow", "farstrider_briar_pin", "farstrider_thorn_volley"]
        )
        # V2.7: Never let optional `versatile` (+35% bonus) cripple DPS in boss fights or on
        # mono-element builds with <2 direct-damage spells of `primary_element` (e.g. Air
        # Farstrider < Lv30 only has Fleet Arrow; spending it on Vitralis's 12-HP Glass Egg
        # under `versatile` locked out Fleet Arrow on the boss and caused 31-round turn_limit).
        is_boss_battle = any(
            isinstance(u.get("vitralis"), dict)
            or isinstance(u.get("matron"), dict)
            or isinstance(u.get("stag"), dict)
            or int(u.get("maxHp") or u.get("hp") or 0) >= 450
            for u in enemies
        )
        primary_dmg_spell_count = sum(
            1
            for sid in known_spells
            if (self.catalog.spells.get(sid) or {}).get("damage") is not None
            and (self.catalog.spells.get(sid) or {}).get("target") == "enemy"
            and str((self.catalog.spells.get(sid) or {}).get("element") or "") == primary_element
        )
        ignore_versatile = is_boss_battle or primary_dmg_spell_count < 2

        def _move_key(x: int, y: int) -> str:
            return f"move:{x},{y}"

        def _cast_key(sid: str, tid: str) -> str:
            return f"cast:{sid}:{tid}"

        def _can_cast_spell(sid: str, tgt: dict[str, Any], from_pos: dict[str, int]) -> Optional[int]:
            sp = self.catalog.spells.get(sid)
            if not sp or sp.get("damage") is None or sp.get("target") != "enemy":
                return None
            if int((player.get("cooldowns") or {}).get(sid, 0)) > 0:
                return None
            if int(sp.get("apCost", 99)) > ap:
                return None
            if _cast_key(sid, str(tgt["id"])) in rejected:
                return None
            max_turn = sp.get("maxCastsPerTurn")
            used_turn = int(casts_this_turn_map.get(sid, 0)) + (1 if sid in legacy_casts and sid not in casts_this_turn_map else 0)
            if max_turn is not None and used_turn >= int(max_turn):
                return None
            if challenge_active and ch_id == "versatile" and (not ignore_versatile) and used_turn >= 1:
                return None
            max_per_tgt = sp.get("maxCastsPerTarget")
            tgt_key = f"{sid}:{tgt['id']}"
            if max_per_tgt is not None and int(casts_on_target_map.get(tgt_key, 0)) >= int(max_per_tgt):
                return None
            fx, fy = int(from_pos["x"]), int(from_pos["y"])
            ex, ey = int(tgt["position"]["x"]), int(tgt["position"]["y"])
            d = abs(ex - fx) + abs(ey - fy)
            min_r = int(sp.get("minRange", 1))
            bonus_range = int((player.get("stats") or {}).get("range", 0)) if sp.get("rangeModifiable") else 0
            max_r = int(sp.get("maxRange", 1)) + bonus_range
            if not (min_r <= d <= max_r):
                return None
            if sp.get("castInLine") and fx != ex and fy != ey:
                return None
            los_occ = arena_sight_obs | {
                (int(u["position"]["x"]), int(u["position"]["y"]))
                for u in units.values()
                if u.get("alive") and u.get("id") not in (player_id, tgt.get("id"))
            }
            if not has_line_of_sight(from_pos, tgt["position"], barriers, los_occ):
                return None
            attrs = player_attrs or {primary_element: 20, "power": 0}
            elem_stat = int(attrs.get(primary_element, 0))
            power_stat = int(attrs.get("power", 0))
            sp_elem = str(sp.get("element", primary_element))
            sp_stat = int(attrs.get(sp_elem, elem_stat if sp_elem == primary_element else 0))
            enc_type = str(tgt.get("encounterType") or battle_state.get("encounterType") or "")
            cat_res = (self.catalog.monsters.get(enc_type) or {}).get("resistances") or {}
            summon_info = tgt.get("summon")
            boss_mod = 1.0
            if isinstance(summon_info, dict) and str(summon_info.get("kind") or "") == "egg":
                # Exact bundle rule (`src-BSBVqGDp.js` ut()): Glass Eggs have 0% resistance to all elements
                res = 0
            else:
                res = int((tgt.get("resistances") or cat_res).get(sp_elem, 0))
                t_vit = tgt.get("vitralis")
                if isinstance(t_vit, dict):
                    t_cracked = int(t_vit.get("fissuredUntil") or 0) > int(tgt.get("turnsStarted") or 0)
                    boss_mod = 1.0 if t_cracked else 0.6
                    if t_cracked and sp_elem == "air":
                        res = 0
            # Hunter's Mark boosts Earth hits by +50%
            if sp_elem == "earth" and any(
                isinstance(st, dict) and st.get("kind") == "mark"
                for st in (tgt.get("statuses") or [])
            ):
                boss_mod *= 1.5
            return compute_spell_damage(
                base_damage=int(sp["damage"]),
                element_stat=sp_stat,
                power_stat=power_stat,
                target_resistance=res,
                spell_rank=int(spell_ranks.get(sid, 1)),
                moving_sight_bonus=(walked_this_turn >= 2 and not bool(player.get("movingSightUsed", False))),
                boss_mod=boss_mod,
            )

        # 0. PRIORITY DODGE: Step out of marked boss telegraph cells (e.g. Shattering Brood 13 Air dmg)!
        # Prefer moving >= 2 cells to simultaneously activate Farstrider Moving Sight (+10% dmg + 5% shield).
        # V2.7: If `measured_steps` (1 MP) cannot escape a 5-cell telegraph cross, use full MP to dodge safely.
        if (px, py) in danger_cells and mp > 0:
            dodge_pool = reachable if (remaining_walk > 0 and reachable) else {}
            safe_dodge = [
                (cell, steps)
                for cell, steps in dodge_pool.items()
                if cell not in danger_cells
                and _move_key(cell[0], cell[1]) not in rejected
            ]
            if not safe_dodge and mp > remaining_walk:
                full_dodge_reach = battle_reachable_cells(player["position"], mp, move_blocked)
                safe_dodge = [
                    (cell, steps)
                    for cell, steps in full_dodge_reach.items()
                    if cell not in danger_cells
                    and _move_key(cell[0], cell[1]) not in rejected
                ]
            if safe_dodge:
                safe_dodge.sort(
                    key=lambda item: (
                        0 if any(_can_cast_spell(s, target, {"x": item[0][0], "y": item[0][1]}) is not None for s in known_spells) else (
                            1 if any(_can_cast_spell(s, e, {"x": item[0][0], "y": item[0][1]}) is not None for e in enemies for s in known_spells) else 2
                        ),
                        0 if min(abs(item[0][0] - int(e["position"]["x"])) + abs(item[0][1] - int(e["position"]["y"])) for e in enemies) >= 2 else 1,
                        0 if (walked_this_turn == 0 and item[1] >= 2) else 1,
                        -(min(abs(item[0][0] - int(e["position"]["x"])) + abs(item[0][1] - int(e["position"]["y"])) for e in enemies)),
                        item[1],
                    )
                )
                dest_x, dest_y = safe_dodge[0][0]
                return {"type": "battle.move", "unitId": player_id, "destination": {"x": dest_x, "y": dest_y}}

        # 1. If adjacent to an enemy (dist <= 1) and can step away (safe kiting + Distant Victory), move out!
        if dist <= 1 and remaining_walk > 0 and reachable:
            escape_cells = [
                (cell, steps)
                for cell, steps in reachable.items()
                if cell not in danger_cells
                and _move_key(cell[0], cell[1]) not in rejected
                and min(abs(cell[0] - int(e["position"]["x"])) + abs(cell[1] - int(e["position"]["y"])) for e in enemies) >= 2
            ]
            if not escape_cells:
                escape_cells = [
                    (cell, steps)
                    for cell, steps in reachable.items()
                    if cell not in danger_cells
                    and _move_key(cell[0], cell[1]) not in rejected
                    and (abs(cell[0] - tx) + abs(cell[1] - ty)) > dist
                ]
            if not escape_cells:
                escape_cells = [
                    (cell, steps)
                    for cell, steps in reachable.items()
                    if _move_key(cell[0], cell[1]) not in rejected
                    and (abs(cell[0] - tx) + abs(cell[1] - ty)) > dist
                ]
            if escape_cells:
                # Prefer moving away into range 2..6 with LOS (and >=2 steps for Moving Sight when safe)
                escape_cells.sort(
                    key=lambda item: (
                        0 if any(_can_cast_spell(s, target, {"x": item[0][0], "y": item[0][1]}) is not None for s in known_spells) else 1,
                        0 if (walked_this_turn == 0 and item[1] >= 2) else 1,
                        item[1],
                        -(abs(item[0][0] - tx) + abs(item[0][1] - ty)),
                    )
                )
                dest_x, dest_y = escape_cells[0][0]
                return {"type": "battle.move", "unitId": player_id, "destination": {"x": dest_x, "y": dest_y}}

        # 2. Leverage Farstrider passive Moving Sight (walk >= 2 cells for +10% dmg + 5% maxHP shield!)
        # Fixed V2.2: works at dist >= 2 (previously dist >= 3 left bot immobile at dist == 2 for 16 turns!)
        if (
            walked_this_turn == 0
            and remaining_walk >= 2
            and dist >= 2
            and ap >= 2
            and reachable
        ):
            ms_cells = [
                (cell, steps)
                for cell, steps in reachable.items()
                if steps >= 2
                and cell not in danger_cells
                and _move_key(cell[0], cell[1]) not in rejected
                and min(abs(cell[0] - int(e["position"]["x"])) + abs(cell[1] - int(e["position"]["y"])) for e in enemies) >= 2
                and 2 <= (abs(cell[0] - tx) + abs(cell[1] - ty)) <= 6
                and any(_can_cast_spell(s, target, {"x": cell[0], "y": cell[1]}) is not None for s in known_spells)
            ]
            if ms_cells:
                ms_cells.sort(
                    key=lambda item: (
                        0
                        if (
                            vitralis_unit is None
                            or target.get("id") == vitralis_unit.get("id")
                            or any(
                                _can_cast_spell(s, vitralis_unit, {"x": item[0][0], "y": item[0][1]}) is not None
                                for s in known_spells
                            )
                        )
                        else 1,
                        item[1],
                        -(min(abs(item[0][0] - int(e["position"]["x"])) + abs(item[0][1] - int(e["position"]["y"])) for e in enemies)),
                        -(abs(item[0][0] - tx) + abs(item[0][1] - ty)),
                    )
                )
                dest_x, dest_y = ms_cells[0][0]
                return {"type": "battle.move", "unitId": player_id, "destination": {"x": dest_x, "y": dest_y}}

        # 2b. For Earth builds with Hunter's Mark unlocked: apply mark (1 AP, +50% on next 2 Earth hits)
        # on high-HP primary target (e.g. boss) when we have >=4 AP to follow up with an Earth spell!
        if (
            primary_element == "earth"
            and "farstrider_hunters_mark" in known_spells
            and ap >= 4
            and int((player.get("cooldowns") or {}).get("farstrider_hunters_mark", 0)) == 0
            and int(target.get("hp", 0)) + int(target.get("shield", 0)) >= 60
            and not isinstance(target.get("summon"), dict)
            and not any(isinstance(st, dict) and st.get("kind") == "mark" for st in (target.get("statuses") or []))
            and _cast_key("farstrider_hunters_mark", str(target["id"])) not in rejected
        ):
            hm = self.catalog.spells.get("farstrider_hunters_mark") or {}
            hm_min = int(hm.get("minRange", 2))
            hm_max = int(hm.get("maxRange", 6)) + (int((player.get("stats") or {}).get("range", 0)) if hm.get("rangeModifiable", True) else 0)
            if hm_min <= dist <= hm_max:
                hm_los_occ = arena_sight_obs | {
                    (int(u["position"]["x"]), int(u["position"]["y"]))
                    for u in units.values()
                    if u.get("alive") and u.get("id") not in (player_id, target.get("id"))
                }
                if has_line_of_sight(player["position"], target["position"], barriers, hm_los_occ):
                    has_earth_followup = any(
                        (self.catalog.spells.get(s) or {}).get("element") == "earth"
                        and int((self.catalog.spells.get(s) or {}).get("apCost", 99)) <= (ap - 1)
                        and _can_cast_spell(s, target, player["position"]) is not None
                        for s in known_spells
                    )
                    if has_earth_followup:
                        return {
                            "type": "battle.cast",
                            "unitId": player_id,
                            "spellId": "farstrider_hunters_mark",
                            "targetUnitId": str(target["id"]),
                        }

        # 3. Cast highest-value spell on priority enemy (AP-efficient lethal kills on eggs/low-HP mobs!)
        has_custom_prio = bool(prior_ids) or any(isinstance(e.get("summon"), dict) for e in enemies)
        best_cast: Optional[tuple[int, str, str]] = None
        for tgt in enemies:
            tgt_ehp = max(0, int(tgt.get("hp", 0))) + max(0, int(tgt.get("shield", 0)))
            tgt_rank = _enemy_prio_rank(tgt)
            for sid in known_spells:
                dmg = _can_cast_spell(sid, tgt, player["position"])
                if dmg is not None:
                    sp = self.catalog.spells.get(sid) or {}
                    ap_cost = int(sp.get("apCost", 3))
                    is_lethal = tgt_ehp > 0 and dmg >= tgt_ehp
                    if is_lethal:
                        # Prefer cheapest AP lethal spell (e.g. 2-AP Fleet Arrow on 12-HP Glass Egg over 3-AP Thorn Volley)
                        dmg_score = 50000 - ap_cost * 2000 + min(dmg, tgt_ehp) * 10
                    else:
                        dmg_score = dmg * 10
                    target_tie = 5 if tgt["id"] == target["id"] else 0
                    if has_custom_prio:
                        score = (len(prior_ids) + 4 - tgt_rank) * 100000 + dmg_score + target_tie
                    else:
                        score = dmg_score + target_tie
                    if best_cast is None or score > best_cast[0]:
                        best_cast = (score, sid, str(tgt["id"]))
        if best_cast is not None:
            return {
                "type": "battle.cast",
                "unitId": player_id,
                "spellId": best_cast[1],
                "targetUnitId": best_cast[2],
            }

        # 4. If we still have AP & MP and no spell could hit (out of range or LOS blocked), move to a firing cell!
        if ap >= 2 and remaining_walk > 0 and reachable:
            # First try firing cells against priority target, then against any alive enemy (avoiding danger_cells)
            firing_cells = [
                (cell, steps)
                for cell, steps in reachable.items()
                if cell not in danger_cells
                and _move_key(cell[0], cell[1]) not in rejected
                and any(_can_cast_spell(s, target, {"x": cell[0], "y": cell[1]}) is not None for s in known_spells)
            ]
            if not firing_cells and len(enemies) > 1:
                firing_cells = [
                    (cell, steps)
                    for cell, steps in reachable.items()
                    if cell not in danger_cells
                    and _move_key(cell[0], cell[1]) not in rejected
                    and any(
                        _can_cast_spell(s, e, {"x": cell[0], "y": cell[1]}) is not None
                        for e in enemies
                        for s in known_spells
                    )
                ]
            if firing_cells:
                firing_cells.sort(
                    key=lambda item: (
                        0 if min(abs(item[0][0] - int(e["position"]["x"])) + abs(item[0][1] - int(e["position"]["y"])) for e in enemies) >= 2 else 1,
                        item[1],
                    )
                )
                dest_x, dest_y = firing_cells[0][0]
                return {"type": "battle.move", "unitId": player_id, "destination": {"x": dest_x, "y": dest_y}}

            # Multi-turn obstacle-aware BFS toward the nearest firing cell with clear LOS & range.
            # Prevents ping-pong oscillation behind wide walls (e.g., mosswake-fallen-timber-v1)
            # where greedy Manhattan distance traps player and enemy on opposite sides of an obstacle.
            full_dist = battle_reachable_cells(player["position"], 400, move_blocked)
            firing_goals: list[tuple[tuple[int, int], int]] = [
                (cell, dsteps)
                for cell, dsteps in full_dist.items()
                if cell not in danger_cells
                and any(_can_cast_spell(s, target, {"x": cell[0], "y": cell[1]}) is not None for s in known_spells)
            ]
            if not firing_goals and len(enemies) > 1:
                firing_goals = [
                    (cell, dsteps)
                    for cell, dsteps in full_dist.items()
                    if cell not in danger_cells
                    and any(
                        _can_cast_spell(s, e, {"x": cell[0], "y": cell[1]}) is not None
                        for e in enemies
                        for s in known_spells
                    )
                ]
            if firing_goals:
                firing_goals.sort(
                    key=lambda item: (
                        item[1],
                        0 if min(abs(item[0][0] - int(e["position"]["x"])) + abs(item[0][1] - int(e["position"]["y"])) for e in enemies) >= 2 else 1,
                        abs(item[0][0] - tx) + abs(item[0][1] - ty),
                    )
                )
                gx, gy = firing_goals[0][0]
                goal_dist = battle_reachable_cells({"x": gx, "y": gy}, 400, move_blocked)
                goal_dist[(gx, gy)] = 0
                cur_goal_d = goal_dist.get((px, py), 9999)
                progress_cells = [
                    (cell, steps, goal_dist[cell])
                    for cell, steps in reachable.items()
                    if cell not in danger_cells
                    and _move_key(cell[0], cell[1]) not in rejected
                    and cell in goal_dist
                    and goal_dist[cell] < cur_goal_d
                ]
                if progress_cells:
                    progress_cells.sort(
                        key=lambda item: (
                            item[2],
                            0 if min(abs(item[0][0] - int(e["position"]["x"])) + abs(item[0][1] - int(e["position"]["y"])) for e in enemies) >= 2 else 1,
                            item[1],
                        )
                    )
                    dest_x, dest_y = progress_cells[0][0]
                    return {"type": "battle.move", "unitId": player_id, "destination": {"x": dest_x, "y": dest_y}}

            # Otherwise move closer to target (stopping at range >= 2), or sidestep around LOS obstacle
            if dist > 5:
                closer = [
                    (cell, steps)
                    for cell, steps in reachable.items()
                    if cell not in danger_cells
                    and _move_key(cell[0], cell[1]) not in rejected
                    and (abs(cell[0] - tx) + abs(cell[1] - ty)) < dist
                    and (abs(cell[0] - tx) + abs(cell[1] - ty)) >= 2
                ]
                if closer:
                    closer.sort(key=lambda item: (abs(item[0][0] - tx) + abs(item[0][1] - ty), item[1]))
                    dest_x, dest_y = closer[0][0]
                    return {"type": "battle.move", "unitId": player_id, "destination": {"x": dest_x, "y": dest_y}}
            elif walked_this_turn == 0:
                # Within range 2..5 but LOS is blocked -> reposition laterally around obstacle
                reposition = [
                    (cell, steps)
                    for cell, steps in reachable.items()
                    if cell not in danger_cells
                    and _move_key(cell[0], cell[1]) not in rejected
                    and min(abs(cell[0] - int(e["position"]["x"])) + abs(cell[1] - int(e["position"]["y"])) for e in enemies) >= 2
                    and 2 <= (abs(cell[0] - tx) + abs(cell[1] - ty)) <= 6
                ]
                if reposition:
                    reposition.sort(key=lambda item: (-item[1], abs(item[0][0] - tx) + abs(item[0][1] - ty)))
                    dest_x, dest_y = reposition[0][0]
                    return {"type": "battle.move", "unitId": player_id, "destination": {"x": dest_x, "y": dest_y}}

        # 5. Challenge: Wanderer -> end turn on a different cell than start (avoiding danger_cells)
        if (
            challenge_active
            and ch_id == "wanderer"
            and walked_this_turn == 0
            and remaining_walk > 0
            and reachable
        ):
            safe_step = [
                (cell, steps)
                for cell, steps in reachable.items()
                if steps == 1
                and cell not in danger_cells
                and _move_key(cell[0], cell[1]) not in rejected
                and min(abs(cell[0] - int(e["position"]["x"])) + abs(cell[1] - int(e["position"]["y"])) for e in enemies) >= 2
            ]
            if safe_step:
                dest_x, dest_y = safe_step[0][0]
                return {"type": "battle.move", "unitId": player_id, "destination": {"x": dest_x, "y": dest_y}}

        return {"type": "battle.end_turn", "unitId": player_id}
