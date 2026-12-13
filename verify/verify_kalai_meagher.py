#!/usr/bin/env python3
# Copyright 2026 Lucas Daniel Flowers
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Standalone certificate verifier for intersecting families of polygon triangulations.

Uses only the Python 3 standard library (`fractions`, `gzip`, `itertools`, `json`, `math`, `pathlib`, `sys`)
and the relative compressed certificate bundle `./certificates.json.gz`.

Checks:
  1. Convex n-gon chords, crossing relation, (n - 3)-chord triangulations, and ears
     constructed directly from the mathematical specification matching `Challenge.lean`.
  2. Catalan triangulation counts C_{n-2} and ear-star counts C_{n-3} for 4 <= n <= 10.
  3. All 7 static D_n-peeled EKR and ear-star equality certificates (4 <= n <= 10).
  4. All 3 static D_n-peeled Hilton-Milner certificates (n = 6, 7, 8: values 4, 11, 32)
     plus the explicit 107-element non-star 9-gon witness (HM(9) >= 107).
  5. All 5 exact rational primal and irreducible dual fractional-clique certificates
     (n = 4..8: values 1, 5/2, 6, 63/4, 133/3), G_n degree spans, and global smallest
     dual support sizes (1, 5, 6) at n = 4, 5, 6.
  6. Nine negative-control tamper checks confirming corrupted certificates are rejected.
"""

from fractions import Fraction
import gzip
import itertools
import json
import math
from pathlib import Path
import sys

sys.setrecursionlimit(25000)
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")

CERT_BUNDLE = Path(__file__).resolve().parent / "certificates.json.gz"

EXPECTED_HM = {6: 4, 7: 11, 8: 32}
EXPECTED_DEGREE_SPAN = {4: (0, 0), 5: (2, 2), 6: (8, 9), 7: (27, 30), 8: (89, 105)}
EXPECTED_ACTIVE_DISJOINT_COUNT = {4: 1, 5: 5, 6: 15}
EXPECTED_OMEGA_F = {
    4: Fraction(1, 1),
    5: Fraction(5, 2),
    6: Fraction(6, 1),
    7: Fraction(63, 4),
    8: Fraction(133, 3),
}


class CertificateVerificationError(Exception):
    """Raised whenever a certificate invariant or specification check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CertificateVerificationError(msg)


# ============================================================================
# 1. Specification Definitions Matching Challenge.lean
# ============================================================================

def is_chord(n: int, c: tuple[int, int]) -> bool:
    a, b = c
    return (
        isinstance(a, int)
        and isinstance(b, int)
        and a >= 0
        and (a + 2 <= b)
        and (b < n)
        and not (a == 0 and b == n - 1)
    )


def crosses(c: tuple[int, int], d: tuple[int, int]) -> bool:
    return (c[0] < d[0] < c[1] < d[1]) or (d[0] < c[0] < d[1] < c[1])


def is_triangulation(n: int, tri: frozenset[tuple[int, int]]) -> bool:
    if len(tri) != n - 3:
        return False
    for c in tri:
        if not is_chord(n, c):
            return False
    t_list = list(tri)
    for i, c in enumerate(t_list):
        for d in t_list[i + 1 :]:
            if crosses(c, d) or crosses(d, c):
                return False
    return True


def is_ear(n: int, c: tuple[int, int]) -> bool:
    return is_chord(n, c) and (
        c[1] == c[0] + 2
        or (c[0] == 0 and c[1] == n - 2)
        or (c[0] == 1 and c[1] == n - 1)
    )


def catalan_exact(k: int) -> int:
    return math.comb(2 * k, k) // (k + 1)


def enumerate_all_triangulations_from_chords(
    n: int,
) -> tuple[list[tuple[int, int]], set[frozenset[tuple[int, int]]]]:
    """Enumerate all (n - 3)-element pairwise non-crossing chord subsets for an n-gon."""
    all_chords = [
        (a, b)
        for a in range(n)
        for b in range(a + 2, n)
        if is_chord(n, (a, b))
    ]
    num_chords = len(all_chords)
    require(num_chords == n * (n - 3) // 2, f"Unexpected chord count {num_chords} for n={n}")

    compat_after: list[set[int]] = []
    for i in range(num_chords):
        ci = all_chords[i]
        compat_i = {
            j
            for j in range(i + 1, num_chords)
            if not crosses(ci, all_chords[j]) and not crosses(all_chords[j], ci)
        }
        compat_after.append(compat_i)

    need = n - 3
    found: set[frozenset[tuple[int, int]]] = set()

    def backtrack(chosen_indices: list[int], allowed: set[int]) -> None:
        rem_needed = need - len(chosen_indices)
        if rem_needed == 0:
            tri = frozenset(all_chords[idx] for idx in chosen_indices)
            require(is_triangulation(n, tri), "Generated chord set failed is_triangulation")
            found.add(tri)
            return
        if len(allowed) < rem_needed:
            return
        for j in sorted(allowed):
            backtrack(chosen_indices + [j], allowed & compat_after[j])

    backtrack([], set(range(num_chords)))
    expected_total = catalan_exact(n - 2)
    require(
        len(found) == expected_total,
        f"Expected C_{{n-2}}={expected_total} triangulations at n={n}, got {len(found)}",
    )
    return all_chords, found


def verify_catalan_and_ear_stars(
    n: int,
    cached_universe: dict[int, tuple[list[tuple[int, int]], set[frozenset[tuple[int, int]]]]],
) -> dict:
    """Verify Catalan triangulation count C_{n-2} and ear-star count C_{n-3} for n."""
    if n not in cached_universe:
        cached_universe[n] = enumerate_all_triangulations_from_chords(n)
    all_chords, universe_tris = cached_universe[n]

    c_n_minus_2 = catalan_exact(n - 2)
    c_n_minus_3 = catalan_exact(n - 3)
    require(len(universe_tris) == c_n_minus_2, f"Triangulation count mismatch at n={n}")

    ears = [c for c in all_chords if is_ear(n, c)]
    expected_ears = 2 if n == 4 else n
    require(len(ears) == expected_ears, f"Expected {expected_ears} ears at n={n}, got {len(ears)}")

    for ear in ears:
        star = [tri for tri in universe_tris if ear in tri]
        require(
            len(star) == c_n_minus_3,
            f"Ear-star of {ear} at n={n} has size {len(star)} != C_{{n-3}}={c_n_minus_3}",
        )
        for i, t_a in enumerate(star):
            for t_b in star[i + 1 :]:
                require(not t_a.isdisjoint(t_b), f"Disjoint pair inside ear-star of {ear} at n={n}")

    return {
        "n": n,
        "chords": len(all_chords),
        "ears": len(ears),
        "triangulations_C_n_minus_2": len(universe_tris),
        "ear_star_C_n_minus_3": c_n_minus_3,
    }


# ============================================================================
# 2. Bijection, Dihedral Automorphisms, and Orbit Partition Verification
# ============================================================================

def verify_common_triangulation_table(
    cert: dict,
    cached_universe: dict[int, tuple[list[tuple[int, int]], set[frozenset[tuple[int, int]]]]],
) -> tuple[int, list[tuple[int, int]], list[frozenset[tuple[int, int]]], list[set[int]]]:
    n = cert["n"]
    require(isinstance(n, int) and n >= 4, f"Invalid n={n}")
    if n not in cached_universe:
        cached_universe[n] = enumerate_all_triangulations_from_chords(n)
    canonical_chords, universe_tris = cached_universe[n]

    cert_chords = [tuple(c) for c in cert["chords"]]
    require(len(cert_chords) == len(canonical_chords), f"Chord count mismatch at n={n}")
    require(len(set(cert_chords)) == len(cert_chords), f"Duplicate chords in certificate at n={n}")
    for c in cert_chords:
        require(is_chord(n, c), f"Invalid chord {c} at n={n}")
    require(set(cert_chords) == set(canonical_chords), f"Chord set mismatch at n={n}")

    num_tris = cert["M_triangulations"]
    require(num_tris == len(universe_tris), f"M={num_tris} != |universe|={len(universe_tris)} at n={n}")
    tri_chords_raw = cert["tri_chords"]
    tri_masks_raw = cert["tri_masks"]
    require(
        len(tri_chords_raw) == num_tris and len(tri_masks_raw) == num_tris,
        "Length mismatch in tri_chords/tri_masks",
    )

    tris_sets: list[frozenset[tuple[int, int]]] = []
    for idx in range(num_tris):
        t_list = [tuple(c) for c in tri_chords_raw[idx]]
        require(len(t_list) == len(set(t_list)), f"Duplicate chord inside triangulation {idx}")
        tri = frozenset(t_list)
        require(is_triangulation(n, tri), f"Entry {idx} failed IsTriangulation at n={n}")
        expected_mask = 0
        for k, ch in enumerate(cert_chords):
            if ch in tri:
                expected_mask |= 1 << k
        require(tri_masks_raw[idx] == expected_mask, f"Bitmask mismatch on triangulation {idx} at n={n}")
        tris_sets.append(tri)

    require(
        set(tris_sets) == universe_tris,
        f"Certificate triangulations do not biject onto full IsTriangulation set at n={n}",
    )

    nbrs = [set() for _ in range(num_tris)]
    for u in range(num_tris):
        tu = tris_sets[u]
        for v in range(u + 1, num_tris):
            if not tu.isdisjoint(tris_sets[v]):
                nbrs[u].add(v)
                nbrs[v].add(u)

    d_perms = cert["dihedral_perms"]
    require(len(d_perms) == 2 * n, f"Expected {2 * n} dihedral permutations, got {len(d_perms)}")
    seen_group_elems = set()
    tri_index_map = {tri: i for i, tri in enumerate(tris_sets)}
    for entry in d_perms:
        refl = bool(entry["refl"])
        shift = int(entry["shift"])
        perm = entry["perm"]
        require(0 <= shift < n, f"Invalid dihedral shift {shift}")
        require((refl, shift) not in seen_group_elems, f"Duplicate dihedral element {(refl, shift)}")
        seen_group_elems.add((refl, shift))
        require(
            len(perm) == num_tris and set(perm) == set(range(num_tris)),
            "Dihedral permutation is not a bijection on 0..M-1",
        )
        for u in range(num_tris):
            mapped_chords = set()
            for a, b in tris_sets[u]:
                va = ((-a if refl else a) + shift) % n
                vb = ((-b if refl else b) + shift) % n
                if va > vb:
                    va, vb = vb, va
                mapped_chords.add((va, vb))
            mapped_tri = frozenset(mapped_chords)
            require(
                tri_index_map.get(mapped_tri) == perm[u],
                f"Dihedral action mismatch at u={u}, refl={refl}, shift={shift}",
            )
        for u in range(num_tris):
            mapped_nbrs = {perm[v] for v in nbrs[u]}
            require(
                mapped_nbrs == nbrs[perm[u]],
                f"Dihedral permutation failed intersection-graph automorphism at u={u}",
            )

    return n, cert_chords, tris_sets, nbrs


def verify_orbit_partition(cert: dict, num_tris: int) -> list[dict]:
    """Verify D_n orbit closure g(O_j) = O_j, transitivity to rep, and partition coverage."""
    orbits = cert["orbits"]
    d_perms = [entry["perm"] for entry in cert["dihedral_perms"]]
    covered = set()
    for idx_o, orb in enumerate(orbits):
        require(orb["orbit_idx"] == idx_o, f"Out-of-order orbit_idx {orb['orbit_idx']}")
        rep = orb["rep"]
        require(0 <= rep < num_tris, f"Invalid orbit rep {rep}")
        rec_list = orb["orbit_members"]
        rec_members = set(rec_list)
        require(len(rec_list) == len(rec_members) and len(rec_members) >= 1, "Invalid orbit_members")
        require(rep in rec_members, f"Representative {rep} not in orbit {idx_o}")
        for perm in d_perms:
            image = {perm[u] for u in rec_members}
            require(image == rec_members, f"Orbit {idx_o} not closed under D_n action")
        rep_orbit = {perm[rep] for perm in d_perms}
        for u in rec_members:
            require(u in rep_orbit, f"Orbit member {u} not reachable from rep {rep} in orbit {idx_o}")
        require(rec_members == rep_orbit, f"Orbit {idx_o} members mismatch D_n orbit of {rep}")
        require(covered.isdisjoint(rec_members), f"Overlapping D_n orbits at {idx_o}")
        covered |= rec_members
    require(covered == set(range(num_tris)), "D_n orbits do not partition 0..M-1")
    return orbits


# ============================================================================
# 3. Static D_n-Peeled EKR and Ear-Star Equality Certificates (4 <= n <= 10)
# ============================================================================

def verify_ekr_certificate(
    cert: dict,
    cached_universe: dict,
    check_catalan_value: bool = True,
) -> dict:
    require(cert.get("schema") == "kalai_meagher_dn_peeled_static_tree_v1", "Invalid EKR schema tag")
    n, chords, tris_sets, nbrs = verify_common_triangulation_table(cert, cached_universe)
    num_tris = len(tris_sets)
    target = cert["catalan_target"]
    require(isinstance(target, int) and target >= 1, f"Invalid target {target}")
    if check_catalan_value:
        require(target == catalan_exact(n - 3), f"target={target} != C_{{n-3}}={catalan_exact(n - 3)}")

    true_ear_indices = {i for i, c in enumerate(chords) if is_ear(n, c)}
    require(set(cert["ear_chord_indices"]) == true_ear_indices, f"Ear chord index set mismatch at n={n}")
    full_ear_stars = {
        e_idx: {u for u in range(num_tris) if chords[e_idx] in tris_sets[u]}
        for e_idx in true_ear_indices
    }
    for star_set in full_ear_stars.values():
        require(len(star_set) == catalan_exact(n - 3), f"Ear-star size != C_{{n-3}} at n={n}")

    orbits = verify_orbit_partition(cert, num_tris)
    nodes_checked = 0
    ear_hits_checked = 0

    def check_node(node: dict, clique: list[int], cand: set[int]) -> None:
        nonlocal nodes_checked, ear_hits_checked
        nodes_checked += 1
        depth = len(clique)
        require(node.get("depth") == depth, f"Depth mismatch: node={node.get('depth')}, actual={depth}")

        q_set = set(clique)
        require(len(q_set) == depth, "Duplicate triangulation in active clique")
        for i_a, u in enumerate(clique):
            for v in clique[i_a + 1 :]:
                require(not tris_sets[u].isdisjoint(tris_sets[v]), f"Disjoint pair ({u}, {v}) in active clique")
        for u in cand:
            require(u not in q_set, f"Candidate {u} already in active clique")
            for q in clique:
                require(u in nbrs[q], f"Candidate {u} does not intersect {q} in active clique")

        ntype = node.get("type")
        if ntype == "leaf":
            require(len(cand) == 0, f"Leaf node has non-empty candidate set of size {len(cand)}")
            require(depth <= target, f"Leaf clique size {depth} exceeds target {target}")
            if depth == target:
                require(node.get("hit") is True, "Target-size leaf marked hit=False")
                e_idx = node.get("ear_chord_idx")
                require(isinstance(e_idx, int) and 0 <= e_idx < len(chords), f"Invalid ear_chord_idx {e_idx}")
                e_chord = chords[e_idx]
                require(list(e_chord) == node.get("ear_chord"), "ear_chord tuple mismatch")
                require(is_ear(n, e_chord), f"Leaf witness chord {e_chord} is not an ear at n={n}")
                require(
                    q_set == full_ear_stars[e_idx],
                    f"Clique of size {target} does not equal full ear-star of {e_chord}",
                )
                ear_hits_checked += 1
            else:
                require(node.get("hit") is False, "Subtarget leaf marked hit=True")
        elif ntype == "branch_prune":
            require(depth < target, f"branch_prune node at depth {depth} >= target {target}")
            expected_bound = target - depth - 1
            bound = node.get("color_bound")
            require(bound == expected_bound, f"Invalid color_bound {bound}, expected {expected_bound}")
            require(depth + bound < target, f"Failed depth + color_bound < target at depth {depth}")

            cur_cand = set(cand)
            for br in node.get("branches", []):
                v = br["v"]
                require(v in cur_cand, f"Branched vertex {v} not in current candidate set")
                cur_cand.remove(v)
                check_node(br["child"], clique + [v], cur_cand & nbrs[v])

            coloring = node.get("pruned_coloring", [])
            require(len(coloring) == len(cur_cand), f"Coloring length {len(coloring)} != |P|={len(cur_cand)}")
            seen_p = set()
            color_classes: dict[int, list[int]] = {}
            for pair in coloring:
                require(isinstance(pair, list) and len(pair) == 2, "Invalid [u, c] coloring entry")
                u, c = pair
                require(isinstance(u, int) and isinstance(c, int), "Non-integer [u, c] coloring entry")
                require(u in cur_cand and u not in seen_p, f"Invalid or duplicate vertex {u} in pruned_coloring")
                require(
                    0 <= c < bound,
                    f"Color {c} out of range [0, {bound}) at depth {depth}, target {target}",
                )
                seen_p.add(u)
                for prev_u in color_classes.get(c, ()):
                    require(
                        tris_sets[u].isdisjoint(tris_sets[prev_u]),
                        f"Coloring conflict: same color {c} assigned to intersecting triangulations {u} and {prev_u}",
                    )
                color_classes.setdefault(c, []).append(u)
            require(seen_p == cur_cand, "pruned_coloring did not cover remainder set P")
        else:
            raise CertificateVerificationError(f"Unknown EKR node type {ntype!r}")

    avail_global = set(range(num_tris))
    for orb in orbits:
        rep = orb["rep"]
        require(rep in avail_global, f"Orbit rep {rep} missing from avail_global")
        init_cand = (avail_global - {rep}) & nbrs[rep]
        check_node(orb["root_tree"], [rep], init_cand)
        avail_global -= set(orb["orbit_members"])
    require(len(avail_global) == 0, "avail_global not empty after peeling all orbits")
    require(ear_hits_checked >= 1, f"Zero ear-star leaves verified at n={n}")

    return {
        "n": n,
        "M": num_tris,
        "target": target,
        "orbits": len(orbits),
        "nodes_verified": nodes_checked,
        "ear_star_leaves_verified": ear_hits_checked,
    }


# ============================================================================
# 4. Static D_n-Peeled Hilton-Milner Certificates (n = 6, 7, 8)
# ============================================================================

def verify_hm_certificate(
    cert: dict,
    cached_universe: dict,
    check_expected_value: bool = True,
) -> dict:
    require(cert.get("schema") == "kalai_meagher_hilton_milner_dn_static_tree_v1", "Invalid HM schema tag")
    n, chords, tris_sets, nbrs = verify_common_triangulation_table(cert, cached_universe)
    num_tris = len(tris_sets)
    hm_max = cert["hm_max"]
    target = cert["upper_bound_target"]
    if check_expected_value and n in EXPECTED_HM:
        require(hm_max == EXPECTED_HM[n], f"Expected HM({n})={EXPECTED_HM[n]}, got {hm_max}")
    require(target == hm_max + 1, f"upper_bound_target={target} != hm_max + 1 = {hm_max + 1}")
    require(0 < hm_max < catalan_exact(n - 3), f"Invalid hm_max={hm_max} vs C_{{n-3}}={catalan_exact(n - 3)}")

    wit = cert["witness"]
    w_indices = wit["triangulation_indices"]
    w_tris_raw = wit["triangulations"]
    require(
        len(w_indices) == hm_max and len(set(w_indices)) == hm_max,
        "Witness indices do not have size hm_max or contain duplicates",
    )
    require(len(w_tris_raw) == hm_max, "Witness explicit triangulations count mismatch")

    w_sets = []
    for idx_pos, u in enumerate(w_indices):
        require(0 <= u < num_tris, f"Witness index {u} out of range")
        explicit_tri = frozenset(tuple(c) for c in w_tris_raw[idx_pos])
        require(is_triangulation(n, explicit_tri), "Explicit witness triangulation failed IsTriangulation")
        require(explicit_tri == tris_sets[u], "Explicit witness triangulation does not match table index")
        w_sets.append(explicit_tri)

    for i_a in range(hm_max):
        for i_b in range(i_a + 1, hm_max):
            require(not w_sets[i_a].isdisjoint(w_sets[i_b]), f"HM witness pair ({i_a}, {i_b}) is disjoint")

    common_chords = set(w_sets[0])
    for s_tri in w_sets[1:]:
        common_chords &= s_tri
    require(len(common_chords) == 0, f"HM witness is a star (shares common chords {common_chords})")

    orbits = verify_orbit_partition(cert, num_tris)
    nodes_checked = 0

    def check_hm_node(node: dict, clique: list[int], cand: set[int]) -> None:
        nonlocal nodes_checked
        nodes_checked += 1
        depth = len(clique)
        require(node.get("depth") == depth, f"HM depth mismatch: {node.get('depth')} vs {depth}")

        q_set = set(clique)
        require(len(q_set) == depth, "Duplicate vertex in HM clique")
        for i_a, u in enumerate(clique):
            for v in clique[i_a + 1 :]:
                require(not tris_sets[u].isdisjoint(tris_sets[v]), "Disjoint pair in HM clique")
        for u in cand:
            require(u not in q_set and all(u in nbrs[q] for q in clique), "Invalid HM candidate set")

        ntype = node.get("type")
        if ntype == "leaf":
            require(len(cand) == 0, "HM leaf has non-empty candidate set")
            reason = node.get("reason")
            if reason == "subtarget":
                require(depth < target, f"HM subtarget leaf has depth={depth} >= target={target}")
            elif reason == "common_chord":
                c_idx = node.get("common_chord_idx")
                require(isinstance(c_idx, int) and 0 <= c_idx < len(chords), "Invalid common_chord_idx")
                ch = chords[c_idx]
                require(list(ch) == node.get("common_chord"), "common_chord tuple mismatch")
                require(all(ch in tris_sets[q] for q in clique), f"Common chord {ch} missing from HM clique")
            else:
                raise CertificateVerificationError(f"Unknown HM leaf reason {reason!r}")
        elif ntype == "branch_prune":
            cur_cand = set(cand)
            for br in node.get("branches", []):
                v = br["v"]
                require(v in cur_cand, f"HM branch vertex {v} not in cur_cand")
                cur_cand.remove(v)
                check_hm_node(br["child"], clique + [v], cur_cand & nbrs[v])

            ptype = node.get("prune_type")
            if ptype == "coloring":
                require(depth < target, f"HM coloring prune at depth={depth} >= target={target}")
                bound = target - depth - 1
                require(node.get("color_bound") == bound, f"HM color_bound mismatch: {node.get('color_bound')} != {bound}")
                require(depth + bound < target, "Failed HM depth + color_bound < target")
                coloring = node.get("pruned_coloring", [])
                require(len(coloring) == len(cur_cand), "HM pruned_coloring size mismatch")
                seen_p = set()
                by_c: dict[int, list[int]] = {}
                for u, c in coloring:
                    require(u in cur_cand and u not in seen_p, "Invalid vertex in HM pruned_coloring")
                    require(0 <= c < bound, f"HM color {c} out of range [0, {bound})")
                    seen_p.add(u)
                    for prev_u in by_c.get(c, ()):
                        require(tris_sets[u].isdisjoint(tris_sets[prev_u]), "HM coloring conflict")
                    by_c.setdefault(c, []).append(u)
                require(seen_p == cur_cand, "HM coloring missed remainder vertex")
            elif ptype == "common_chord":
                c_idx = node.get("common_chord_idx")
                require(isinstance(c_idx, int) and 0 <= c_idx < len(chords), "Invalid HM common_chord_idx")
                ch = chords[c_idx]
                require(list(ch) == node.get("common_chord"), "HM common_chord tuple mismatch")
                for q in clique:
                    require(ch in tris_sets[q], f"Chord {ch} missing from Q member {q}")
                for u in cur_cand:
                    require(ch in tris_sets[u], f"Chord {ch} missing from unbranched remainder vertex {u}")
            else:
                raise CertificateVerificationError(f"Unknown HM prune_type {ptype!r}")
        else:
            raise CertificateVerificationError(f"Unknown HM node type {ntype!r}")

    avail_global = set(range(num_tris))
    for orb in orbits:
        rep = orb["rep"]
        require(rep in avail_global, "HM orbit rep missing")
        init_cand = (avail_global - {rep}) & nbrs[rep]
        check_hm_node(orb["root_tree"], [rep], init_cand)
        avail_global -= set(orb["orbit_members"])
    require(len(avail_global) == 0, "HM avail_global not empty")

    return {
        "n": n,
        "M": num_tris,
        "hm_value": hm_max,
        "upper_bound_target": target,
        "orbits": len(orbits),
        "nodes_verified": nodes_checked,
    }


def verify_hm9_lower_bound_witness(cached_universe: dict) -> dict:
    """Verify explicit 107-element non-star intersecting witness W_9 in T_9 (HM(9) >= 107)."""
    if 9 not in cached_universe:
        cached_universe[9] = enumerate_all_triangulations_from_chords(9)
    all_chords, universe_tris = cached_universe[9]
    require(len(all_chords) == 27 and len(universe_tris) == 429, "Unexpected n=9 chord/triangulation counts")

    t0 = frozenset({(0, 3), (0, 5), (0, 7), (1, 3), (3, 5), (5, 7)})
    require(is_triangulation(9, t0) and t0 in universe_tris, "Seed triangulation T_0 is not in T_9")
    ear = (0, 2)
    require(is_ear(9, ear) and ear not in t0, "Ear (0, 2) invalid or unexpectedly in T_0")

    star_hits = sorted(
        (tri for tri in universe_tris if ear in tri and not tri.isdisjoint(t0)),
        key=lambda tri: sorted(tri),
    )
    require(len(star_hits) == 106, f"Expected 106 Star_9((0, 2)) neighbors of T_0, got {len(star_hits)}")
    w9 = [t0] + star_hits
    require(len(w9) == 107 and len(set(w9)) == 107, "Expected |W_9| = 107 distinct triangulations")

    for i_a in range(len(w9)):
        for i_b in range(i_a + 1, len(w9)):
            require(not w9[i_a].isdisjoint(w9[i_b]), f"Disjoint pair ({i_a}, {i_b}) in W_9")

    for ch in all_chords:
        require(any(ch not in tri for tri in w9), f"Chord {ch} belongs to every member of W_9")
    common_chords = set(w9[0]).intersection(*w9[1:])
    require(len(common_chords) == 0, f"W_9 shares common chords {common_chords}")

    return {
        "n": 9,
        "M": len(universe_tris),
        "chords": len(all_chords),
        "ear": list(ear),
        "star_neighbors": len(star_hits),
        "hm_lower_bound": len(w9),
        "common_chords": len(common_chords),
    }


# ============================================================================
# 5. Primal and Irreducible Dual Fractional-Clique Certificates (n = 4..8)
# ============================================================================

def parse_reduced_fraction(pair: list[int]) -> Fraction:
    require(isinstance(pair, list) and len(pair) == 2, f"Invalid fraction pair {pair!r}")
    num, den = pair
    require(isinstance(num, int) and isinstance(den, int) and den > 0, f"Invalid num/den {pair!r}")
    require(math.gcd(abs(num), den) == 1, f"Unreduced fraction {num}/{den}")
    return Fraction(num, den)


def enumerate_all_disjoint_sets_from_chord_sets(
    tris_sets: list[frozenset[tuple[int, int]]],
) -> list[tuple[int, ...]]:
    """Enumerate every non-empty pairwise chord-disjoint subset of triangulations."""
    num_tris = len(tris_sets)
    disj_after = [
        {v for v in range(u + 1, num_tris) if tris_sets[u].isdisjoint(tris_sets[v])}
        for u in range(num_tris)
    ]
    all_disjoint: list[tuple[int, ...]] = []

    def rec(cur: tuple[int, ...], allowed: set[int]) -> None:
        if cur:
            all_disjoint.append(cur)
        for v in sorted(allowed):
            rec(cur + (v,), allowed & disj_after[v])

    rec((), set(range(num_tris)))
    return all_disjoint


def rational_column_rank(num_rows: int, cover_indices: list[list[int]]) -> int:
    """Compute the exact column rank over Q of the M x s 0-1 cover incidence matrix."""
    num_cols = len(cover_indices)
    mat = [[Fraction(0, 1) for _ in range(num_cols)] for _ in range(num_rows)]
    for col, ind in enumerate(cover_indices):
        for row in ind:
            mat[row][col] = Fraction(1, 1)
    rank = 0
    for col in range(num_cols):
        piv = next((r for r in range(rank, num_rows) if mat[r][col] != 0), None)
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        piv_val = mat[rank][col]
        mat[rank] = [val / piv_val for val in mat[rank]]
        for r in range(num_rows):
            if r != rank and mat[r][col] != 0:
                factor = mat[r][col]
                mat[r] = [mat[r][c] - factor * mat[rank][c] for c in range(num_cols)]
        rank += 1
    return rank


def verify_fractional_clique_certificate(
    cert: dict,
    cached_universe: dict,
    check_expected_value: bool = True,
) -> dict:
    require(cert.get("schema") == "kalai_meagher_fractional_clique_primal_dual_v1", "Invalid omega_f schema tag")
    n, _chords, tris_sets, nbrs = verify_common_triangulation_table(cert, cached_universe)
    num_tris = len(tris_sets)
    degs = [len(nb) for nb in nbrs]
    deg_span = [min(degs), max(degs)]
    if check_expected_value and n in EXPECTED_DEGREE_SPAN:
        require(
            tuple(deg_span) == EXPECTED_DEGREE_SPAN[n],
            f"Expected G_{n} degree span {list(EXPECTED_DEGREE_SPAN[n])}, got {deg_span}",
        )
    omega_f = parse_reduced_fraction(cert["omega_f"])
    if check_expected_value and n in EXPECTED_OMEGA_F:
        require(omega_f == EXPECTED_OMEGA_F[n], f"Expected omega_f({n})={EXPECTED_OMEGA_F[n]}, got {omega_f}")
    cat_bound = Fraction(catalan_exact(n - 3), 1)
    require(cert["catalan_star_bound"] == catalan_exact(n - 3), "Catalan star bound mismatch")
    if n >= 5:
        require(omega_f > cat_bound, f"Expected omega_f > C_{{n-3}} for n={n}, got {omega_f} <= {cat_bound}")

    p_cert = cert["primal_certificate"]
    raw_x = p_cert["triangulation_weights"]
    require(len(raw_x) == num_tris, "Primal triangulation_weights length mismatch")
    x_vec = [parse_reduced_fraction(pair) for pair in raw_x]
    for u, xu in enumerate(x_vec):
        require(xu >= 0, f"Negative primal weight at u={u}: {xu}")

    for entry in cert["dihedral_perms"]:
        perm = entry["perm"]
        for u in range(num_tris):
            require(x_vec[perm[u]] == x_vec[u], f"Primal weight not D_n-invariant at u={u}")

    covered_orbs = set()
    for orb in p_cert["orbit_weights"]:
        ow = parse_reduced_fraction(orb["weight"])
        for u in orb["orbit_members"]:
            require(u not in covered_orbs, "Duplicate orbit member in primal certificate")
            covered_orbs.add(u)
            require(x_vec[u] == ow, "Orbit weight mismatch with triangulation_weights")
    require(covered_orbs == set(range(num_tris)), "Primal orbit_weights did not cover 0..M-1")

    primal_sum = sum(x_vec, Fraction(0, 1))
    require(primal_sum == omega_f, f"Primal sum {primal_sum} != omega_f {omega_f}")

    all_disjoint = enumerate_all_disjoint_sets_from_chord_sets(tris_sets)
    max_primal_disjoint_sum = Fraction(0, 1)
    active_disjoint: list[list[int]] = []
    for ind in all_disjoint:
        s_val = sum((x_vec[u] for u in ind), Fraction(0, 1))
        require(s_val <= Fraction(1, 1), f"Primal constraint violated on disjoint set {ind}: sum={s_val} > 1")
        if s_val > max_primal_disjoint_sum:
            max_primal_disjoint_sum = s_val
        if s_val == Fraction(1, 1):
            active_disjoint.append(list(ind))

    d_cert = cert["dual_certificate"]
    cover = d_cert["cover"]
    require(len(cover) == d_cert["support_size"] and len(cover) >= 1, "Dual support_size mismatch")

    dual_sum = Fraction(0, 1)
    vertex_cov = [Fraction(0, 1) for _ in range(num_tris)]
    seen_sets = set()
    cover_indices: list[list[int]] = []
    for idx_k, item in enumerate(cover):
        ind = item["triangulation_indices"]
        require(len(ind) == item["size"] and len(ind) >= 1, f"Dual set {idx_k} invalid size")
        require(len(set(ind)) == len(ind), f"Duplicate vertex in dual set {idx_k}")
        ind_key = tuple(sorted(ind))
        require(ind_key not in seen_sets, f"Duplicate support set in dual cover: {ind_key}")
        seen_sets.add(ind_key)
        for i_a, u in enumerate(ind):
            require(0 <= u < num_tris, f"Dual vertex {u} out of bounds")
            for v in ind[i_a + 1 :]:
                require(
                    tris_sets[u].isdisjoint(tris_sets[v]),
                    f"Dual set {idx_k} contains intersecting triangulations {u} and {v}",
                )
        yk = parse_reduced_fraction(item["weight"])
        require(yk > 0, f"Non-positive dual weight {yk} in dual cover")
        ind_primal_sum = sum((x_vec[u] for u in ind), Fraction(0, 1))
        require(
            ind_primal_sum == Fraction(1, 1),
            f"Dual set {idx_k} has primal sum {ind_primal_sum} != 1",
        )
        dual_sum += yk
        for u in ind:
            vertex_cov[u] += yk
        cover_indices.append(ind)

    lowest_cov = min(vertex_cov)
    for u, cv in enumerate(vertex_cov):
        require(cv >= Fraction(1, 1), f"Dual coverage failed at triangulation {u}: {cv} < 1")
    require(dual_sum == omega_f, f"Dual sum {dual_sum} != omega_f {omega_f}")
    require(primal_sum == dual_sum, "Primal-dual objective equality failed")

    # Verify algebraic irreducibility of the exported dual support over Q:
    # Since x_u > 0 for every triangulation u, complementary slackness forces A y = 1
    # for every dual cover y >= 0 on `cover` with total weight omega_f; full column
    # rank over Q implies y is the sole solution on `cover`, and y_k > 0 rules out
    # dropping any support element.
    require(all(xu > 0 for xu in x_vec), f"Expected positive primal weights on all M={num_tris} vertices")
    require(all(cv == Fraction(1, 1) for cv in vertex_cov), "Expected exact unit dual coverage under x > 0")
    col_rank = rational_column_rank(num_tris, cover_indices)
    require(
        col_rank == len(cover),
        f"Dual incidence matrix rank {col_rank} < support size {len(cover)}",
    )

    # At n = 4, 5, 6, verify algebraically over Q that `len(cover)` (1, 5, 6) is the
    # global smallest support cardinality among all dual covers attaining omega_f(G_n):
    # complementary slackness against x_u > 0 restricts any attaining dual support to
    # `active_disjoint` (sets with primal sum 1) and forces A_sub y = 1; any solution of
    # size <= s - 1 extends by zero-padding to an (s - 1)-subset covering all M vertices.
    smallest_dual_support_verified = False
    if n <= 6:
        if check_expected_value and n in EXPECTED_ACTIVE_DISJOINT_COUNT:
            require(
                len(active_disjoint) == EXPECTED_ACTIVE_DISJOINT_COUNT[n],
                f"Expected {EXPECTED_ACTIVE_DISJOINT_COUNT[n]} active disjoint sets at n={n}, got {len(active_disjoint)}",
            )
        require(len(active_disjoint) >= len(cover), f"Active disjoint count < dual cover size at n={n}")
        active_masks = [sum(1 << u for u in ind) for ind in active_disjoint]
        full_mask = (1 << num_tris) - 1
        ones_col = list(range(num_tris))
        for comb in itertools.combinations(range(len(active_disjoint)), len(cover) - 1):
            union_mask = 0
            for idx in comb:
                union_mask |= active_masks[idx]
            if union_mask == full_mask:
                sub_cols = [active_disjoint[idx] for idx in comb]
                rk_sub = rational_column_rank(num_tris, sub_cols)
                rk_aug = rational_column_rank(num_tris, sub_cols + [ones_col])
                require(
                    rk_sub < rk_aug,
                    f"Smaller dual support of size {len(cover) - 1} solves A y = 1 at n={n}",
                )
        smallest_dual_support_verified = True

    omega_str = (
        f"{omega_f.numerator}/{omega_f.denominator}"
        if omega_f.denominator != 1
        else str(omega_f.numerator)
    )
    return {
        "n": n,
        "M": num_tris,
        "degree_span": deg_span,
        "omega_f": omega_str,
        "disjoint_sets_checked": len(all_disjoint),
        "active_disjoint_sets": len(active_disjoint),
        "max_primal_disjoint_sum": str(max_primal_disjoint_sum),
        "dual_support_size": len(cover),
        "dual_column_rank": col_rank,
        "smallest_dual_support_verified": smallest_dual_support_verified,
        "lowest_dual_coverage": str(lowest_cov),
    }


# ============================================================================
# 6. Negative-Control Tamper Tests (9 Adversarial Checks)
# ============================================================================

def expect_rejection(control_name: str, fn) -> dict:
    try:
        fn()
    except CertificateVerificationError as exc:
        return {"control": control_name, "rejected": True, "reason": str(exc)}
    raise RuntimeError(f"Negative control {control_name} was not rejected")


def run_negative_controls(bundle: dict, cached_universe: dict) -> list[dict]:
    ekr8_raw = json.dumps(bundle["ekr_dn_static_n8.json"])
    ekr10_raw = json.dumps(bundle["ekr_dn_static_n10.json"])
    hm8_raw = json.dumps(bundle["hm_dn_static_n8.json"])
    om8_raw = json.dumps(bundle["omega_f_primal_dual_n8.json"])

    controls = []

    # Control 1: Lower EKR target to C_{n-3} - 1 = 41 at n = 8
    def ctrl_target_minus_one() -> None:
        bad = json.loads(ekr8_raw)
        bad["catalan_target"] = 41
        verify_ekr_certificate(bad, cached_universe, check_catalan_value=False)

    controls.append(expect_rejection("ekr_n8_target_C5_minus_1_eq_41", ctrl_target_minus_one))

    # Control 2: Assign identical color 0 to intersecting triangulations at n = 8
    def ctrl_corrupt_coloring_conflict() -> None:
        bad = json.loads(ekr8_raw)

        def mutate_node(nd: dict) -> bool:
            if nd.get("type") == "branch_prune":
                pc = nd.get("pruned_coloring", [])
                if any(c > 0 for _, c in pc):
                    for pair in pc:
                        pair[1] = 0
                    return True
                for br in nd.get("branches", []):
                    if mutate_node(br["child"]):
                        return True
            return False

        mutated = any(mutate_node(orb["root_tree"]) for orb in bad["orbits"])
        require(mutated, "Setup failed to locate multi-color node")
        verify_ekr_certificate(bad, cached_universe)

    controls.append(expect_rejection("ekr_n8_corrupt_same_color_intersecting_pair", ctrl_corrupt_coloring_conflict))

    # Control 3: Set a color index equal to color_bound B at n = 10
    def ctrl_corrupt_color_bound() -> None:
        bad = json.loads(ekr10_raw)
        for orb in bad["orbits"]:
            nd = orb["root_tree"]
            if nd.get("type") == "branch_prune" and nd.get("pruned_coloring"):
                nd["pruned_coloring"][0][1] = nd["color_bound"]
                break
        verify_ekr_certificate(bad, cached_universe)

    controls.append(expect_rejection("ekr_n10_color_equals_bound_B", ctrl_corrupt_color_bound))

    # Control 4: Point an ear-star leaf at n = 8 to a non-ear chord
    def ctrl_corrupt_non_ear_leaf() -> None:
        bad = json.loads(ekr8_raw)
        non_ear_idx = next(i for i in range(len(bad["chords"])) if i not in bad["ear_chord_indices"])

        def mutate_leaf(nd: dict) -> bool:
            if nd.get("type") == "leaf" and nd.get("hit"):
                nd["ear_chord_idx"] = non_ear_idx
                nd["ear_chord"] = bad["chords"][non_ear_idx]
                return True
            for br in nd.get("branches", []):
                if mutate_leaf(br["child"]):
                    return True
            return False

        any(mutate_leaf(orb["root_tree"]) for orb in bad["orbits"])
        verify_ekr_certificate(bad, cached_universe)

    controls.append(expect_rejection("ekr_n8_non_ear_chord_at_hit_leaf", ctrl_corrupt_non_ear_leaf))

    # Control 5: Replace HM(8) non-star witness with an ear-star subset
    def ctrl_hm_star_witness() -> None:
        bad = json.loads(hm8_raw)
        hm_k = bad["hm_max"]
        ch0 = tuple(bad["chords"][0])
        star_members = [i for i, tc in enumerate(bad["tri_chords"]) if list(ch0) in tc][:hm_k]
        bad["witness"]["triangulation_indices"] = star_members
        bad["witness"]["triangulations"] = [bad["tri_chords"][i] for i in star_members]
        verify_hm_certificate(bad, cached_universe)

    controls.append(expect_rejection("hm_n8_star_subset_witness_rejected", ctrl_hm_star_witness))

    # Control 6: Corrupt a common_chord prune witness in HM(8)
    def ctrl_hm_corrupt_chord_prune() -> None:
        bad = json.loads(hm8_raw)

        def mutate_hm(nd: dict) -> bool:
            if nd.get("type") == "branch_prune" and nd.get("prune_type") == "common_chord":
                wrong_idx = (nd["common_chord_idx"] + 1) % len(bad["chords"])
                nd["common_chord_idx"] = wrong_idx
                nd["common_chord"] = bad["chords"][wrong_idx]
                return True
            for br in nd.get("branches", []):
                if mutate_hm(br["child"]):
                    return True
            return False

        mutated = any(mutate_hm(orb["root_tree"]) for orb in bad["orbits"])
        require(mutated, "Setup failed to locate common_chord prune node")
        verify_hm_certificate(bad, cached_universe)

    controls.append(expect_rejection("hm_n8_corrupt_common_chord_prune", ctrl_hm_corrupt_chord_prune))

    # Control 7: Scale omega_f(G_8) down from 133/3 to 42 = C_5
    def ctrl_omega_f_133_3_vs_42() -> None:
        bad = json.loads(om8_raw)
        scale = Fraction(42, 1) / Fraction(133, 3)
        bad["omega_f"] = [42, 1]
        for item in bad["dual_certificate"]["cover"]:
            w = Fraction(item["weight"][0], item["weight"][1]) * scale
            item["weight"] = [w.numerator, w.denominator]
        for i, pair in enumerate(bad["primal_certificate"]["triangulation_weights"]):
            w = Fraction(pair[0], pair[1]) * scale
            bad["primal_certificate"]["triangulation_weights"][i] = [w.numerator, w.denominator]
        for orb in bad["primal_certificate"]["orbit_weights"]:
            w = Fraction(orb["weight"][0], orb["weight"][1]) * scale
            orb["weight"] = [w.numerator, w.denominator]
        verify_fractional_clique_certificate(bad, cached_universe, check_expected_value=False)

    controls.append(expect_rejection("omega_f_n8_test_42_against_133_over_3", ctrl_omega_f_133_3_vs_42))

    # Control 8: Perturb one primal orbit weight upward so a disjoint set exceeds 1
    def ctrl_omega_f_primal_violation() -> None:
        bad = json.loads(om8_raw)
        orb0 = bad["primal_certificate"]["orbit_weights"][0]
        old_w = Fraction(orb0["weight"][0], orb0["weight"][1])
        new_w = old_w + Fraction(1, 100)
        orb0["weight"] = [new_w.numerator, new_w.denominator]
        for u in orb0["orbit_members"]:
            bad["primal_certificate"]["triangulation_weights"][u] = [new_w.numerator, new_w.denominator]
        new_total = Fraction(133, 3) + Fraction(len(orb0["orbit_members"]), 100)
        bad["omega_f"] = [new_total.numerator, new_total.denominator]
        verify_fractional_clique_certificate(bad, cached_universe, check_expected_value=False)

    controls.append(expect_rejection("omega_f_n8_primal_disjoint_set_exceeds_1", ctrl_omega_f_primal_violation))

    # Control 9: Drop one element from the irreducible dual support at n = 8
    def ctrl_omega_f_drop_dual_element() -> None:
        bad = json.loads(om8_raw)
        bad["dual_certificate"]["cover"].pop()
        bad["dual_certificate"]["support_size"] -= 1
        verify_fractional_clique_certificate(bad, cached_universe)

    controls.append(expect_rejection("omega_f_n8_drop_dual_support_element", ctrl_omega_f_drop_dual_element))

    return controls


def main() -> None:
    with gzip.open(CERT_BUNDLE, "rt", encoding="utf-8") as gz_in:
        bundle = json.load(gz_in)
    require(
        isinstance(bundle, dict) and len(bundle) == 15,
        f"Expected 15 certificates in bundle, got {len(bundle) if isinstance(bundle, dict) else type(bundle).__name__}",
    )

    cached_universe: dict[int, tuple[list[tuple[int, int]], set[frozenset[tuple[int, int]]]]] = {}

    for n in range(4, 11):
        spec_res = verify_catalan_and_ear_stars(n, cached_universe)
        print("VERIFIED_SPEC_CATALAN:", json.dumps(spec_res, sort_keys=False))

    for n in range(4, 11):
        ekr_res = verify_ekr_certificate(bundle[f"ekr_dn_static_n{n}.json"], cached_universe)
        print("VERIFIED_EKR:", json.dumps(ekr_res, sort_keys=False))

    for n in (6, 7, 8):
        hm_res = verify_hm_certificate(bundle[f"hm_dn_static_n{n}.json"], cached_universe)
        print("VERIFIED_HM:", json.dumps(hm_res, sort_keys=False))

    hm9_res = verify_hm9_lower_bound_witness(cached_universe)
    print("VERIFIED_HM_WITNESS:", json.dumps(hm9_res, sort_keys=False))

    for n in range(4, 9):
        om_res = verify_fractional_clique_certificate(bundle[f"omega_f_primal_dual_n{n}.json"], cached_universe)
        print("VERIFIED_OMEGA_F:", json.dumps(om_res, sort_keys=False))

    neg_controls = run_negative_controls(bundle, cached_universe)
    for ctrl in neg_controls:
        print("VERIFIED_NEGATIVE_CONTROL:", json.dumps(ctrl, sort_keys=False))

    print(
        "SUMMARY: ALL 7 CATALAN/EAR-STAR CHECKS, 15 CERTIFICATES, "
        "HM(9)>=107 WITNESS, "
        f"AND {len(neg_controls)} NEGATIVE CONTROLS PASSED"
    )


if __name__ == "__main__":
    main()
