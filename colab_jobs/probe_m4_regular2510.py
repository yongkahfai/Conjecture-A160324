"""Phase 7c Read-Only Probe: m = 4 Regular Ellipsoid 2X^2 + 5Y^2 + 10Z^2 = 120(p5+p6+p7) + 47.

Tests primitive Clifford/Cayley automorphs (with all 8 row sign-flips) for Delta <= 1500
coprime to 120 over the positive octant subdivisions (0split, 4tri, 8tri), checking
exact 384-class CRT coverage (16 x 12 x 2) and empirical verification over k in [0, 10_000].
"""

from __future__ import annotations

import collections
import hashlib
import itertools
import json
import math
import sys
import time
from typing import Any, Dict, List, Set, Tuple

Vec3 = Tuple[int, int, int]
Mat3 = Tuple[Vec3, Vec3, Vec3]


def gcd3(v: Vec3) -> int:
    return math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))


def reduce_ray(v: Vec3) -> Vec3:
    g = gcd3(v)
    return (v[0] // g, v[1] // g, v[2] // g)


def add3(a: Vec3, b: Vec3) -> Vec3:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def cross3(a: Vec3, b: Vec3) -> Vec3:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def dot3(a: Vec3, b: Vec3) -> int:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def orient_ccw(tri_rays: List[Vec3]) -> List[Vec3]:
    v0, v1, v2 = tri_rays
    det = dot3(v0, cross3(v1, v2))
    assert det != 0
    return [v0, v1, v2] if det > 0 else [v0, v2, v1]


def cone_normals(tri_rays: List[Vec3]) -> List[Vec3]:
    v0, v1, v2 = orient_ccw(tri_rays)
    return [
        reduce_ray(cross3(v1, v2)),
        reduce_ray(cross3(v2, v0)),
        reduce_ray(cross3(v0, v1)),
    ]


def subdivide_4tri(tri_rays: List[Vec3]) -> List[List[Vec3]]:
    v0, v1, v2 = orient_ccw(tri_rays)
    m01 = reduce_ray(add3(v0, v1))
    m12 = reduce_ray(add3(v1, v2))
    m20 = reduce_ray(add3(v2, v0))
    return [
        orient_ccw([v0, m01, m20]),
        orient_ccw([m01, v1, m12]),
        orient_ccw([m20, m12, v2]),
        orient_ccw([m01, m12, m20]),
    ]


def unit_dist_sq(a: Vec3, b: Vec3) -> float:
    na = math.sqrt(dot3(a, a))
    nb = math.sqrt(dot3(b, b))
    return sum((a[i] / na - b[i] / nb) ** 2 for i in range(3))


def bisect_longest_edge(tri_rays: List[Vec3]) -> List[List[Vec3]]:
    v0, v1, v2 = orient_ccw(tri_rays)
    d01 = unit_dist_sq(v0, v1)
    d12 = unit_dist_sq(v1, v2)
    d20 = unit_dist_sq(v2, v0)
    if d01 >= d12 and d01 >= d20:
        m = reduce_ray(add3(v0, v1))
        return [orient_ccw([v0, m, v2]), orient_ccw([m, v1, v2])]
    if d12 >= d01 and d12 >= d20:
        m = reduce_ray(add3(v1, v2))
        return [orient_ccw([v0, v1, m]), orient_ccw([v0, m, v2])]
    m = reduce_ray(add3(v2, v0))
    return [orient_ccw([v0, v1, m]), orient_ccw([m, v1, v2])]


BASE_OCTANT = orient_ccw([(1, 0, 0), (0, 1, 0), (0, 0, 1)])
OCT_4TRI = subdivide_4tri(BASE_OCTANT)
OCT_8TRI = [sub for t in OCT_4TRI for sub in bisect_longest_edge(t)]

SPLIT_SPECS: Dict[str, List[List[Vec3]]] = {
    "0split": [BASE_OCTANT],
    "4tri": OCT_4TRI,
    "8tri": OCT_8TRI,
}


def mat_mul_vec(R: Mat3, v: Vec3) -> Vec3:
    return (
        R[0][0] * v[0] + R[0][1] * v[1] + R[0][2] * v[2],
        R[1][0] * v[0] + R[1][1] * v[1] + R[1][2] * v[2],
        R[2][0] * v[0] + R[2][1] * v[1] + R[2][2] * v[2],
    )


def cayley_mat_2510(w: int, p: int, q: int, s: int) -> Tuple[int, Mat3]:
    """Exact Clifford/Cayley automorph for diag(2, 5, 10) matching OeisA160324.cayleyEllipsoidMat."""
    delta = w * w + 50 * p * p + 20 * q * q + 10 * s * s
    R: Mat3 = (
        (
            w * w + 50 * p * p - 20 * q * q - 10 * s * s,
            10 * (-w * s + 10 * p * q),
            20 * (w * q + 5 * p * s),
        ),
        (
            4 * (w * s + 10 * p * q),
            w * w - 50 * p * p + 20 * q * q - 10 * s * s,
            20 * (-w * p + 2 * q * s),
        ),
        (
            4 * (-w * q + 5 * p * s),
            10 * (w * p + 2 * q * s),
            w * w - 50 * p * p - 20 * q * q + 10 * s * s,
        ),
    )
    return delta, R


def verify_bijection_and_partitions() -> None:
    for x1 in range(9):
        p5 = (3 * x1 * x1 - x1) // 2
        for x2 in range(9):
            p6 = 2 * x2 * x2 - x2
            for x3 in range(9):
                p7 = (5 * x3 * x3 - 3 * x3) // 2
                X = 10 * x2 + 5 * x3 - 4
                Y = 6 * x1 - 1
                Z = 2 * x2 - 5 * x3 + 1
                assert 2 * X * X + 5 * Y * Y + 10 * Z * Z == 120 * (p5 + p6 + p7) + 47
                assert Y + 1 == 6 * x1 and X + Z + 3 == 12 * x2 and X - 5 * Z + 9 == 30 * x3

    # Verify Cayley identity on sample tuple
    delta, R = cayley_mat_2510(3, 1, -1, 1)
    wt = (2, 5, 10)
    for i in range(3):
        for j in range(3):
            lhs = sum(wt[k] * R[k][i] * R[k][j] for k in range(3))
            rhs = (delta * delta * wt[i]) if i == j else 0
            assert lhs == rhs, (i, j, lhs, rhs)

    # Verify octant partitions
    for name, ray_lists in SPLIT_SPECS.items():
        nlists = [cone_normals(rl) for rl in ray_lists]
        for X in range(12):
            for Y in range(12):
                for Z in range(12):
                    if X == Y == Z == 0:
                        continue
                    v = (X, Y, Z)
                    assert any(all(dot3(n, v) >= 0 for n in ns) for ns in nlists), (name, v)


def m4_maps_rays_to_cone(R: Mat3, rays: List[Vec3]) -> bool:
    for r in rays:
        X, Y, Z = mat_mul_vec(R, r)
        if not (Y >= 0 and X + Z >= 0 and X - 5 * Z >= 0):
            return False
    return True


def build_crt_tables() -> Dict[int, Dict[str, Any]]:
    r4 = [
        (a, b, c)
        for a in range(4)
        for b in range(4)
        for c in range(4)
        if (2 * a * a + 5 * b * b + 10 * c * c) % 4 == 3
    ]
    r3 = [
        (a, b, c)
        for a in range(3)
        for b in range(3)
        for c in range(3)
        if (2 * a * a + 5 * b * b + 10 * c * c) % 3 == 2
    ]
    assert len(r4) == 16, len(r4)
    assert len(r3) == 12, len(r3)
    return {
        47: {"r4": r4, "r3": r3, "r5": [1, 4], "n4": 16, "n3": 12, "n5": 2, "n35": 24, "n": 384},
        23: {"r4": r4, "r3": r3, "r5": [2, 3], "n4": 16, "n3": 12, "n5": 2, "n35": 24, "n": 384},
    }


def m4_crt_masks(R: Mat3, tbl: Dict[str, Any]) -> Tuple[int, int, int, int]:
    assert R[0][1] % 5 == 0 and R[0][2] % 5 == 0
    m4 = 0
    for i, v in enumerate(tbl["r4"]):
        Xp, Yp, Zp = mat_mul_vec(R, v)
        if Yp % 2 == 1 and (Xp + Zp + 3) % 4 == 0:
            m4 |= 1 << i
    m3 = 0
    for i, v in enumerate(tbl["r3"]):
        Xp, Yp, Zp = mat_mul_vec(R, v)
        if (Yp + 1) % 3 == 0 and (Xp + Zp) % 3 == 0:
            m3 |= 1 << i
    m5 = 0
    for i, x0 in enumerate(tbl["r5"]):
        if (R[0][0] * x0) % 5 == 1:
            m5 |= 1 << i
    if m4 == 0 or m3 == 0 or m5 == 0:
        return (m4, m3, m5, 0)
    m35 = 0
    t = m3
    while t:
        lsb = t & -t
        m35 |= m5 << (2 * (lsb.bit_length() - 1))
        t ^= lsb
    full = 0
    t = m4
    while t:
        lsb = t & -t
        full |= m35 << (24 * (lsb.bit_length() - 1))
        t ^= lsb
    return (m4, m3, m5, full)


def greedy_cover(masks_and_mats: List[Tuple[int, Mat3]], total_bits: int, cap: int = 250) -> Tuple[bool, List[Mat3], int]:
    full_mask = (1 << total_bits) - 1
    by_mask: Dict[int, Mat3] = {}
    for mask, R in masks_and_mats:
        if mask and mask not in by_mask:
            by_mask[mask] = R
    items = list(by_mask.items())
    uncov = full_mask
    chosen: List[Mat3] = []
    while uncov and len(chosen) < cap:
        best_mask = 0
        best_R = None
        best_gain = 0
        for mask, R in items:
            gain = (mask & uncov).bit_count()
            if gain > best_gain:
                best_gain = gain
                best_mask = mask
                best_R = R
        if best_gain == 0 or best_R is None:
            break
        chosen.append(best_R)
        uncov &= ~best_mask
    return (uncov == 0, chosen, total_bits - uncov.bit_count())


def find_seed_2510(target: int) -> Vec3:
    zmax = math.isqrt(target // 10)
    for Z in range(zmax + 1):
        rem1 = target - 10 * Z * Z
        ymax = math.isqrt(rem1 // 5)
        for Y in range(ymax + 1):
            rem2 = rem1 - 5 * Y * Y
            if rem2 % 2 != 0:
                continue
            x2 = rem2 // 2
            X = math.isqrt(x2)
            if X * X == x2:
                return (X, Y, Z)
    raise AssertionError(f"No 2X^2+5Y^2+10Z^2 rep for {target}")


def verify_empirical(delta: int, M0: int, c: int, ray_lists: List[List[Vec3]], covers: List[List[Mat3]], k_max: int = 10000) -> int:
    normals_list = [cone_normals(rl) for rl in ray_lists]
    d2 = delta * delta
    failures = 0
    for k in range(k_max + 1):
        v0 = find_seed_2510(120 * k + M0)
        hit = -1
        for i, ns in enumerate(normals_list):
            if all(dot3(n, v0) >= 0 for n in ns):
                hit = i
                break
        assert hit >= 0
        ok = False
        for R in covers[hit]:
            Xp, Yp, Zp = mat_mul_vec(R, v0)
            n1 = Yp + 1
            n2 = Xp + Zp + 3
            n3 = Xp - 5 * Zp + 9
            if n1 >= 0 and n2 >= 0 and n3 >= 0 and n1 % 6 == 0 and n2 % 12 == 0 and n3 % 30 == 0:
                x1, x2, x3 = n1 // 6, n2 // 12, n3 // 30
                p5 = (3 * x1 * x1 - x1) // 2
                p6 = 2 * x2 * x2 - x2
                p7 = (5 * x3 * x3 - 3 * x3) // 2
                assert p5 + p6 + p7 == d2 * k + c
                ok = True
                break
        if not ok:
            failures += 1
    return failures


def enumerate_automorphs(delta_max: int = 1500) -> Dict[int, Set[Mat3]]:
    by_delta: Dict[int, Set[Mat3]] = collections.defaultdict(set)
    signs = list(itertools.product((-1, 1), repeat=3))
    w_max = math.isqrt(delta_max)
    for w in range(1, w_max + 1, 2):  # odd w only since gcd(Delta, 120) = 1
        w2 = w * w
        p_max = math.isqrt((delta_max - w2) // 50)
        for p in range(-p_max, p_max + 1):
            wp = w2 + 50 * p * p
            q_max = math.isqrt((delta_max - wp) // 20)
            for q in range(-q_max, q_max + 1):
                wpq = wp + 20 * q * q
                s_max = math.isqrt((delta_max - wpq) // 10)
                for s in range(-s_max, s_max + 1):
                    delta = wpq + 10 * s * s
                    if delta > delta_max or math.gcd(delta, 120) != 1:
                        continue
                    if math.gcd(math.gcd(w, abs(p)), math.gcd(abs(q), abs(s))) != 1:
                        continue
                    d_check, R0 = cayley_mat_2510(w, p, q, s)
                    assert d_check == delta
                    for s0, s1, s2 in signs:
                        by_delta[delta].add((
                            (s0 * R0[0][0], s0 * R0[0][1], s0 * R0[0][2]),
                            (s1 * R0[1][0], s1 * R0[1][1], s1 * R0[1][2]),
                            (s2 * R0[2][0], s2 * R0[2][1], s2 * R0[2][2]),
                        ))
    return by_delta


def mat_mul(A: Mat3, B: Mat3) -> Mat3:
    return (
        (
            A[0][0] * B[0][0] + A[0][1] * B[1][0] + A[0][2] * B[2][0],
            A[0][0] * B[0][1] + A[0][1] * B[1][1] + A[0][2] * B[2][1],
            A[0][0] * B[0][2] + A[0][1] * B[1][2] + A[0][2] * B[2][2],
        ),
        (
            A[1][0] * B[0][0] + A[1][1] * B[1][0] + A[1][2] * B[2][0],
            A[1][0] * B[0][1] + A[1][1] * B[1][1] + A[1][2] * B[2][1],
            A[1][0] * B[0][2] + A[1][1] * B[1][2] + A[1][2] * B[2][2],
        ),
        (
            A[2][0] * B[0][0] + A[2][1] * B[1][0] + A[2][2] * B[2][0],
            A[2][0] * B[0][1] + A[2][1] * B[1][1] + A[2][2] * B[2][1],
            A[2][0] * B[0][2] + A[2][1] * B[1][2] + A[2][2] * B[2][2],
        ),
    )


def verify_ellipsoid_mat(R: Mat3, delta: int) -> bool:
    wt = (2, 5, 10)
    d2 = delta * delta
    for i in range(3):
        for j in range(3):
            lhs = sum(wt[k] * R[k][i] * R[k][j] for k in range(3))
            rhs = d2 * wt[i] if i == j else 0
            if lhs != rhs:
                return False
    return True


def canonical_no_row_signs(R: Mat3) -> Mat3:
    rows = []
    for row in R:
        flip = 1
        for x in row:
            if x != 0:
                flip = -1 if x < 0 else 1
                break
        rows.append((flip * row[0], flip * row[1], flip * row[2]))
    return (rows[0], rows[1], rows[2])


def expand_row_signs(R: Mat3) -> List[Mat3]:
    return [
        (
            (s0 * R[0][0], s0 * R[0][1], s0 * R[0][2]),
            (s1 * R[1][0], s1 * R[1][1], s1 * R[1][2]),
            (s2 * R[2][0], s2 * R[2][1], s2 * R[2][2]),
        )
        for s0 in (-1, 1)
        for s1 in (-1, 1)
        for s2 in (-1, 1)
    ]


def eval_mat_set_on_splits(
    delta: int,
    mats: List[Mat3],
    tbl: Dict[str, Any],
    cap: int,
    split_names: Tuple[str, ...] = ("8tri", "4tri"),
) -> Tuple[Dict[str, Any], Dict[str, List[List[Mat3]]]]:
    mask_cache = {R: m4_crt_masks(R, tbl) for R in mats}
    split_stats: Dict[str, Any] = {}
    split_covers: Dict[str, List[List[Mat3]]] = {}
    for sname in split_names:
        ray_lists = SPLIT_SPECS[sname]
        sub_pcts, sub_counts, sub_covers = [], [], []
        sub_m4, sub_m3, sub_m5 = [], [], []
        all_full = True
        for rays in ray_lists:
            good = [R for R in mats if m4_maps_rays_to_cone(R, rays)]
            u4 = u3 = u5 = 0
            mm = []
            for R in good:
                m4, m3, m5, mf = mask_cache[R]
                u4 |= m4
                u3 |= m3
                u5 |= m5
                if mf:
                    mm.append((mf, R))
            sub_m4.append(u4.bit_count())
            sub_m3.append(u3.bit_count())
            sub_m5.append(u5.bit_count())
            is_full, chosen, cov = greedy_cover(mm, 384, cap=cap)
            sub_pcts.append(round(100.0 * cov / 384, 3))
            sub_counts.append(len(chosen))
            sub_covers.append(chosen)
            if not is_full:
                all_full = False
        split_stats[sname] = {
            "full_cover": all_full,
            "min_subcone_pct": min(sub_pcts),
            "min_crt4": f"{min(sub_m4)}/16",
            "min_crt3": f"{min(sub_m3)}/12",
            "min_crt5": f"{min(sub_m5)}/2",
            "counts": sub_counts,
            "total_mats": sum(sub_counts),
        }
        split_covers[sname] = sub_covers
    return split_stats, split_covers


def compose_base_sets(base_a: Set[Mat3], base_b: Set[Mat3], max_canon: int = 1200) -> Set[Mat3]:
    """Unique canonical matrices from R1 * diag(+-1,+-1,+-1) * R2."""
    out: Set[Mat3] = set()
    signed_b = [S for B in base_b for S in expand_row_signs(B)]
    for A in base_a:
        for SB in signed_b:
            out.add(canonical_no_row_signs(mat_mul(A, SB)))
            if len(out) >= max_canon:
                return out
    return out


def run_composition_probe(by_delta: Dict[int, Set[Mat3]], tables: Dict[int, Dict[str, Any]], cap: int = 30) -> Dict[str, Any]:
    tc0 = time.perf_counter()
    base_deltas = [11, 19, 29, 31, 41, 49, 59, 61, 71, 79, 89]
    base_canon: Dict[int, Set[Mat3]] = {}
    for d in base_deltas:
        assert d in by_delta, f"Missing base Delta={d}"
        base_canon[d] = {canonical_no_row_signs(R) for R in by_delta[d]}
    # Quick identity sanity check on sample product
    sample_a = next(iter(base_canon[11]))
    sample_b = next(iter(base_canon[19]))
    assert verify_ellipsoid_mat(mat_mul(sample_a, sample_b), 11 * 19)

    tbl47 = tables[47]
    print("\n[COMP] Base canonical matrix counts (without 8x outer row flips):")
    print(" ", {d: len(base_canon[d]) for d in base_deltas})

    # Group unordered pairs by product Delta
    pairs_by_delta: Dict[int, List[Tuple[int, int]]] = collections.defaultdict(list)
    for i, d1 in enumerate(base_deltas):
        for d2 in base_deltas[i:]:
            pairs_by_delta[d1 * d2].append((d1, d2))

    smallest_full_2way = None
    best_compact_2way = None
    candidates_2way: List[Dict[str, Any]] = []

    for delta in sorted(pairs_by_delta.keys()):
        if time.perf_counter() - tc0 > 20.0 and smallest_full_2way is not None:
            break
        canon_set: Set[Mat3] = set()
        if delta in by_delta:
            canon_set.update(canonical_no_row_signs(R) for R in by_delta[delta])
        for d1, d2 in pairs_by_delta[delta]:
            canon_set.update(compose_base_sets(base_canon[d1], base_canon[d2], max_canon=800))
            if d1 != d2:
                canon_set.update(compose_base_sets(base_canon[d2], base_canon[d1], max_canon=800))
        mats = [S for C in canon_set for S in expand_row_signs(C)]
        d2_val = delta * delta
        assert (47 * d2_val - 47) % 120 == 0
        c = (47 * d2_val - 47) // 120
        split_stats, split_covers = eval_mat_set_on_splits(delta, mats, tbl47, cap=cap, split_names=("8tri", "4tri"))
        rec = {
            "delta": delta,
            "factors": [list(p) for p in pairs_by_delta[delta]],
            "delta_sq": d2_val,
            "M0": 47,
            "c": c,
            "single_density_pct": round(100.0 / d2_val, 8),
            "canon_mats": len(canon_set),
            "total_signed_mats": len(mats),
            "splits": split_stats,
        }
        candidates_2way.append(rec)
        for sname in ("8tri", "4tri"):
            st = split_stats[sname]
            if st["full_cover"]:
                entry = {
                    "way": 2,
                    "delta": delta,
                    "factors": rec["factors"],
                    "M0": 47,
                    "c": c,
                    "split": sname,
                    "counts": st["counts"],
                    "total_mats": st["total_mats"],
                    "single_density_pct": rec["single_density_pct"],
                    "rays": [[list(r) for r in rl] for rl in SPLIT_SPECS[sname]],
                    "covers": [[[list(row) for row in R] for R in cv] for cv in split_covers[sname]],
                }
                if sname == "8tri" and smallest_full_2way is None:
                    for cv in split_covers[sname]:
                        for R in cv:
                            assert verify_ellipsoid_mat(R, delta)
                    fails = verify_empirical(delta, 47, c, SPLIT_SPECS[sname], split_covers[sname], k_max=10000)
                    entry["empirical_failures_10k"] = fails
                    smallest_full_2way = entry
                    print(f"  [2-WAY FIRST FULL] Delta={delta} factors={rec['factors']} ({sname}) c={c} "
                          f"counts={st['counts']} total={st['total_mats']} fails_10k={fails}")
                if best_compact_2way is None or st["total_mats"] < best_compact_2way["total_mats"]:
                    if "empirical_failures_10k" not in entry:
                        for cv in split_covers[sname]:
                            for R in cv:
                                assert verify_ellipsoid_mat(R, delta)
                        entry["empirical_failures_10k"] = verify_empirical(
                            delta, 47, c, SPLIT_SPECS[sname], split_covers[sname], k_max=10000
                        )
                    best_compact_2way = entry
                    print(f"  [2-WAY COMPACT]    Delta={delta} factors={rec['factors']} ({sname}) c={c} "
                          f"counts={st['counts']} total={st['total_mats']} fails_10k={entry['empirical_failures_10k']}")

    top_2way = sorted(
        candidates_2way,
        key=lambda r: (r["splits"]["8tri"]["full_cover"], r["splits"]["8tri"]["min_subcone_pct"], -r["delta"]),
        reverse=True,
    )[:10]

    # 3-way fallback ONLY if 2-way found no full 8tri cover within cap
    smallest_full_3way = None
    top_3way: List[Dict[str, Any]] = []
    if smallest_full_2way is None:
        print("[COMP] No 2-way full 8tri cover; running 3-way search across full base pool (cap=30, <= 20s)...")
        # Focus on high-yield base scales sorted by canonical count descending, then ascending Delta
        pool3 = [31, 59, 61, 71, 79, 89]
        triples_by_delta: Dict[int, List[Tuple[int, int, int]]] = collections.defaultdict(list)
        for i, d1 in enumerate(pool3):
            for j, d2 in enumerate(pool3[i:], i):
                for d3 in pool3[j:]:
                    triples_by_delta[d1 * d2 * d3].append((d1, d2, d3))
        for delta in sorted(triples_by_delta.keys()):
            if time.perf_counter() - tc0 > 24.0:
                break
            d1, d2, d3 = triples_by_delta[delta][0]
            # Try ALL unique orderings of (d1, d2, d3) so we get maximum distinct non-commuting products!
            perms = sorted(set(itertools.permutations((d1, d2, d3))))
            canon_set: Set[Mat3] = set()
            for a, b, cc in perms:
                if len(canon_set) >= 3500:
                    break
                c_ab = compose_base_sets(base_canon[a], base_canon[b], max_canon=400)
                canon_set.update(compose_base_sets(c_ab, base_canon[cc], max_canon=3500 - len(canon_set)))
            mats = [S for C in canon_set for S in expand_row_signs(C)]
            d2_val = delta * delta
            c = (47 * d2_val - 47) // 120
            split_stats, split_covers = eval_mat_set_on_splits(delta, mats, tbl47, cap=cap, split_names=("8tri",))
            st = split_stats["8tri"]
            rec3 = {
                "delta": delta,
                "factors": [[d1, d2, d3]],
                "M0": 47,
                "c": c,
                "single_density_pct": round(100.0 / d2_val, 10),
                "canon_mats": len(canon_set),
                "splits": split_stats,
            }
            top_3way.append(rec3)
            print(f"  [3-WAY] Delta={delta} ({d1}*{d2}*{d3}) canon={len(canon_set)} "
                  f"8tri={st['min_subcone_pct']}% crt=({st['min_crt4']},{st['min_crt3']},{st['min_crt5']}) counts={st['counts']} tot={st['total_mats']}")
            if st["full_cover"]:
                for cv in split_covers["8tri"]:
                    for R in cv:
                        assert verify_ellipsoid_mat(R, delta)
                fails = verify_empirical(delta, 47, c, SPLIT_SPECS["8tri"], split_covers["8tri"], k_max=10000)
                smallest_full_3way = {
                    "way": 3,
                    "delta": delta,
                    "factors": [[d1, d2, d3]],
                    "M0": 47,
                    "c": c,
                    "split": "8tri",
                    "counts": st["counts"],
                    "total_mats": st["total_mats"],
                    "single_density_pct": rec3["single_density_pct"],
                    "empirical_failures_10k": fails,
                    "rays": [[list(r) for r in rl] for rl in SPLIT_SPECS["8tri"]],
                    "covers": [[[list(row) for row in R] for R in cv] for cv in split_covers["8tri"]],
                }
                print(f"  [3-WAY FIRST FULL] Delta={delta} counts={st['counts']} total={st['total_mats']} fails_10k={fails}")
                break
        top_3way.sort(key=lambda r: (r["splits"]["8tri"]["full_cover"], r["splits"]["8tri"]["min_subcone_pct"], -r["delta"]), reverse=True)
        top_3way = top_3way[:10]

    return {
        "base_deltas": base_deltas,
        "cap_per_subcone": cap,
        "pairs_evaluated": len(candidates_2way),
        "elapsed_sec": round(time.perf_counter() - tc0, 2),
        "smallest_full_2way": smallest_full_2way,
        "best_compact_2way": best_compact_2way,
        "top_10_2way": top_2way,
        "smallest_full_3way": smallest_full_3way,
        "top_10_3way": top_3way,
    }


def main() -> None:
    t0 = time.perf_counter()
    verify_bijection_and_partitions()
    tables = build_crt_tables()
    by_delta = enumerate_automorphs(1500)
    deltas = sorted(by_delta.keys())
    print(f"[ENUM] Found {len(deltas)} distinct Delta <= 1500 coprime to 120; "
          f"total mats={sum(len(v) for v in by_delta.values())} ({time.perf_counter()-t0:.2f}s)")
    d_mod5 = collections.Counter(d % 5 for d in deltas)
    print(f"[ENUM] Delta mod 5 distribution: {dict(sorted(d_mod5.items()))}")

    # Quick marginal CRT diagnostics across ALL Deltas combined (per split) and per individual Delta
    max_marg = {s: {"CRT4": 0, "CRT3": 0, "CRT5": 0, "full": 0} for s in SPLIT_SPECS}
    smallest_full = None
    best_compact = None
    top_results: List[Dict[str, Any]] = []

    # Evaluate every Delta with at least 16 matrices (sorted by Delta ascending)
    cand_deltas = [d for d in deltas if len(by_delta[d]) >= 16]
    # Also prioritize high-count Deltas while always checking smallest Deltas first
    for delta in cand_deltas:
        mats = sorted(by_delta[delta])
        d2 = delta * delta
        M0 = 47 if d2 % 120 == 1 else 23
        assert (M0 * d2 - 47) % 120 == 0, (delta, d2 % 120, M0)
        c = (M0 * d2 - 47) // 120
        tbl = tables[M0]
        mask_cache = {R: m4_crt_masks(R, tbl) for R in mats}

        rec: Dict[str, Any] = {
            "delta": delta,
            "delta_mod5": delta % 5,
            "delta_sq": d2,
            "M0": M0,
            "c": c,
            "single_density_pct": round(100.0 / d2, 6),
            "num_mats": len(mats),
            "splits": {},
        }
        any_interesting = False
        for sname, ray_lists in SPLIT_SPECS.items():
            sub_pcts, sub_counts, sub_covers = [], [], []
            sub_m4, sub_m3, sub_m5 = [], [], []
            all_full = True
            for rays in ray_lists:
                good = [R for R in mats if m4_maps_rays_to_cone(R, rays)]
                u4 = u3 = u5 = 0
                mm = []
                for R in good:
                    m4, m3, m5, mf = mask_cache[R]
                    u4 |= m4
                    u3 |= m3
                    u5 |= m5
                    if mf:
                        mm.append((mf, R))
                sub_m4.append(u4.bit_count())
                sub_m3.append(u3.bit_count())
                sub_m5.append(u5.bit_count())
                is_full, chosen, cov = greedy_cover(mm, 384, cap=250)
                sub_pcts.append(round(100.0 * cov / 384, 3))
                sub_counts.append(len(chosen))
                sub_covers.append(chosen)
                if not is_full:
                    all_full = False
            min_m4 = min(sub_m4)
            min_m3 = min(sub_m3)
            min_m5 = min(sub_m5)
            min_cov = min(sub_pcts)
            max_marg[sname]["CRT4"] = max(max_marg[sname]["CRT4"], min_m4)
            max_marg[sname]["CRT3"] = max(max_marg[sname]["CRT3"], min_m3)
            max_marg[sname]["CRT5"] = max(max_marg[sname]["CRT5"], min_m5)
            max_marg[sname]["full"] = max(max_marg[sname]["full"], min_cov)
            rec["splits"][sname] = {
                "full_cover": all_full,
                "min_subcone_pct": min_cov,
                "min_crt4": f"{min_m4}/16",
                "min_crt3": f"{min_m3}/12",
                "min_crt5": f"{min_m5}/2",
                "counts": sub_counts,
                "total_mats": sum(sub_counts),
            }
            if all_full:
                any_interesting = True
                entry = {
                    "delta": delta,
                    "M0": M0,
                    "c": c,
                    "split": sname,
                    "counts": sub_counts,
                    "total_mats": sum(sub_counts),
                    "single_density_pct": rec["single_density_pct"],
                    "rays": [[list(r) for r in rl] for rl in ray_lists],
                    "covers": [[[list(row) for row in R] for R in cv] for cv in sub_covers],
                }
                if smallest_full is None:
                    fails = verify_empirical(delta, M0, c, ray_lists, sub_covers, k_max=10000)
                    entry["empirical_failures_10k"] = fails
                    smallest_full = entry
                    print(f"  [FIRST FULL] Delta={delta} ({sname}) M0={M0} c={c} "
                          f"counts={sub_counts} total={sum(sub_counts)} fails_10k={fails}")
                if best_compact is None or sum(sub_counts) < best_compact["total_mats"]:
                    fails = entry.get("empirical_failures_10k")
                    if fails is None:
                        fails = verify_empirical(delta, M0, c, ray_lists, sub_covers, k_max=10000)
                        entry["empirical_failures_10k"] = fails
                    best_compact = entry
        if any_interesting or max(v["min_subcone_pct"] for v in rec["splits"].values()) >= 25.0:
            top_results.append(rec)

    # Diagnostic: check union of all primitive Delta <= 1500 automorphs per 8tri sub-cone
    all_mats = [R for mset in by_delta.values() for R in mset]
    union_8tri: List[Dict[str, Any]] = []
    tbl47 = tables[47]
    for idx, rays in enumerate(SPLIT_SPECS["8tri"]):
        good = [R for R in all_mats if m4_maps_rays_to_cone(R, rays)]
        u4 = u3 = u5 = 0
        mm = []
        for R in good:
            m4, m3, m5, mf = m4_crt_masks(R, tbl47)
            u4 |= m4
            u3 |= m3
            u5 |= m5
            if mf:
                mm.append((mf, R))
        ok, ch, cov = greedy_cover(mm, 384, cap=250)
        union_8tri.append({
            "cone_idx": idx,
            "rays": [list(r) for r in rays],
            "good_mats": len(good),
            "full_cover": ok,
            "covered": f"{cov}/384",
            "pct": round(100.0 * cov / 384, 2),
            "crt4": f"{u4.bit_count()}/16",
            "crt3": f"{u3.bit_count()}/12",
            "crt5": f"{u5.bit_count()}/2",
            "mats_used": len(ch),
        })

    # Sort best partial diagnostics (min across 8tri sub-cones)
    best_by_cov = sorted(
        top_results,
        key=lambda r: r["splits"]["8tri"]["min_subcone_pct"],
        reverse=True,
    )[:15]

    comp = run_composition_probe(by_delta, tables, cap=30)
    win = comp["smallest_full_2way"] or comp["smallest_full_3way"]

    out: Dict[str, Any] = {
        "problem": "OeisA160324.phase7c_m4_regular2510_probe",
        "delta_max": 1500,
        "distinct_deltas_found": len(deltas),
        "deltas_evaluated": len(cand_deltas),
        "delta_mod5_distribution": {str(k): v for k, v in sorted(d_mod5.items())},
        "total_elapsed_sec": round(time.perf_counter() - t0, 2),
        "max_marginal_crt_across_deltas": {
            sname: {
                "CRT4_pct": round(100.0 * v["CRT4"] / 16, 2),
                "CRT3_pct": round(100.0 * v["CRT3"] / 12, 2),
                "CRT5_pct": round(100.0 * v["CRT5"] / 2, 2),
                "best_min_subcone_full_pct": v["full"],
            }
            for sname, v in max_marg.items()
        },
        "union_all_primitive_le_1500_8tri": union_8tri,
        "smallest_full_cover": smallest_full,
        "best_compact_cover": best_compact,
        "composition_probe": comp,
        "top_15_by_coverage": best_by_cov,
        "go_no_go": (
            f"GO ({win['way']}-way Delta={win['delta']}, {win['split']}, {win['total_mats']} mats, 0 failures)"
            if (win is not None and win["empirical_failures_10k"] == 0)
            else "NO-GO (need larger composite pool)"
        ),
    }

    raw = json.dumps(out, indent=2)
    out_path = sys.argv[1] if len(sys.argv) > 1 else "certificates/colab_phase7c_m4_probe.json"
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(raw)
    print(f"\nDONE total_sec={out['total_elapsed_sec']} go_no_go={out['go_no_go']} "
          f"bytes={len(raw)} sha256={hashlib.sha256(raw.encode()).hexdigest()}")
    print("MAX_MARGINAL_CRT:", json.dumps(out["max_marginal_crt_across_deltas"], indent=2))
    if smallest_full:
        print("SMALLEST_FULL:", {k: smallest_full[k] for k in ("delta", "M0", "c", "split", "counts", "total_mats", "single_density_pct", "empirical_failures_10k")})
    if best_compact and best_compact is not smallest_full:
        print("BEST_COMPACT:", {k: best_compact[k] for k in ("delta", "M0", "c", "split", "counts", "total_mats", "single_density_pct", "empirical_failures_10k")})


if __name__ == "__main__":
    main()
