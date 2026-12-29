"""Phase 7b Micro-Probe: m = 5 (S^2 + T^2 + U^2 = 60n + 41) 100% Mod-60 Cover Check.

Tests d in {119, 161, 187, 209, 221, 247, 253, 299} with cap = 250 under 0split, 2split, and 4tri,
enforcing a ~20s per-modulus runtime cap so the entire probe completes cleanly inside ~2 minutes.
Also analyzes (S % 5, S % 4) CRT-chunked decide sizes for the 8,640 valid mod-60 triples.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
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


BASE_WEYL = orient_ccw([(1, 0, 0), (1, 1, 0), (1, 1, 1)])
SPLIT_SPECS: Dict[str, List[List[Vec3]]] = {
    "0split": [BASE_WEYL],
    "2split": [
        orient_ccw([(1, 0, 0), (2, 1, 0), (1, 1, 1)]),
        orient_ccw([(2, 1, 0), (1, 1, 0), (1, 1, 1)]),
    ],
    "4tri": subdivide_4tri(BASE_WEYL),
}


def mat_mul_vec(R: Mat3, v: Vec3) -> Vec3:
    return (
        R[0][0] * v[0] + R[0][1] * v[1] + R[0][2] * v[2],
        R[1][0] * v[0] + R[1][1] * v[1] + R[1][2] * v[2],
        R[2][0] * v[0] + R[2][1] * v[1] + R[2][2] * v[2],
    )


def euler_mats_for_d_capped(d: int, deadline: float) -> Tuple[List[Mat3], bool]:
    """Enumerate unique signed-permuted Euler similarity matrices with a soft time deadline."""
    lim = math.isqrt(d)
    quats = []
    for a in range(0, lim + 1):
        if time.perf_counter() > deadline:
            return [], True
        a2 = a * a
        for b in range(-lim, lim + 1):
            ab = a2 + b * b
            if ab > d:
                continue
            for c in range(-lim, lim + 1):
                abc = ab + c * c
                if abc > d:
                    continue
                rem = d - abc
                e = math.isqrt(rem)
                if e * e == rem:
                    quats.append((a, b, c, e))
                    if e > 0:
                        quats.append((a, b, c, -e))
    mats: Set[Mat3] = set()
    perms = list(itertools.permutations(range(3)))
    signs = list(itertools.product((-1, 1), repeat=3))
    for idx, (a, b, c, e) in enumerate(quats):
        if idx % 32 == 0 and time.perf_counter() > deadline:
            return sorted(mats), True
        M = (
            (a * a + b * b - c * c - e * e, 2 * (b * c - a * e), 2 * (b * e + a * c)),
            (2 * (b * c + a * e), a * a - b * b + c * c - e * e, 2 * (c * e - a * b)),
            (2 * (b * e - a * c), 2 * (c * e + a * b), a * a - b * b - c * c + e * e),
        )
        for perm in perms:
            r0, r1, r2 = M[perm[0]], M[perm[1]], M[perm[2]]
            for s0, s1, s2 in signs:
                R: Mat3 = (
                    (s0 * r0[0], s0 * r0[1], s0 * r0[2]),
                    (s1 * r1[0], s1 * r1[1], s1 * r1[2]),
                    (s2 * r2[0], s2 * r2[1], s2 * r2[2]),
                )
                mats.add(R)
    return sorted(mats), False


def m5_maps_rays_to_cone(R: Mat3, rays: List[Vec3]) -> bool:
    for r in rays:
        S, T, U = mat_mul_vec(R, r)
        if not (5 * S + 2 * T + U >= 0 and S - 2 * T - U >= 0 and T - 2 * U >= 0):
            return False
    return True


def m5_hits_mod(R: Mat3, v: Vec3, mod: int) -> bool:
    S, T, U = mat_mul_vec(R, v)
    if mod == 4:
        return ((5 * S + 2 * T + U + 15) % 4 == 0) and ((S - 2 * T - U + 9) % 2 == 0) and ((T - 2 * U + 10) % 2 == 0)
    if mod == 3:
        return ((5 * S + 2 * T + U) % 3 == 0) and ((S - 2 * T - U) % 3 == 0) and ((T - 2 * U + 1) % 3 == 0)
    if mod == 5:
        return ((5 * S + 2 * T + U) % 5 == 0) and ((S - 2 * T - U + 4) % 5 == 0) and ((T - 2 * U) % 5 == 0)
    raise ValueError(mod)


def valid_res(mod: int, target_r: int) -> List[Vec3]:
    return [
        (a, b, c)
        for a in range(mod)
        for b in range(mod)
        for c in range(mod)
        if (a * a + b * b + c * c) % mod == target_r % mod
    ]


def build_crt_tables() -> Dict[int, Dict[str, Any]]:
    tables: Dict[int, Dict[str, Any]] = {}
    for M0 in (41, 29):
        r4 = valid_res(4, M0)
        r3 = valid_res(3, M0)
        r5 = valid_res(5, M0)
        n4, n3, n5 = len(r4), len(r3), len(r5)
        tables[M0] = {"r4": r4, "r3": r3, "r5": r5, "n4": n4, "n3": n3, "n5": n5, "n35": n3 * n5, "n": n4 * n3 * n5}
    return tables


def m5_mask_crt(R: Mat3, tbl: Dict[str, Any]) -> int:
    m4 = 0
    for i, v in enumerate(tbl["r4"]):
        if m5_hits_mod(R, v, 4):
            m4 |= 1 << i
    if m4 == 0:
        return 0
    m3 = 0
    for i, v in enumerate(tbl["r3"]):
        if m5_hits_mod(R, v, 3):
            m3 |= 1 << i
    if m3 == 0:
        return 0
    m5 = 0
    for i, v in enumerate(tbl["r5"]):
        if m5_hits_mod(R, v, 5):
            m5 |= 1 << i
    if m5 == 0:
        return 0
    n5, n35 = tbl["n5"], tbl["n35"]
    m35 = 0
    t = m3
    while t:
        lsb = t & -t
        m35 |= m5 << (n5 * (lsb.bit_length() - 1))
        t ^= lsb
    full = 0
    t = m4
    while t:
        lsb = t & -t
        full |= m35 << (n35 * (lsb.bit_length() - 1))
        t ^= lsb
    return full


def greedy_bitmask_cover(
    masks_and_mats: List[Tuple[int, Mat3]],
    total_bits: int,
    cap: int,
) -> Tuple[bool, List[Mat3], int]:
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


def sum_three_squares_fast(target: int) -> Vec3:
    r1 = math.isqrt(target)
    for s in range(r1, -1, -1):
        rem1 = target - s * s
        if 3 * s * s < target:
            break
        r2 = min(s, math.isqrt(rem1))
        for t in range(r2, -1, -1):
            rem2 = rem1 - t * t
            if rem2 > t * t:
                break
            u = math.isqrt(rem2)
            if u * u == rem2:
                return (s, t, u)
    raise AssertionError(f"No 3-square rep for {target}")


def verify_empirical(d: int, M0: int, c: int, ray_lists: List[List[Vec3]], covers: List[List[Mat3]], k_max: int = 10000) -> int:
    normals_list = [cone_normals(rays) for rays in ray_lists]
    failures = 0
    for k in range(k_max + 1):
        v0 = sum_three_squares_fast(60 * k + M0)
        hit = -1
        for i, ns in enumerate(normals_list):
            if all(dot3(n, v0) >= 0 for n in ns):
                hit = i
                break
        assert hit >= 0
        ok = False
        for R in covers[hit]:
            S, T, U = mat_mul_vec(R, v0)
            n1, n2, n3 = 5 * S + 2 * T + U + 15, S - 2 * T - U + 9, T - 2 * U + 10
            if n1 >= 0 and n2 >= 0 and n3 >= 0 and n1 % 60 == 0 and n2 % 30 == 0 and n3 % 30 == 0:
                x1, x2, x3 = n1 // 60, n2 // 30, n3 // 30
                assert (2 * x1 * x1 - x1) + (5 * x2 * x2 - 3 * x2) // 2 + (3 * x3 * x3 - 2 * x3) == d * d * k + c
                ok = True
                break
        if not ok:
            failures += 1
    return failures


def main() -> None:
    t_all = time.perf_counter()
    tables = build_crt_tables()
    d_list = [119, 161, 187, 209, 221, 247, 253, 299]
    cap = 250
    per_d_budget = 18.0
    results: List[Dict[str, Any]] = []
    best_full = None
    best_compact = None

    # Compute exact (S % 5, S % 4) chunk distribution for M0 = 41 and 29
    chunk_stats = {}
    for M0 in (41, 29):
        r60 = valid_res(60, M0)
        counts_5_4: Dict[str, int] = {}
        for a, _, _ in r60:
            key = f"{a % 5},{a % 4}"
            counts_5_4[key] = counts_5_4.get(key, 0) + 1
        chunk_stats[str(M0)] = {
            "total_mod60_triples": len(r60),
            "num_chunks_s5_s4": len(counts_5_4),
            "min_chunk_size": min(counts_5_4.values()),
            "max_chunk_size": max(counts_5_4.values()),
        }

    for d in d_list:
        td = time.perf_counter()
        deadline = td + per_d_budget
        d2 = d * d
        M0 = 41 if d2 % 60 == 1 else 29
        assert d2 % 60 in (1, 49), (d, d2 % 60)
        c = (M0 * d2 - 41) // 60
        tbl = tables[M0]
        mats, timed_out = euler_mats_for_d_capped(d, deadline)
        rec: Dict[str, Any] = {
            "d": d,
            "d2": d2,
            "M0": M0,
            "c": c,
            "single_density_pct": round(100.0 / d2, 6),
            "euler_mats_found": len(mats),
            "enum_timed_out": timed_out,
            "splits": {},
        }
        if timed_out:
            rec["elapsed_sec"] = round(time.perf_counter() - td, 2)
            results.append(rec)
            print(f"  [d={d:3d}] ENUM TIMEOUT after {rec['elapsed_sec']}s (mats={len(mats)})")
            continue

        mask_cache: Dict[Mat3, int] = {}
        for sname in ("0split", "2split", "4tri"):
            if time.perf_counter() > deadline + 4.0:
                rec["splits"][sname] = {"skipped_timeout": True}
                continue
            ray_lists = SPLIT_SPECS[sname]
            sub_pcts, sub_counts, sub_covers = [], [], []
            all_full = True
            for rays in ray_lists:
                good = [R for R in mats if m5_maps_rays_to_cone(R, rays)]
                mm = []
                for R in good:
                    if R not in mask_cache:
                        mask_cache[R] = m5_mask_crt(R, tbl)
                    if mask_cache[R]:
                        mm.append((mask_cache[R], R))
                is_full, chosen, cov = greedy_bitmask_cover(mm, tbl["n"], cap=cap)
                sub_pcts.append(round(100.0 * cov / tbl["n"], 3))
                sub_counts.append(len(chosen))
                sub_covers.append(chosen)
                if not is_full:
                    all_full = False
            rec["splits"][sname] = {
                "full_cover": all_full,
                "min_subcone_pct": min(sub_pcts),
                "counts": sub_counts,
                "total_mats": sum(sub_counts),
            }
            if all_full:
                need_first = best_full is None
                need_compact = best_compact is None or sum(sub_counts) < best_compact["total_mats"]
                if need_first or need_compact:
                    fails = verify_empirical(d, M0, c, ray_lists, sub_covers, k_max=10000)
                    rec["empirical_failures_10k"] = fails
                    entry = {
                        "d": d,
                        "M0": M0,
                        "c": c,
                        "split": sname,
                        "counts": sub_counts,
                        "total_mats": sum(sub_counts),
                        "single_density_pct": rec["single_density_pct"],
                        "empirical_failures_10k": fails,
                        "rays": [[list(r) for r in rl] for rl in ray_lists],
                        "covers": [[[list(row) for row in R] for R in cv] for cv in sub_covers],
                    }
                    if need_first:
                        best_full = entry
                    if need_compact:
                        best_compact = entry
        rec["elapsed_sec"] = round(time.perf_counter() - td, 2)
        results.append(rec)
        s0 = rec["splits"].get("0split", {})
        s2 = rec["splits"].get("2split", {})
        s4 = rec["splits"].get("4tri", {})
        print(
            f"  [d={d:3d} M0={M0}] mats={len(mats):5d} "
            f"0s={s0.get('min_subcone_pct','skip')}%({s0.get('total_mats','-')}) "
            f"2s={s2.get('min_subcone_pct','skip')}%({s2.get('total_mats','-')}) "
            f"4t={s4.get('min_subcone_pct','skip')}%({s4.get('total_mats','-')}) "
            f"({rec['elapsed_sec']}s)"
        )

    out = {
        "problem": "OeisA160324.phase7b_m5_micro_probe",
        "cap_per_subcone": cap,
        "per_modulus_budget_sec": per_d_budget,
        "total_elapsed_sec": round(time.perf_counter() - t_all, 2),
        "chunk_stats_s5_s4": chunk_stats,
        "results": results,
        "best_full_cover": best_full,
        "best_compact_cover": best_compact,
        "go_no_go_recommendation": (
            "GO (stretch)" if (best_full is not None and max(best_full["counts"]) <= 180)
            else "NO-GO for default-heartbeat kernel decide (matrix count or coverage gap too large)"
        ),
    }
    raw = json.dumps(out, indent=2)
    import sys
    out_path = sys.argv[1] if len(sys.argv) > 1 else "/content/colab_phase7b_m5_probe.json"
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(raw)
    print(f"DONE total_sec={out['total_elapsed_sec']} best_full={best_full is not None} bytes={len(raw)} sha256={hashlib.sha256(raw.encode()).hexdigest()}")


if __name__ == "__main__":
    main()
