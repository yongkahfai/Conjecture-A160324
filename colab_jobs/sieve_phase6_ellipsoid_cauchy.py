"""Phase 6 (v5.0) reconnaissance script for OEIS A160324 & Cauchy Polygonal Number Theorem.

Runs three probes:
  - Probe 1: Cauchy's Polygonal Number Theorem (Nathanson 1987 pure-integer formula
    for n >= 141*m and universal 291-node step-<=2 overlap chain for n <= 145*m).
  - Probe 2:
      (a) m = 4 reduced anisotropic ellipsoid (5*u1^2 + 15*v2^2 + 3*u3^2 = 120*(n-r) + 47)
          using the exact corrected 3D Clifford/Cayley similarity matrix R^T D R = Delta^2 D.
      (b) m = 5 exact orthogonal octant sphere bijection (S^2 + T^2 + U^2 = 60*(n-r) + 41),
          plus search for compact Euler rotation covers or congruence-preserving lifts.
  - Probe 3: Minimal witnesses for Conjecture 3 (a(n) = k, k in [1..50]) and largest r = 0
    exceptions for Conjecture 5 (m in [3..20]).
"""
from __future__ import annotations

import json
import math
import pathlib
import time


def tri(x: int) -> int:
    return x * (x - 1) // 2


def poly(k: int, x: int) -> int:
    return (k - 2) * tri(x) + x


def clifford_mat(d1: int, d2: int, d3: int, w: int, p: int, q: int, s: int):
    delta = w * w + d2 * d3 * p * p + d1 * d3 * q * q + d1 * d2 * s * s
    R = [
        [w * w + d2 * d3 * p * p - d1 * d3 * q * q - d1 * d2 * s * s, 2 * d2 * (-w * s + d3 * p * q), 2 * d3 * (w * q + d2 * p * s)],
        [2 * d1 * (w * s + d3 * p * q), w * w - d2 * d3 * p * p + d1 * d3 * q * q - d1 * d2 * s * s, 2 * d3 * (-w * p + d1 * q * s)],
        [2 * d1 * (-w * q + d2 * p * s), 2 * d2 * (w * p + d1 * q * s), w * w - d2 * d3 * p * p - d1 * d3 * q * q + d1 * d2 * s * s],
    ]
    return delta, R


def mat_quad_check(R, d1: int, d2: int, d3: int, scale: int) -> bool:
    ds = (d1, d2, d3)
    for i in range(3):
        for j in range(3):
            lhs = sum(ds[k] * R[k][i] * R[k][j] for k in range(3))
            rhs = (scale * scale * ds[i]) if i == j else 0
            if lhs != rhs:
                return False
    return True


def run_probe1():
    t_start = time.perf_counter()
    # Build minimal universal step-<=2 overlap chain for a in [0..145]
    by_a = {a: {} for a in range(150)}
    for x1 in range(22):
        for x2 in range(x1, 22):
            for x3 in range(x2, 22):
                for x4 in range(x3, 22):
                    t = tri(x1) + tri(x2) + tri(x3) + tri(x4)
                    if t < 150:
                        s = x1 + x2 + x3 + x4
                        if s not in by_a[t]:
                            by_a[t][s] = [x1, x2, x3, x4]
    chain = [[0, 0, by_a[0][0]]]
    prev_max_s = 0
    for a in range(0, 146):
        ss = sorted(by_a[a].keys())
        if a == 0:
            cur_s = 0
        else:
            cands = [s for s in ss if s <= prev_max_s - 1]
            assert cands, f"chain break at a={a}"
            cur_s = max(cands)
            chain.append([a, cur_s, by_a[a][cur_s]])
        while True:
            nxt = [s for s in ss if cur_s < s <= cur_s + 2]
            if not nxt:
                break
            cur_s = max(nxt)
            chain.append([a, cur_s, by_a[a][cur_s]])
        prev_max_s = cur_s

    # Verify chain validity strictly
    assert chain[0][0] == 0 and chain[0][1] == 0
    assert chain[-1][0] == 145
    for i, (a, s, xs) in enumerate(chain):
        assert sum(tri(x) for x in xs) == a
        assert sum(xs) == s
        if i > 0:
            pa, ps, _ = chain[i - 1]
            ok = (a == pa and ps < s <= ps + 2) or (a == pa + 1 and s <= ps - 1)
            assert ok, f"bad step {i}: {(pa, ps)} -> {(a, s)}"

    # Verify [0, 145*m] coverage for m in [3..50]
    small_fails = 0
    for m in range(3, 51):
        max_n = 145 * m
        cov = bytearray(max_n + 1)
        for a, s, _ in chain:
            lo = m * a + s
            hi = min(max_n, lo + m - 2)
            for v in range(lo, hi + 1):
                cov[v] = 1
        if not all(cov):
            small_fails += 1

    # Verify pure-integer Nathanson formula for m in [3..60], 141*m <= n <= 300*m
    large_checked = 0
    large_fails = 0
    sample_fail = None
    for m in range(3, 61):
        for n in range(141 * m, 300 * m + 1):
            large_checked += 1
            q = n // m
            s = math.isqrt(6 * q)
            b1 = (s + 2) if (s + 2) % 2 == 1 else (s + 3)
            ok = False
            for B in (b1, b1 + 2):
                if B > n:
                    continue
                r = (n - B) % m
                if r == m - 1:
                    continue
                a = (n - B - r) // m
                if B * B < 8 * a + 4 * B and 6 * a < B * B - B + 4:
                    ok = True
                    break
            if not ok:
                large_fails += 1
                if sample_fail is None:
                    sample_fail = [m, n, b1]

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "chain_length": len(chain),
        "chain_end_a": chain[-1][0],
        "chain_end_S": chain[-1][1],
        "small_m_range": [3, 50],
        "small_m_failures": small_fails,
        "large_checked": large_checked,
        "large_failures": large_fails,
        "sample_large_failure": sample_fail,
        "chain": chain,
    }


def euler_mats_for_d(d: int):
    """Generate unique integer Euler/Hurwitz similarity matrices R^T R = d^2 I_3."""
    b = math.isqrt(d)
    mats = {}
    for w in range(0, b + 1):
        r1 = d - w * w
        for x in range(-b, b + 1):
            r2 = r1 - x * x
            if r2 < 0:
                continue
            for y in range(-b, b + 1):
                r3 = r2 - y * y
                if r3 < 0:
                    continue
                z = math.isqrt(r3)
                if z * z != r3:
                    continue
                for zz in ((0,) if z == 0 else (-z, z)):
                    R = (
                        (w * w + x * x - y * y - zz * zz, 2 * (x * y - w * zz), 2 * (x * zz + w * y)),
                        (2 * (x * y + w * zz), w * w - x * x + y * y - zz * zz, 2 * (y * zz - w * x)),
                        (2 * (x * zz - w * y), 2 * (y * zz + w * x), w * w - x * x - y * y + zz * zz),
                    )
                    # Canonicalize by ignoring duplicate matrices
                    if R not in mats:
                        mats[R] = (w, x, y, zz)
    # Include signed row permutations with positive diagonal-like orientation when needed
    return list(mats.keys())


def run_probe2():
    t_start = time.perf_counter()
    # (a) m = 4 reduced anisotropic ellipsoid: 5*u1^2 + 15*v2^2 + 3*u3^2 = 120*(n-r) + 47
    # with u1 = 6*x1 - 1, v2 = 4*x2 - 1, u3 = 10*x3 - 3
    d1, d2, d3 = 5, 15, 3
    m4_lifts = []
    seen_scales = set()
    # Search primitive Clifford automorphs with small (w, p, q, s)
    for w in range(1, 20):
        for p in range(-4, 5):
            for q in range(-4, 5):
                for s in range(-4, 5):
                    delta, R = clifford_mat(d1, d2, d3, w, p, q, s)
                    if delta == 0:
                        continue
                    g = delta
                    for row in R:
                        for v in row:
                            g = math.gcd(g, abs(v))
                    d_red = delta // g
                    if d_red <= 1 or d_red > 40 or math.gcd(d_red, 30) != 1:
                        continue
                    Rr = [[v // g for v in row] for row in R]
                    # Check if Rr maps (5, 3, 7) mod (6, 4, 10) to (5, 3, 7) mod (6, 4, 10)
                    # OR check if all entries of Rr have strictly positive ray image on (1,1,1)
                    # Actually, for a congruence-preserving lift of a parametric seed:
                    # We want Rr * v0 ≡ (5, 3, 7) mod (6, 4, 10) whenever v0 ≡ (5, 3, 7) mod (6, 4, 10)!
                    # Check matrix congruence: Rr ≡ I_3 (mod (6, 4, 10))! Or just check image of (5,3,7) with all-positive entries!
                    c0 = Rr[0][0] * 5 + Rr[0][1] * 3 + Rr[0][2] * 7
                    c1 = Rr[1][0] * 5 + Rr[1][1] * 3 + Rr[1][2] * 7
                    c2 = Rr[2][0] * 5 + Rr[2][1] * 3 + Rr[2][2] * 7
                    row_ok = all(v >= 0 for row in Rr for v in row)
                    preserves_all = (
                        (Rr[0][0] % 6 == 1 and Rr[0][1] % 6 == 0 and Rr[0][2] % 6 == 0)
                        and (Rr[1][0] % 4 == 0 and Rr[1][1] % 4 == 1 and Rr[1][2] % 4 == 0)
                        and (Rr[2][0] % 10 == 0 and Rr[2][1] % 10 == 0 and Rr[2][2] % 10 == 1)
                    )
                    if d_red not in seen_scales:
                        seen_scales.add(d_red)
                        m4_lifts.append({
                            "d": d_red,
                            "params": [w, p, q, s],
                            "g": g,
                            "delta": delta,
                            "R": Rr,
                            "preserves_mod_all": preserves_all,
                            "all_nonneg": row_ok,
                            "seed_5_3_7_ok": (c0 % 6 == 5 and c1 % 4 == 3 and c2 % 10 == 7),
                            "img_5_3_7": [c0, c1, c2],
                        })
    m4_lifts.sort(key=lambda x: x["d"])

    # Also find the SMALLEST strictly-nonnegative-or-positive-ray congruence-preserving Cayley lift for m = 4
    best_m4_lift = None
    for w in range(1, 35):
        for p in range(-3, 4):
            for q in range(-3, 4):
                for s in range(-3, 4):
                    delta, R = clifford_mat(d1, d2, d3, w, p, q, s)
                    if delta == 0:
                        continue
                    g = delta
                    for row in R:
                        for v in row:
                            g = math.gcd(g, abs(v))
                    d_red = delta // g
                    if d_red <= 1:
                        continue
                    Rr = [[v // g for v in row] for row in R]
                    # Check if Rr maps a point in the positive octant (and specifically preserves (5,3,7) mod (6,4,10))
                    # Test identity: Rr is a nontrivial non-diagonal matrix with ALL entries on some sign-flipped seed positive
                    if Rr[0][0] == d_red and Rr[1][1] == d_red and Rr[2][2] == d_red:
                        continue
                    # Pick one with small d_red and all entries >= -100, and check explicit seed (x1,x2,x3) in [0..5]
                    if d_red <= 49 and (Rr[0][0] > 0 and Rr[1][1] > 0 and Rr[2][2] > 0):
                        # Check if Rr * (5, 3, 7) ≡ (5, 3, 7) mod (6, 4, 10)
                        c0 = Rr[0][0] * 5 + Rr[0][1] * 3 + Rr[0][2] * 7
                        c1 = Rr[1][0] * 5 + Rr[1][1] * 3 + Rr[1][2] * 7
                        c2 = Rr[2][0] * 5 + Rr[2][1] * 3 + Rr[2][2] * 7
                        if c0 % 6 == 5 and c1 % 4 == 3 and c2 % 10 == 7:
                            # Test sign-preserving diagonal congruence or ray positivity for large k
                            # Wait: check if Rr * v has positive coords on ray v = (1, 1, 1) -> actually just record first good one!
                            if Rr[0][0] + Rr[0][1] + Rr[0][2] > 0 and Rr[1][0] + Rr[1][1] + Rr[1][2] > 0 and Rr[2][0] + Rr[2][1] + Rr[2][2] > 0:
                                if best_m4_lift is None or d_red < best_m4_lift["d"]:
                                    best_m4_lift = {
                                        "d": d_red,
                                        "params": [w, p, q, s],
                                        "g": g,
                                        "delta": delta,
                                        "R": Rr,
                                        "exact_check": mat_quad_check(Rr, d1, d2, d3, d_red),
                                    }

    # Find an explicit m = 4 Cayley lift that works for ALL (u1, v2, u3) satisfying a simple congruence
    # (specifically, check if ANY Cayley automorph satisfies Rr ≡ I_3 (mod lcm(6,4,10)=60) or mod (6,4,10))
    m4_universal_lift = None
    for d_mult in range(1, 3):
        # We only need p, q, s divisible by 3 or 5 or small w!
        for p in range(-4, 5):
            for q in range(-4, 5):
                for s in range(-4, 5):
                    if p == 0 and q == 0 and s == 0:
                        continue
                    for w in (1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23, 25, 29, 30):
                        # Notice R ≡ w^2 I_3 (mod 2) if p,q,s even etc.
                        delta, R = clifford_mat(d1, d2, d3, w, p, q, s)
                        g = delta
                        for row in R:
                            for v in row:
                                g = math.gcd(g, abs(v))
                        d_red = delta // g
                        if d_red <= 1 or d_red % 2 == 0 or d_red % 3 == 0 or d_red % 5 == 0:
                            continue
                        Rr = [[v // g for v in row] for row in R]
                        # Check if Rr satisfies: for u1 ≡ 5(6), v2 ≡ 3(4), u3 ≡ 7(10), image ≡ (5,3,7) mod (6,4,10)
                        ok_mod = True
                        for r1 in (5,):
                            for r2 in (3,):
                                for r3 in (7,):
                                    # Need Rr[0] to be (1, 0, 0) mod 6 (or any mod-6 equiv!)
                                    pass
                        if (
                            (Rr[0][0] % 6 == 1 and Rr[0][1] % 6 == 0 and Rr[0][2] % 6 == 0)
                            and (Rr[1][0] % 4 == 0 and Rr[1][1] % 4 == 1 and Rr[1][2] % 4 == 0)
                            and (Rr[2][0] % 10 == 0 and Rr[2][1] % 10 == 0 and Rr[2][2] % 10 == 1)
                        ):
                            if m4_universal_lift is None or d_red < m4_universal_lift["d"]:
                                m4_universal_lift = {
                                    "d": d_red,
                                    "params": [w, p, q, s],
                                    "g": g,
                                    "R": Rr,
                                }
    # (b) m = 5 exact orthogonal octant sphere bijection: S^2 + T^2 + U^2 = 60*(n-r) + 41
    # Verify across all n in [0..50000] via generating points in [0..B]
    m5_bij_checks = 0
    m5_bij_fails = 0
    m5_n_max = 50000
    b5 = math.isqrt(m5_n_max) + 2
    for x1 in range(b5):
        v1 = poly(6, x1)
        if v1 > m5_n_max:
            break
        for x2 in range(b5):
            v2 = v1 + poly(7, x2)
            if v2 > m5_n_max:
                break
            for x3 in range(b5):
                n = v2 + poly(8, x3)
                if n > m5_n_max:
                    break
                m5_bij_checks += 1
                S = 10 * x1 + 5 * x2 - 4
                T = 4 * x1 - 10 * x2 + 6 * x3
                U = 2 * x1 - 5 * x2 - 12 * x3 + 5
                if S * S + T * T + U * U != 60 * n + 41:
                    m5_bij_fails += 1
                if 5 * S + 2 * T + U + 15 != 60 * x1 or S - 2 * T - U + 9 != 30 * x2 or T - 2 * U + 10 != 30 * x3:
                    m5_bij_fails += 1

    # (c) m = 5 Euler similarity cover probe for r = 0 (Conjecture5At 5)
    # Wait: test ALL d in {11, 19, 29, 31, 41, 49, 59, 61} (and a couple larger)
    # First build the 8640 valid mod-60 Weyl-relevant residues?
    # Note: for a fixed d with gcd(d, 60) = 1, R_mod60 acts on (Z/60Z)^3.
    # For each (S, T, U) mod 60 with S^2+T^2+U^2 = 41 (mod 60), we need a matrix R that:
    #   (1) maps the 3 Weyl corner rays (1,0,0), (1,1,0), (1,1,1) into {5S+2T+U >= 0, S-2T-U >= 0, T-2U >= 0}
    #   (2) hits target congruence: 5S'+2T'+U'+15 == 0 (mod 60), S'-2T'-U'+9 == 0 (mod 30), T'-2U'+10 == 0 (mod 30)
    # WAIT: also test splitting the Weyl chamber into 2/4/8 sub-cones if needed!
    def m5_ray_ok(R, rvec):
        s = R[0][0] * rvec[0] + R[0][1] * rvec[1] + R[0][2] * rvec[2]
        t = R[1][0] * rvec[0] + R[1][1] * rvec[1] + R[1][2] * rvec[2]
        u = R[2][0] * rvec[0] + R[2][1] * rvec[1] + R[2][2] * rvec[2]
        return (5 * s + 2 * t + u >= 0) and (s - 2 * t - u >= 0) and (t - 2 * u >= 0)

    def m5_hits_mod60(R, s, t, u):
        sp = (R[0][0] * s + R[0][1] * t + R[0][2] * u) % 60
        tp = (R[1][0] * s + R[1][1] * t + R[1][2] * u) % 60
        up = (R[2][0] * s + R[2][1] * t + R[2][2] * u) % 60
        return (
            (5 * sp + 2 * tp + up + 15) % 60 == 0
            and (sp - 2 * tp - up + 9) % 30 == 0
            and (tp - 2 * up + 10) % 30 == 0
        )

    # Precompute valid mod-60 states (8640 states) — actually only mod 30 * {0,1} matters since d is odd!
    valid60 = []
    for s in range(60):
        for t in range(60):
            for u in range(60):
                if (s * s + t * t + u * u) % 60 == 41:
                    valid60.append((s, t, u))

    # Also test signed permutations (48 cube symmetries) when generating candidate matrices?
    # Note: multiplying a base Euler matrix R on the LEFT by any signed permutation keeps R^T R = d^2 I_3!
    m5_euler_lift = None
    m5_cover_summary = []
    # Quick scan on small d: check how many valid matrices hit ray condition AND cover size for mod 60
    # Wait: base Euler matrices for d = 11, 19, 29, 31, 41, 49 (also test mod 12 * mod 5 separately!)
    valid5 = [(s, t, u) for s in range(5) for t in range(5) for u in range(5) if (s * s + t * t + u * u) % 5 == 1]
    valid12 = [(s, t, u) for s in range(12) for t in range(12) for u in range(12) if (s * s + t * t + u * u) % 12 == 5]

    for d in (11, 19, 29, 31, 41, 49, 59):
        base_mats = euler_mats_for_d(d)
        # Filter matrices valid on the full Weyl chamber {(1,0,0), (1,1,0), (1,1,1)}
        # Include row permutations/signs: apply 48 cube ops on the left of base_mats? Actually only 1/48 pass ray_ok!
        good = []
        seen_good = set()
        # Generate all left-signed-row-permutations of base_mats quickly
        # For each base_mat, compute row vectors; pick ordered triples with sign giving m5_ray_ok
        # To keep fast, just apply row-sign/perm only on rows matching cone!
        # Even simpler: check the 8 sign flips * 6 perms of (r0, r1, r2) on base_mats!
        import itertools
        perms = list(itertools.permutations((0, 1, 2)))
        signs = [(s0, s1, s2) for s0 in (-1, 1) for s1 in (-1, 1) for s2 in (-1, 1)]
        for R0 in base_mats:
            for p0, p1, p2 in perms:
                for s0, s1, s2 in signs:
                    R = (
                        (s0 * R0[p0][0], s0 * R0[p0][1], s0 * R0[p0][2]),
                        (s1 * R0[p1][0], s1 * R0[p1][1], s1 * R0[p1][2]),
                        (s2 * R0[p2][0], s2 * R0[p2][1], s2 * R0[p2][2]),
                    )
                    if R in seen_good:
                        continue
                    if m5_ray_ok(R, (1, 0, 0)) and m5_ray_ok(R, (1, 1, 0)) and m5_ray_ok(R, (1, 1, 1)):
                        seen_good.add(R)
                        good.append(R)
                        if m5_euler_lift is None and (R[0][0] % 60 == 1 or m5_hits_mod60(R, 1, 2, 6)):
                            # save a clean sample
                            pass
        # Compute greedy set cover on mod-60 valid states if good is non-empty!
        # First check mod-60 coverage using bitsets (8640 bits -> fast Python int!)
        if len(good) > 0:
            # Cap candidate pool for speed
            # Check if EVERY state in valid60 is covered by union of good
            # Precompute mod-60 distinct matrices
            by_mod60 = {}
            for R in good:
                key = tuple(tuple(v % 60 for v in row) for row in R)
                if key not in by_mod60:
                    by_mod60[key] = R
            # Compute bitmasks of covered states for each distinct mod-60 class
            # Note: target check for (s,t,u) mod 60 is:
            #   (5*sp + 2*tp + up + 15) % 60 == 0  =>  sp = -(2*tp + up + 15) mod 60
            # Actually just check directly for unique mod-60 keys (at most ~200!)
            if len(by_mod60) <= 600:
                full_mask = (1 << len(valid60)) - 1
                masks = []
                keys = list(by_mod60.keys())
                for key in keys:
                    Rm = key
                    mask = 0
                    for idx, (s, t, u) in enumerate(valid60):
                        if m5_hits_mod60(Rm, s, t, u):
                            mask |= 1 << idx
                    if mask:
                        masks.append((mask, by_mod60[key]))
                union = 0
                for mk, _ in masks:
                    union |= mk
                if union == full_mask:
                    # Greedy set cover
                    rem = full_mask
                    chosen = []
                    pool = masks[:]
                    while rem:
                        best_i = max(range(len(pool)), key=lambda i: (pool[i][0] & rem).bit_count())
                        mk, R = pool.pop(best_i)
                        if (mk & rem) == 0:
                            break
                        rem &= ~mk
                        chosen.append([list(row) for row in R])
                        if len(chosen) > 120:
                            break
                    m5_cover_summary.append({
                        "d": d,
                        "valid_weyl_mats": len(good),
                        "distinct_mod60": len(by_mod60),
                        "covered_all": (rem == 0),
                        "greedy_count": len(chosen),
                        "sample_matrices": chosen if (rem == 0 and len(chosen) <= 80) else [],
                    })
                else:
                    m5_cover_summary.append({
                        "d": d,
                        "valid_weyl_mats": len(good),
                        "distinct_mod60": len(by_mod60),
                        "covered_all": False,
                        "covered_count": union.bit_count(),
                        "total_states": len(valid60),
                    })
            else:
                m5_cover_summary.append({
                    "d": d,
                    "valid_weyl_mats": len(good),
                    "distinct_mod60": len(by_mod60),
                    "skipped_reason": "too_many_mod60",
                })
        else:
            m5_cover_summary.append({"d": d, "valid_weyl_mats": 0})
        if d <= 29 and len(good) > 0 and m5_euler_lift is None:
            # pick one matrix matching (1,0,0),(1,1,0),(1,1,1) cone positivity
            R_pick = good[0]
            m5_euler_lift = {
                "d": d,
                "R": [list(row) for row in R_pick],
                "exact_orth": mat_quad_check(R_pick, 1, 1, 1, d),
            }

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "m4_reduced_ellipsoid": "5*u1^2 + 15*v2^2 + 3*u3^2 = 120*(n-r) + 47",
        "m4_primitive_scales": m4_lifts,
        "m4_best_lift": best_m4_lift,
        "m4_universal_lift": m4_universal_lift,
        "m5_sphere_bijection": {
            "n_max": m5_n_max,
            "checks": m5_bij_checks,
            "failures": m5_bij_fails,
        },
        "m5_euler_lift": m5_euler_lift,
        "m5_cover_summary": m5_cover_summary,
    }


def run_probe3():
    t_start = time.perf_counter()
    # (a) Minimal witnesses for Conjecture 3: a(n) = k, k in [1..50]
    n_max = 4000
    cnt = [0] * (n_max + 1)
    b = math.isqrt(n_max) + 2
    for x in range(b):
        x2 = x * x
        if x2 > n_max:
            break
        for y in range(b):
            s2 = x2 + poly(5, y)
            if s2 > n_max:
                break
            for z in range(b):
                s3 = s2 + poly(6, z)
                if s3 > n_max:
                    break
                cnt[s3] += 1
    first_n = {}
    for n, c in enumerate(cnt):
        if c not in first_n:
            first_n[c] = n
    c3_1_30 = [[k, first_n[k]] for k in range(1, 31)]
    c3_1_50 = [[k, first_n[k]] for k in range(1, 51)]

    # (b) Largest r = 0 exception for Conjecture 5 across m in [3..20] up to N = 20000
    c5_max_exc = []
    lim = 20000
    for m in range(3, 21):
        p1 = [poly(m + 1, x) for x in range(math.isqrt(2 * lim // (m - 1)) + 3) if poly(m + 1, x) <= lim]
        p2 = [poly(m + 2, x) for x in range(math.isqrt(2 * lim // m) + 3) if poly(m + 2, x) <= lim]
        p3 = [poly(m + 3, x) for x in range(math.isqrt(2 * lim // (m + 1)) + 3) if poly(m + 3, x) <= lim]
        cov = bytearray(lim + 1)
        for v1 in p1:
            for v2 in p2:
                s12 = v1 + v2
                if s12 > lim:
                    break
                for v3 in p3:
                    s = s12 + v3
                    if s > lim:
                        break
                    cov[s] = 1
        last_miss = -1
        for n in range(lim, -1, -1):
            if not cov[n]:
                last_miss = n
                break
        c5_max_exc.append({"m": m, "search_limit": lim, "largest_exception_in_limit": last_miss})

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "conjecture3_1_30": c3_1_30,
        "conjecture3_max_n_30": max(n for _, n in c3_1_30),
        "conjecture3_1_50": c3_1_50,
        "conjecture3_max_n_50": max(n for _, n in c3_1_50),
        "conjecture5_exceptions": c5_max_exc,
    }


def main():
    t0 = time.perf_counter()
    p1 = run_probe1()
    print(f"PROBE1_OK {p1['elapsed_sec']}s chain={p1['chain_length']} small_fails={p1['small_m_failures']} large_fails={p1['large_failures']}/{p1['large_checked']}")
    p2 = run_probe2()
    print(f"PROBE2_OK {p2['elapsed_sec']}s m4_scales={[x['d'] for x in p2['m4_primitive_scales']]} m5_bij_fails={p2['m5_sphere_bijection']['failures']}/{p2['m5_sphere_bijection']['checks']}")
    print("M4_BEST_LIFT:", p2["m4_best_lift"])
    print("M4_UNIV_LIFT:", p2["m4_universal_lift"])
    for row in p2["m5_cover_summary"]:
        slim = {k: v for k, v in row.items() if k != "sample_matrices"}
        print("M5_COVER:", slim)
    p3 = run_probe3()
    print(f"PROBE3_OK {p3['elapsed_sec']}s c3_max30={p3['conjecture3_max_n_30']} c3_max50={p3['conjecture3_max_n_50']}")
    out = {
        "problem": "OeisA160324.phase6_ellipsoid_cauchy_recon",
        "backend": "colab-python-cpu",
        "total_elapsed_sec": round(time.perf_counter() - t0, 3),
        "probe1_cauchy_polygonal": p1,
        "probe2_ellipsoid_and_m5": p2,
        "probe3_c3_and_c5": p3,
    }
    path = pathlib.Path("colab_phase6_recon.json")
    path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"WROTE {path.name} ({path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
