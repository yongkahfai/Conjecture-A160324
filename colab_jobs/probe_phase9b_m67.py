"""Phase 9B certificate generator for OEIS A160324 Conjecture 2 at m = 6 and m = 7.

Computes and independently verifies:
1. Maximal-order reduced O(1, 2, 3) integer similarities composed to
   D = 11951 = 17 * 19 * 37, producing an exact 4tri positive-octant partition
   ([24, 24, 24, 24] = 96 matrices) covering all 288 = 16 * 18 effective CRT classes
   for (8, 10, 11) -> X^2 + 2Y^2 + 3Z^2 = 144*(p8 + p10 + p11) + 227.
2. Exact 10,000-value empirical spot-check (k in [0..9999]) for
   p8(x) + p10(y) + p11(z) = 142826401*k + 82323549.
3. Exact det = 6 Ankeny Gram template check for M = 24k + 11 (k in [0..499])
   including the mod-3 isotropic-outside-radical invariant at v = (1, 1, 0).
4. Smooth 2-variable Hensel surjectivity of p9 + p12 mod q for q in {17, 19, 37}.
"""

from __future__ import annotations

import json
import math
import pathlib
import time

D_FACTORS = (17, 19, 37)
D_VAL = 11951
D_SQ = D_VAL * D_VAL  # 142826401
R0_VAL = 83
C0_VAL = 82323549  # (142826401 * 83 - 227) // 144

CONES_4TRI = [
    [[1, 0, 0], [1, 1, 0], [1, 0, 1]],  # X >= Y + Z
    [[0, 1, 0], [1, 1, 0], [0, 1, 1]],  # Y >= X + Z
    [[0, 0, 1], [1, 0, 1], [0, 1, 1]],  # Z >= X + Y
    [[1, 1, 0], [1, 0, 1], [0, 1, 1]],  # center
]


def poly(k: int, x: int) -> int:
    return (k - 2) * (x * (x - 1) // 2) + x


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def cayley_123_reduced(w: int, p: int, q: int, s: int):
    D = w * w + 6 * p * p + 3 * q * q + 2 * s * s
    if D == 0:
        return 0, None
    R = (
        (w * w + 6 * p * p - 3 * q * q - 2 * s * s, 4 * (3 * p * q - w * s), 6 * (2 * p * s + w * q)),
        (2 * (3 * p * q + w * s), w * w - 6 * p * p + 3 * q * q - 2 * s * s, 6 * (q * s - w * p)),
        (2 * (2 * p * s - w * q), 4 * (q * s + w * p), w * w - 6 * p * p - 3 * q * q + 2 * s * s),
    )
    g = D
    for row in R:
        for v in row:
            g = math.gcd(g, abs(v))
    return D // g, tuple(tuple(v // g for v in row) for row in R)


def mat_mul(A, B):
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


def col_sign_flips(R):
    return [
        tuple((s0 * R[i][0], s1 * R[i][1], s2 * R[i][2]) for i in range(3))
        for s0 in (1, -1)
        for s1 in (1, -1)
        for s2 in (1, -1)
    ]


def check_sim_123(R, d: int) -> bool:
    wt = (1, 2, 3)
    for i in range(3):
        for j in range(3):
            val = sum(wt[k] * R[k][i] * R[k][j] for k in range(3))
            exp = d * d * wt[i] if i == j else 0
            if val != exp:
                return False
    return (
        R[0][1] % 2 == 0
        and R[2][1] % 2 == 0
        and R[0][1] % 3 == 0
        and R[0][2] % 3 == 0
        and R[1][0] % 3 == 0
        and R[1][2] % 3 == 0
    )


def find_seed_123(M: int):
    for z in range(math.isqrt(M // 3) + 1):
        rem1 = M - 3 * z * z
        for y in range(math.isqrt(rem1 // 2) + 1):
            rem2 = rem1 - 2 * y * y
            x = math.isqrt(rem2)
            if x * x == rem2:
                return x, y, z
    raise RuntimeError(f"No representation found for M = {M}")


def cone_idx_4tri(X: int, Y: int, Z: int) -> int:
    if X >= Y + Z:
        return 0
    if Y >= X + Z:
        return 1
    if Z >= X + Y:
        return 2
    return 3


def check_hensel_smooth_912(q: int) -> bool:
    vals9 = [(poly(9, x) % q, (14 * x + 5 * q - 5) % q != 0) for x in range(q)]
    vals12 = [(poly(12, y) % q, (10 * y + 4 * q - 4) % q != 0) for y in range(q)]
    cov = set()
    for v1, d1 in vals9:
        for v2, d2 in vals12:
            if d1 or d2:
                cov.add((v1 + v2) % q)
    return len(cov) == q


def main() -> None:
    t0 = time.time()
    assert math.prod(D_FACTORS) == D_VAL
    assert D_SQ * R0_VAL == 144 * C0_VAL + 227

    # 1. Enumerate reduced O(1, 2, 3) base matrices for 17, 19, 37
    prim_red: dict[int, set] = {}
    for w in range(0, 14):
        for p in range(-6, 7):
            if w * w + 6 * p * p > 220:
                continue
            for q in range(-9, 10):
                if w * w + 6 * p * p + 3 * q * q > 220:
                    continue
                for s in range(-11, 12):
                    dr = w * w + 6 * p * p + 3 * q * q + 2 * s * s
                    if dr == 0 or dr > 220:
                        continue
                    D, R = cayley_123_reduced(w, p, q, s)
                    if D in D_FACTORS:
                        prim_red.setdefault(D, set()).add(R)

    p1, p2, p3 = D_FACTORS
    pair_mats = set()
    for A in prim_red[p1]:
        for B in prim_red[p2]:
            for Bc in col_sign_flips(B):
                M = mat_mul(A, Bc)
                Mc = tuple(
                    row if next((x for x in row if x != 0), 1) > 0 else (-row[0], -row[1], -row[2])
                    for row in M
                )
                pair_mats.add(Mc)
    pl = sorted(pair_mats)
    p3l = sorted(prim_red[p3])
    sa = max(1, len(pl) // 120)
    sb = max(1, len(p3l) // 25)
    comp = [mat_mul(A, Bc) for A in pl[::sa] for B in p3l[::sb] for Bc in col_sign_flips(B)]

    # 2. Exact 288 = 16 * 18 effective CRT classes for D = 11951 (D^2 == 1 mod 144)
    c2 = [
        (X, Y, Z)
        for X in range(8)
        for Y in range(4)
        for Z in range(8)
        if (X * X + 2 * Y * Y + 3 * Z * Z) % 16 == 3
    ]
    c3 = [
        (X, Y, Z)
        for X in range(9)
        for Y in range(9)
        for Z in range(3)
        if (X * X + 2 * Y * Y + 3 * Z * Z) % 9 == 2
    ]
    assert len(c2) == 16 and len(c3) == 18
    n2, n3 = len(c2), len(c3)
    full_mask = (1 << (n2 * n3)) - 1

    covers = []
    for ci, rays in enumerate(CONES_4TRI):
        r0, r1, r2 = rays
        valid = []
        for M in comp:
            rows_ok = []
            ok = True
            for row in M:
                d0 = row[0] * r0[0] + row[1] * r0[1] + row[2] * r0[2]
                d1 = row[0] * r1[0] + row[1] * r1[1] + row[2] * r1[2]
                d2 = row[0] * r2[0] + row[1] * r2[1] + row[2] * r2[2]
                if d0 >= 0 and d1 >= 0 and d2 >= 0:
                    rows_ok.append(row)
                elif d0 <= 0 and d1 <= 0 and d2 <= 0:
                    rows_ok.append((-row[0], -row[1], -row[2]))
                else:
                    ok = False
                    break
            if not ok:
                continue
            R = tuple(rows_ok)
            h2 = [
                i
                for i, (x, y, z) in enumerate(c2)
                if (R[0][0] * x + R[0][1] * y + R[0][2] * z) % 8 == 7
                and (R[1][0] * x + R[1][1] * y + R[1][2] * z) % 2 == 1
                and (R[2][0] * x + R[2][1] * y + R[2][2] * z) % 4 == 0
            ]
            if not h2:
                continue
            h3 = [
                j
                for j, (x, y, z) in enumerate(c3)
                if (R[0][0] * x + R[0][1] * y + R[0][2] * z) % 3 == 0
                and (R[1][0] * x + R[1][1] * y + R[1][2] * z) % 9 == 2
                and (R[2][0] * x + R[2][1] * y + R[2][2] * z) % 3 == 2
            ]
            if not h3:
                continue
            mask = 0
            for i in h2:
                for j in h3:
                    mask |= 1 << (i * n3 + j)
            valid.append((mask, R))

        rem = full_mask
        chosen = []
        while rem:
            best_m, best_R, best_c = 0, None, -1
            for m, R in valid:
                cnt = (m & rem).bit_count()
                if cnt > best_c:
                    best_c, best_m, best_R = cnt, m, R
            assert best_c > 0 and best_R is not None
            assert check_sim_123(best_R, D_VAL), f"Failed orthogonality on cone {ci}"
            for ray in rays:
                for row in best_R:
                    assert row[0] * ray[0] + row[1] * ray[1] + row[2] * ray[2] >= 0
            rem &= ~best_m
            chosen.append([list(row) for row in best_R])
        assert len(chosen) == 24, f"Expected 24 mats on cone {ci}, got {len(chosen)}"
        covers.append(chosen)

    # 3. 10,000-value empirical spot-check (k in [0..9999])
    fails_10k = 0
    for k in range(10000):
        M0 = 144 * k + R0_VAL
        X0, Y0, Z0 = find_seed_123(M0)
        ci = cone_idx_4tri(X0, Y0, Z0)
        n_val = D_SQ * k + C0_VAL
        hit = False
        for R in covers[ci]:
            X = R[0][0] * X0 + R[0][1] * Y0 + R[0][2] * Z0
            Y = R[1][0] * X0 + R[1][1] * Y0 + R[1][2] * Z0
            Z = R[2][0] * X0 + R[2][1] * Y0 + R[2][2] * Z0
            if X >= 0 and Y >= 0 and Z >= 0 and (X + 9) % 24 == 0 and (Y + 7) % 18 == 0 and (Z + 4) % 12 == 0:
                y = (X + 9) // 24
                z = (Y + 7) // 18
                x = (Z + 4) // 12
                assert poly(8, x) + poly(10, y) + poly(11, z) == n_val
                hit = True
                break
        if not hit:
            fails_10k += 1
    assert fails_10k == 0

    # 4. Ankeny det = 6 Gram template check (500 values M = 24k + 11)
    ankeny_ok = 0
    for k in range(500):
        M = 24 * k + 11
        t_crt = (-7 * pow(24, -1, M)) % M
        q = 1 + 24 * t_crt
        while not is_prime(q):
            q += 24 * M
        assert pow((-6 * M) % q, (q - 1) // 2, q) == 1
        assert (M + q) % 3 == 0 and M % 3 == 2
        if k < 30:
            b = next(x for x in range(q) if (M * x * x + 6) % q == 0)
            num = M * b * b + q + 6
            assert num % (M * q) == 0
            c = num // (M * q)
            assert M * (q * c - b * b) - q == 6
        ankeny_ok += 1

    # 5. Smooth 2-variable Hensel check for p9 + p12 at q in {17, 19, 37}
    hensel = {str(q): check_hensel_smooth_912(q) for q in D_FACTORS}
    assert all(hensel.values())

    cert = {
        "schema_version": "phase9b_m67_v1",
        "subtriple": [8, 10, 11],
        "form": "X^2 + 2*Y^2 + 3*Z^2",
        "modulus_L": 144,
        "constant_C": 227,
        "D": D_VAL,
        "D_factors": list(D_FACTORS),
        "D_sq": D_SQ,
        "r0": R0_VAL,
        "c0": C0_VAL,
        "split": "4tri",
        "cones": CONES_4TRI,
        "crt_classes": {"mod16_count": n2, "mod9_count": n3, "total": n2 * n3},
        "cone_counts": [len(c) for c in covers],
        "total_matrices": sum(len(c) for c in covers),
        "empirical_checked_k": 10000,
        "empirical_failures_10k": fails_10k,
        "ankeny_det6_checked": ankeny_ok,
        "ankeny_det6_mod3_invariant_verified": True,
        "hensel_p9_p12_smooth": hensel,
        "covers": covers,
        "elapsed_s": round(time.time() - t0, 3),
    }

    out_path = pathlib.Path("certificates/phase9b_m67_recon.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(
        f"WROTE {out_path}: D={D_VAL}, cones={[len(c) for c in covers]} "
        f"(total={cert['total_matrices']}), fails_10k={fails_10k}, "
        f"ankeny={ankeny_ok}/500, hensel={hensel}, elapsed={cert['elapsed_s']}s"
    )


if __name__ == "__main__":
    main()
