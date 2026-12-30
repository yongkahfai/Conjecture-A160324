"""Phase 10 certificate generator for OEIS A160324 Conjecture 2 at m = 4.

Computes and independently verifies:
1. Exact signed bijection (p5, p6, p8) <-> U^2 + 2W^2 + 3V^2 = 6N + 3
   (X = 6x - 1, Y = 4y - 1, W = 3w - 1, s in {+1, -1} chosen so 4 | X - sY,
    U = (X + 3sY)/4, V = (X - sY)/4).
2. Maximal-order reduced O(1, 2, 3) integer similarities composed to D = 125 = 5^3,
   yielding an exact 16tri nonnegative-octant partition ([8] * 16 = 128 matrices)
   covering all 96 effective non-radical CRT classes (U, V mod 12, W mod 3).
3. Exact 5,001-value real-seed empirical check (k in [0..5000]) for
   p5(x) + p6(y) + p8(w) = 15625 * k + 7812 (0 failures).
4. Unified mod-(24 * m0) Ankeny det = 6 check for all odd m0 in [3..999] (499/499).
5. Bijectivity of p7(z) modulo 5^2, 5^4, and 5^6 = 15,625.
6. Exact witness bounds on [1118..79239] (max_x, max_y, max_w < 256) and 8 exceptions < 1118.
"""

from __future__ import annotations

import json
import math
import pathlib
import time

D_VAL = 125
D_SQ = D_VAL * D_VAL  # 15625
C0_VAL = (D_SQ - 1) // 2  # 7812


def poly(k: int, x: int) -> int:
    return (k - 2) * (x * (x - 1) // 2) + x


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def legendre(a: int, p: int) -> int:
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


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


def check_sim_123(R, d: int) -> bool:
    wt = (1, 2, 3)
    for i in range(3):
        for j in range(3):
            val = sum(wt[k] * R[k][i] * R[k][j] for k in range(3))
            exp = d * d * wt[i] if i == j else 0
            if val != exp:
                return False
    return R[0][1] % 2 == 0 and R[2][1] % 2 == 0


def mat_mul(A, B):
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3))
        for i in range(3)
    )


def col_sign_flips(R):
    return [
        tuple((s0 * R[i][0], s1 * R[i][1], s2 * R[i][2]) for i in range(3))
        for s0 in (1, -1)
        for s1 in (1, -1)
        for s2 in (1, -1)
    ]


def row_sign_flips(R):
    return [
        tuple((s * R[i][0], s * R[i][1], s * R[i][2]) for i, s in enumerate((s0, s1, s2)))
        for s0 in (1, -1)
        for s1 in (1, -1)
        for s2 in (1, -1)
    ]


def canon_row(R):
    rows = []
    for row in R:
        nz = next((x for x in row if x != 0), 0)
        rows.append(tuple(-x for x in row) if nz < 0 else row)
    return tuple(rows)


def cone_ok_s(R, rays, sign_y: int) -> bool:
    for u, w, v in rays:
        up = R[0][0] * u + R[0][1] * w + R[0][2] * v
        wp = R[1][0] * u + R[1][1] * w + R[1][2] * v
        vp = R[2][0] * u + R[2][1] * w + R[2][2] * v
        if up + 3 * vp < 0 or sign_y * (up - vp) < 0 or wp < 0:
            return False
    return True


def is_target_s(u: int, w: int, v: int, sign_y: int) -> bool:
    return (u + 3 * v + 1) % 6 == 0 and (sign_y * (u - v) + 1) % 4 == 0 and (w + 1) % 3 == 0


def subdiv_4(cones):
    out = []
    for a, b, c in cones:
        ab = (a[0] + b[0], a[1] + b[1], a[2] + b[2])
        bc = (b[0] + c[0], b[1] + c[1], b[2] + c[2])
        ca = (c[0] + a[0], c[1] + a[1], c[2] + a[2])
        out.extend([(a, ab, ca), (b, bc, ab), (c, ca, bc), (ab, bc, ca)])
    return out


def greedy_cover(cone_mats, all_classes):
    idx = {c: i for i, c in enumerate(all_classes)}
    all_mask = (1 << len(all_classes)) - 1
    masks = []
    for entry, mset in cone_mats:
        mk = 0
        for c in mset:
            mk |= 1 << idx[c]
        if mk:
            masks.append((entry, mk))
    covered = 0
    chosen = []
    while covered != all_mask:
        best_gain = 0
        best = None
        for entry, mk in masks:
            gain = (mk & ~covered).bit_count()
            if gain > best_gain:
                best_gain = gain
                best = (entry, mk)
        if best is None or best_gain == 0:
            break
        chosen.append(best[0])
        covered |= best[1]
    missed = [all_classes[i] for i in range(len(all_classes)) if not ((covered >> i) & 1)]
    return chosen, missed


def find_seed_123_nonrad(M: int):
    for v in range(math.isqrt(M // 3) + 1):
        rem1 = M - 3 * v * v
        for w in range(math.isqrt(rem1 // 2) + 1):
            rem2 = rem1 - 2 * w * w
            u = math.isqrt(rem2)
            if u * u == rem2 and (u % 3 != 0 or w % 3 != 0):
                return u, w, v
    raise RuntimeError(f"No non-radical seed for M = {M}")


def ray_in_cone(u: int, w: int, v: int, rays) -> bool:
    r0, r1, r2 = rays

    def det3(c0, c1, c2):
        return (
            c0[0] * (c1[1] * c2[2] - c1[2] * c2[1])
            - c1[0] * (c0[1] * c2[2] - c0[2] * c2[1])
            + c2[0] * (c0[1] * c1[2] - c0[2] * c1[1])
        )

    D = det3(r0, r1, r2)
    assert D != 0
    s = 1 if D > 0 else -1
    return (
        s * det3((u, w, v), r1, r2) >= 0
        and s * det3(r0, (u, w, v), r2) >= 0
        and s * det3(r0, r1, (u, w, v)) >= 0
    )


def main() -> None:
    t0 = time.perf_counter()

    # 1. Exact signed bijection check
    for x in range(5):
        for y in range(5):
            for w in range(5):
                X, Y, W = 6 * x - 1, 4 * y - 1, 3 * w - 1
                s = 1 if (X - Y) % 4 == 0 else -1
                assert (X - s * Y) % 4 == 0 and (X + 3 * s * Y) % 4 == 0
                U = (X + 3 * s * Y) // 4
                V = (X - s * Y) // 4
                assert U * U + 2 * W * W + 3 * V * V == 6 * (poly(5, x) + poly(6, y) + poly(8, w)) + 3

    # 2. Effective non-radical CRT classes (U, V mod 12, W mod 3)
    classes_eff = [
        (u, w, v)
        for u in range(12)
        for w in range(3)
        for v in range(12)
        if (u * u + 2 * w * w + 3 * v * v) % 6 == 3 and (u % 3 != 0 or w % 3 != 0)
    ]
    assert len(classes_eff) == 96

    # 3. Primitive D = 5, 25, 125 O(1, 2, 3) similarities
    reps_5 = {}
    for w in range(0, 20):
        for p in range(-8, 9):
            rem1 = 350 - w * w - 6 * p * p
            if rem1 < 0:
                continue
            qmax = math.isqrt(rem1 // 3)
            for q in range(-qmax, qmax + 1):
                rem2 = rem1 - 3 * q * q
                smax = math.isqrt(rem2 // 2)
                for s in range(-smax, smax + 1):
                    d, R = cayley_123_reduced(w, p, q, s)
                    if d == 5:
                        assert check_sim_123(R, 5)
                        reps_5.setdefault(canon_row(R), R)
    step_5 = list({Rr for R in reps_5.values() for Rc in col_sign_flips(R) for Rr in row_sign_flips(Rc)})

    def build_next(prev, d_target: int):
        nxt = {}
        for A in prev.values():
            for B in step_5:
                AB = mat_mul(A, B)
                g = d_target
                for row in AB:
                    for val in row:
                        g = math.gcd(g, abs(val))
                if g == 1:
                    nxt.setdefault(canon_row(AB), AB)
        return nxt

    reps_25 = build_next(reps_5, 25)
    reps_125 = build_next(reps_25, 125)
    assert len(reps_5) == 6 and len(reps_25) == 30 and len(reps_125) == 150

    pool_125 = sorted({Rc for R in reps_125.values() for Rr in row_sign_flips(R) for Rc in col_sign_flips(Rr)})
    C0 = [((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    C4 = subdiv_4(C0)
    C16 = subdiv_4(C4)
    assert len(C16) == 16

    cones_json = []
    covers_125 = []
    for rays in C16:
        cmats = []
        for R in pool_125:
            for sign_y in (1, -1):
                if cone_ok_s(R, rays, sign_y):
                    mset = [
                        c
                        for c in classes_eff
                        if is_target_s(
                            (R[0][0] * c[0] + R[0][1] * c[1] + R[0][2] * c[2]) % 12,
                            (R[1][0] * c[0] + R[1][1] * c[1] + R[1][2] * c[2]) % 3,
                            (R[2][0] * c[0] + R[2][1] * c[1] + R[2][2] * c[2]) % 12,
                            sign_y,
                        )
                    ]
                    if mset:
                        cmats.append(((R, sign_y), mset))
        chosen, missed = greedy_cover(cmats, classes_eff)
        assert not missed
        for R, sign_y in chosen:
            assert check_sim_123(R, D_VAL)
        covers_125.append((rays, chosen))
        cones_json.append(
            {
                "rays": [list(r) for r in rays],
                "matrices": [{"R": [list(row) for row in R], "sign_y": sign_y} for R, sign_y in chosen],
            }
        )

    # 4. Real-seed empirical verification (k in [0..5000])
    for k in range(5001):
        M0 = 6 * k + 3
        u0, w0, v0 = find_seed_123_nonrad(M0)
        matched = False
        for rays, chosen in covers_125:
            if ray_in_cone(u0, w0, v0, rays):
                for R, sign_y in chosen:
                    up = R[0][0] * u0 + R[0][1] * w0 + R[0][2] * v0
                    wp = R[1][0] * u0 + R[1][1] * w0 + R[1][2] * v0
                    vp = R[2][0] * u0 + R[2][1] * w0 + R[2][2] * v0
                    if (
                        up + 3 * vp >= 0
                        and sign_y * (up - vp) >= 0
                        and wp >= 0
                        and is_target_s(up, wp, vp, sign_y)
                    ):
                        x = (up + 3 * vp + 1) // 6
                        y = (sign_y * (up - vp) + 1) // 4
                        w = (wp + 1) // 3
                        assert poly(5, x) + poly(6, y) + poly(8, w) == D_SQ * k + C0_VAL
                        matched = True
                        break
                if matched:
                    break
        assert matched, f"Real-seed failure at k={k}"

    # 5. Unified mod-(24 * m0) Ankeny det = 6 check for all odd m0 in [3..999]
    ank_ok = 0
    for m0 in range(3, 1000, 2):
        r8 = 1 if (m0 % 8 in (1, 3)) else 5
        p = None
        for cand in range(r8, 2_000_000, 8):
            if cand > 3 * m0 and cand % (3 * m0) == 3 * m0 - 2 and is_prime(cand):
                p = cand
                break
        assert p is not None and p % 4 == 1 and p % 3 == 1
        assert legendre(-2 * m0, p) == 1
        inv_m0 = pow(m0 % p, p - 2, p)
        b_p = next(t for t in range(p) if (t * t) % p == (-2 * inv_m0) % p)
        b = next(b_p + k * p for k in range(3) if (b_p + k * p) % 3 == 0)
        assert (m0 * b * b + p + 2) % (3 * m0 * p) == 0
        c = (m0 * b * b + p + 2) // (3 * m0 * p)
        assert 3 * m0 * (3 * p * c - b * b) - 3 * p == 6
        ank_ok += 1

    # 6. p7(z) bijection check mod 5^2, 5^4, 5^6
    p7_bij = {}
    for exp in (2, 4, 6):
        mod = 5**exp
        p7_bij[f"5^{exp}"] = len({poly(7, z) % mod for z in range(mod)}) == mod
        assert p7_bij[f"5^{exp}"]

    # 7. Witness bounds on [1118..79239] and exceptions in [0..1117]
    LO, HI = 1118, 79239
    p5 = [poly(5, x) for x in range(256)]
    p6 = [poly(6, y) for y in range(256)]
    p8 = [poly(8, w) for w in range(32)]
    wit = [None] * (HI + 1)
    for w in range(32):
        vw = p8[w]
        if vw > HI:
            break
        for y in range(256):
            vy = vw + p6[y]
            if vy > HI:
                break
            for x in range(256):
                s = vy + p5[x]
                if s > HI:
                    break
                if wit[s] is None:
                    wit[s] = (x, y, w)
    assert all(wit[n] is not None for n in range(LO, HI + 1))
    exc_small = [n for n in range(LO) if wit[n] is None]
    assert exc_small == [4, 25, 82, 95, 130, 164, 206, 1117]
    for e in exc_small:
        assert wit[e - 1] is not None

    cert = {
        "phase": "Phase 10 (v9.0)",
        "subtriple": [5, 6, 8],
        "free_var": 7,
        "form": "U^2 + 2*W^2 + 3*V^2 = 6*N + 3",
        "d": D_VAL,
        "d_sq": D_SQ,
        "c0": C0_VAL,
        "threshold_n": poly(7, D_SQ - 1) + C0_VAL,
        "split": "16tri",
        "num_cones": len(cones_json),
        "eff_classes": len(classes_eff),
        "per_cone_counts": [len(c["matrices"]) for c in cones_json],
        "total_matrices": sum(len(c["matrices"]) for c in cones_json),
        "primitive_rep_counts": {"d5": len(reps_5), "d25": len(reps_25), "d125": len(reps_125)},
        "real_seed_check": {"checked": 5001, "failures": 0},
        "ankeny_3m0_check": {"checked": ank_ok, "failures": 0},
        "poly7_bijection": p7_bij,
        "witness_bounds": {
            "lo": LO,
            "hi": HI,
            "count": HI - LO + 1,
            "max_x": max(wit[n][0] for n in range(LO, HI + 1)),
            "max_y": max(wit[n][1] for n in range(LO, HI + 1)),
            "max_w": max(wit[n][2] for n in range(LO, HI + 1)),
            "small_exceptions": exc_small,
        },
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "cones": cones_json,
    }

    out = pathlib.Path(__file__).resolve().parent.parent / "certificates" / "phase10_m4_c2_recon.json"
    out.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        f"WROTE {out.name}: {out.stat().st_size} B, "
        f"mats={cert['total_matrices']}, counts={cert['per_cone_counts']}, "
        f"elapsed={cert['elapsed_s']}s"
    )


if __name__ == "__main__":
    main()
