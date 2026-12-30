"""Exact Python integer verifier and pytest suite for OEIS A160324 Conjecture 4 certificates.

Checks every witness [m, n, x1, x2, x3, r] in certificates/*.json against the exact
upstream Lean 4 definition in FormalConjectures/OEIS/160324.lean:

    def polygonalNumber (k x : Nat) : Nat :=
      (k - 2) * (x * (x - 1) / 2) + x

    conjecture4:
      2 < m, 0 <= r <= m - 3,
      n = polygonalNumber (m + 1) x1
        + polygonalNumber (m + 2) x2
        + polygonalNumber (m + 3) x3
        + r
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

import pytest


CERT_DIR = Path(__file__).resolve().parent.parent / "certificates"


def polygonal_number(k: int, x: int) -> int:
    """Exact arbitrary-precision integer polygonal number (matches Lean 4 Nat formula)."""
    assert k >= 2, f"k must be >= 2, got {k}"
    assert x >= 0, f"x must be >= 0, got {x}"
    # Exact check that x * (x - 1) is even
    prod = x * (x - 1)
    assert prod % 2 == 0
    return (k - 2) * (prod // 2) + x


def verify_witness(w: List[int]) -> None:
    assert len(w) == 6, f"Expected [m, n, x1, x2, x3, r], got {w}"
    m, n, x1, x2, x3, r = w
    for val in w:
        assert isinstance(val, int) and not isinstance(val, bool), f"Non-int in witness {w}"
    assert m > 2, f"Expected m > 2, got m={m}"
    assert n >= 0 and x1 >= 0 and x2 >= 0 and x3 >= 0 and r >= 0, f"Negative entry in {w}"
    assert r <= m - 3, f"Remainder r={r} exceeds m-3={m - 3} in {w}"
    lhs = (
        polygonal_number(m + 1, x1)
        + polygonal_number(m + 2, x2)
        + polygonal_number(m + 3, x3)
        + r
    )
    assert lhs == n, f"Mismatch for {w}: computed {lhs} != {n}"


def _load_certificate_files() -> List[Path]:
    if not CERT_DIR.exists():
        return []
    return sorted(CERT_DIR.glob("*witnesses*.json"))


@pytest.mark.parametrize("cert_path", _load_certificate_files(), ids=lambda p: p.name)
def test_certificate_witnesses_and_coverage(cert_path: Path) -> None:
    data: Dict[str, Any] = json.loads(cert_path.read_text(encoding="utf-8"))
    assert data.get("problem") == "OeisA160324.conjecture4"
    assert data.get("counterexamples", []) == [], f"Counterexamples recorded in {cert_path}"

    witnesses: List[List[int]] = data["witnesses"]
    assert len(witnesses) > 0, f"No witnesses in {cert_path}"

    seen: Set[Tuple[int, int]] = set()
    for w in witnesses:
        verify_witness(w)
        seen.add((w[0], w[1]))

    for rng in data.get("certified_ranges", []):
        m = rng["m"]
        n_min = rng["n_min"]
        n_max = rng["n_max"]
        missing = [n for n in range(n_min, n_max + 1) if (m, n) not in seen]
        assert not missing, f"Missing coverage for m={m}: {missing[:10]}"


def test_at_least_one_certificate_exists() -> None:
    assert _load_certificate_files(), f"No witness JSON certificates found in {CERT_DIR}"


def test_window_coverage_summary_schema() -> None:
    summary_path = CERT_DIR / "window_coverage_summary.json"
    if not summary_path.exists():
        pytest.skip("window_coverage_summary.json not generated yet")
    data: Dict[str, Any] = json.loads(summary_path.read_text(encoding="utf-8"))
    assert data.get("problem") == "OeisA160324.conjecture4"
    results = data.get("results", [])
    assert len(results) > 0
    for row in results:
        assert row["m"] >= 3
        assert row["counterexample"] == -1, f"Counterexample reported: {row}"
        assert row["min_representations"] >= 1


def test_superquadratic_recon_schema() -> None:
    recon_path = CERT_DIR / "colab_superquadratic_recon.json"
    if not recon_path.exists():
        pytest.skip("colab_superquadratic_recon.json not generated yet")
    data: Dict[str, Any] = json.loads(recon_path.read_text(encoding="utf-8"))
    assert data.get("problem") == "OeisA160324.conjecture4_phase3_recon"
    check = data.get("six_perm_criterion_check", {})
    assert check.get("checked_triples", 0) > 1000
    assert check.get("violations") == 0
    results = data.get("results", [])
    assert len(results) >= 10
    for row in results:
        m = row["m"]
        assert row["q_single_6perm"] >= row["q_single_4perm"]
        assert row["gap_adv_mod3"] > m * (m + 1)
        assert row["multi_layer_fully_covered"] is True
    for diag in data.get("isolated_gap_diagnostics", []):
        for w in diag.get("covered_in_full_conjecture_by", []):
            verify_witness(w)


def _check_rotation_cover(
    matrices: List[List[List[int]]],
    d: int,
    rays: List[List[int]],
) -> None:
    d2 = d * d
    valid_res = [
        (a, b, c)
        for a in range(12)
        for b in range(12)
        for c in range(12)
        if (a * a + b * b + c * c) % 12 == 2
    ]
    assert len(valid_res) == 288
    covered: Set[Tuple[int, int, int]] = set()
    for R in matrices:
        assert len(R) == 3 and all(len(row) == 3 for row in R)
        # Check R^T R = d^2 I_3
        for j in range(3):
            for k in range(3):
                dot = sum(R[i][j] * R[i][k] for i in range(3))
                assert dot == (d2 if j == k else 0), f"Orthogonality failed for d={d}: {R}"
        # Check rays map to nonnegative octant
        for rx, ry, rz in rays:
            s = R[0][0] * rx + R[0][1] * ry + R[0][2] * rz
            t = R[1][0] * rx + R[1][1] * ry + R[1][2] * rz
            u = R[2][0] * rx + R[2][1] * ry + R[2][2] * rz
            assert s - t >= 0 and s + t - 2 * u >= 0 and s + t + u >= 0, (
                f"Ray {(rx, ry, rz)} left cone under {R}"
            )
        # Accumulate mod-12 coverage
        for a, b, c in valid_res:
            s = R[0][0] * a + R[0][1] * b + R[0][2] * c
            t = R[1][0] * a + R[1][1] * b + R[1][2] * c
            u = R[2][0] * a + R[2][1] * b + R[2][2] * c
            if (s - t + 1) % 6 == 0 and (s + t - 2 * u + 3) % 12 == 0 and (s + t + u) % 6 == 0:
                covered.add((a, b, c))
    assert len(covered) == 288, f"Incomplete mod-12 cover for d={d}: {len(covered)}/288"


def test_phase4_sqdiv_recon_schema() -> None:
    recon_path = CERT_DIR / "colab_phase4_sqdiv_recon.json"
    if not recon_path.exists():
        pytest.skip("colab_phase4_sqdiv_recon.json not generated yet")
    data: Dict[str, Any] = json.loads(recon_path.read_text(encoding="utf-8"))
    assert data.get("problem") == "OeisA160324.phase4_square_divisors_recon"

    p1 = data["probe1_m3_sphere_and_rotations"]
    assert p1["n_max"] == 100_000
    assert p1["bijection_failures"] == 0
    assert p1["m3_zero_rem_missing_count"] == 0
    assert 0 < p1["elapsed_sec"] <= data["total_elapsed_sec"] + 1.0
    c49 = p1["cover_d49"]
    assert c49["empirical_failures"] == 0
    assert c49["covered_mod12"] == 288
    _check_rotation_cover(c49["matrices"], 49, c49["rays"])

    c35 = p1["cover_d35"]
    assert c35["empirical_failures"] == 0
    assert c35["covered_mod12_a"] == 288 and c35["covered_mod12_b"] == 288
    _check_rotation_cover(c35["matrices_a"], 35, c35["rays_a"])
    _check_rotation_cover(c35["matrices_b"], 35, c35["rays_b"])

    p2 = data["probe2_forced_square_divisors"]
    assert p2["checked_m_d_pairs"] > 0
    assert p2["failures"] == 0

    p3 = data["probe3_buffer_squaring_tower"]
    ov_by_t = {row["t"]: row for row in p3["overlap_by_t"]}
    assert ov_by_t[2]["max_fail_Q"] == 2
    assert p3["quintic_all_m_ge_40_pass"] is True
    for row in p3["tower_invariant_checks"]:
        assert row["invariant_pass"] is True


def test_phase5_multilayer_recon_schema() -> None:
    from fractions import Fraction
    import itertools
    import math

    recon_path = CERT_DIR / "colab_phase5_multilayer_recon.json"
    if not recon_path.exists():
        pytest.skip("colab_phase5_multilayer_recon.json not generated yet")
    data: Dict[str, Any] = json.loads(recon_path.read_text(encoding="utf-8"))
    assert data.get("problem") == "OeisA160324.phase5_multilayer_recon"

    p1 = data["probe1_multilayer_and_r3"]
    assert p1["m_range"] == [3, 120]
    assert p1["r3_balancing"]["strict_failures_mod01"] == 0
    assert p1["r3_balancing"]["checked_triples_q_3_360_mod01"] >= 1000
    assert p1["multi_layer_union"]["gaps_under_1p5_m2"] == []
    assert p1["multi_layer_union"]["gaps_under_2_m2"] == []
    for k, v in p1["unconditional_m_add_K_check"].items():
        assert v["all_m_5_120_pass"] is True, f"Failed {k}: {v}"
    for row in p1["tight_union_check"]:
        assert row["passes_m_mul_m"] is True and row["passes_1p5_m2"] is True
    for row in p1["conjecture2_sharpening"]["tower_4m_m8_checks"]:
        assert row["ok_base_4m_m8"] is True and row["ok_step_9_8"] is True

    p2 = data["probe2_conjecture1_density_boost"]
    assert p2["base_moduli"] == [49, 35]
    selected = p2["selected_moduli"]
    assert 3 <= len(selected) <= 4
    union_moduli = p2["union_moduli"]
    assert union_moduli == [49, 35] + selected

    # Independently recompute exact inclusion-exclusion density
    dens = Fraction(0, 1)
    for r in range(1, len(union_moduli) + 1):
        sign = 1 if r % 2 == 1 else -1
        for combo in itertools.combinations(union_moduli, r):
            L = 1
            for d in combo:
                L = math.lcm(L, d)
            dens += Fraction(sign, L * L)
    assert dens.numerator == p2["union_density_num"]
    assert dens.denominator == p2["union_density_den"]
    assert dens > Fraction(1, 400), f"Density {float(dens):.6f} <= 0.25%"

    # Independently verify every selected rotation cover
    assert len(p2["selected_covers"]) == len(selected)
    for entry in p2["selected_covers"]:
        d = entry["d"]
        assert d * d == 6 * entry["r"] + 1
        assert p2["empirical_failures_by_d"][str(d)] == 0
        for rl, cov in zip(entry["rays"], entry["covers"]):
            assert len(cov) <= 25
            _check_rotation_cover(cov, d, rl)


def _check_mat_quad(R: list[list[int]], ds: tuple[int, int, int], scale: int) -> bool:
    for i in range(3):
        for j in range(3):
            lhs = sum(ds[k] * R[k][i] * R[k][j] for k in range(3))
            rhs = (scale * scale * ds[i]) if i == j else 0
            if lhs != rhs:
                return False
    return True


def _eval_a_exact(n: int) -> int:
    import math
    b = math.isqrt(n) + 2
    cnt = 0
    for y in range(b):
        p5 = polygonal_number(5, y)
        if p5 > n:
            break
        for z in range(b):
            rem = n - p5 - polygonal_number(6, z)
            if rem < 0:
                break
            x = math.isqrt(rem)
            if x * x == rem and x < b:
                cnt += 1
    return cnt


def test_phase6_recon_schema() -> None:
    cert = CERT_DIR / "colab_phase6_recon.json"
    assert cert.exists(), f"Missing {cert}"
    data = json.loads(cert.read_text(encoding="utf-8"))
    assert data["problem"] == "OeisA160324.phase6_ellipsoid_cauchy_recon"
    assert data["total_elapsed_sec"] > 0

    # Probe 1: 291-node universal Cauchy small-n chain + large-n check
    p1 = data["probe1_cauchy_polygonal"]
    assert p1["small_m_failures"] == 0
    assert p1["large_failures"] == 0
    assert p1["large_checked"] == 290551
    chain = p1["chain"]
    assert len(chain) == p1["chain_length"] == 291
    assert chain[0][0] == 0 and chain[0][1] == 0
    assert chain[-1][0] == 145
    tri = lambda x: x * (x - 1) // 2
    for i, (a, s, xs) in enumerate(chain):
        assert len(xs) == 4
        assert sum(tri(x) for x in xs) == a
        assert sum(xs) == s
        if i > 0:
            pa, ps, _ = chain[i - 1]
            assert (a == pa and ps < s <= ps + 2) or (a == pa + 1 and s <= ps - 1)

    # Probe 2: m = 4 Clifford/Cayley automorphs + m = 5 orthogonal sphere bijection
    p2 = data["probe2_ellipsoid_and_m5"]
    for entry in p2["m4_primitive_scales"]:
        assert _check_mat_quad(entry["R"], (5, 15, 3), entry["d"])
    assert p2["m4_best_lift"]["exact_check"] is True
    assert _check_mat_quad(p2["m4_best_lift"]["R"], (5, 15, 3), p2["m4_best_lift"]["d"])
    assert p2["m4_universal_lift"]["exact_check"] is True
    assert _check_mat_quad(p2["m4_universal_lift"]["R"], (5, 15, 3), p2["m4_universal_lift"]["d"])
    assert p2["m5_sphere_bijection"]["failures"] == 0
    assert p2["m5_sphere_bijection"]["checks"] > 1_500_000
    assert p2["m5_euler_lift"] is not None
    assert _check_mat_quad(p2["m5_euler_lift"]["R"], (1, 1, 1), p2["m5_euler_lift"]["d"])

    # Probe 3: exact Conjecture 3 witnesses (k = 1..30)
    p3 = data["probe3_c3_and_c5"]
    c3 = p3["conjecture3_1_30"]
    assert len(c3) == 30
    for k, n in c3:
        assert _eval_a_exact(n) == k, f"a({n}) != {k}"


def test_phase7c_m4_recon_schema() -> None:
    cert = CERT_DIR / "colab_phase7c_m4_probe.json"
    assert cert.exists(), f"Missing {cert}"
    data = json.loads(cert.read_text(encoding="utf-8"))
    assert data["problem"] == "OeisA160324.phase7c_m4_regular2510_probe"
    fc = data["full_o2510_first_full_cover"]
    D = fc["delta"]
    M0 = fc["M0"]
    c = fc["c"]
    assert D == 1309 and M0 == 47 and c == 671113
    assert M0 * D * D == 120 * c + 47
    assert fc["split"] == "8tri"
    assert fc["counts"] == [20, 17, 18, 18, 17, 16, 18, 16]
    assert sum(fc["counts"]) == fc["total_mats"] == 140
    assert fc["empirical_failures_10k"] == 0
    c4 = [
        (x, y, z)
        for x in range(4)
        for y in range(4)
        for z in range(4)
        if (2 * x * x + 5 * y * y + 10 * z * z) % 4 == 3
    ]
    c3 = [
        (x, y, z)
        for x in range(3)
        for y in range(3)
        for z in range(3)
        if (2 * x * x + 5 * y * y + 10 * z * z) % 3 == 2
    ]
    c5 = [1, 4]
    assert len(c4) * len(c3) * len(c5) == 384
    for rays, mats in zip(fc["rays"], fc["covers"]):
        for R in mats:
            assert _check_mat_quad(R, (2, 5, 10), D)
            assert R[0][1] % 5 == 0 and R[0][2] % 5 == 0
            for rx, ry, rz in rays:
                xp = R[0][0] * rx + R[0][1] * ry + R[0][2] * rz
                yp = R[1][0] * rx + R[1][1] * ry + R[1][2] * rz
                zp = R[2][0] * rx + R[2][1] * ry + R[2][2] * rz
                assert yp >= 0 and xp + zp >= 0 and xp - 5 * zp >= 0
        cov = set()
        for R in mats:
            ok4 = [
                i
                for i, (x, y, z) in enumerate(c4)
                if (R[1][0] * x + R[1][1] * y + R[1][2] * z) % 2 == 1
                and ((R[0][0] * x + R[0][1] * y + R[0][2] * z) + (R[2][0] * x + R[2][1] * y + R[2][2] * z) + 3) % 4 == 0
            ]
            ok3 = [
                j
                for j, (x, y, z) in enumerate(c3)
                if (R[1][0] * x + R[1][1] * y + R[1][2] * z + 1) % 3 == 0
                and ((R[0][0] * x + R[0][1] * y + R[0][2] * z) + (R[2][0] * x + R[2][1] * y + R[2][2] * z)) % 3 == 0
            ]
            ok5 = [k for k, x0 in enumerate(c5) if (R[0][0] * x0) % 5 == 1]
            for i in ok4:
                for j in ok3:
                    for k in ok5:
                        cov.add((i, j, k))
        assert len(cov) == 384


def test_phase8_split_walk_5713_certificate() -> None:
    import math

    cert = CERT_DIR / "phase8_split_walk_5713.json"
    assert cert.exists(), f"Missing {cert}"
    data = json.loads(cert.read_text(encoding="utf-8"))
    assert data["problem"] == "OeisA160324.phase8_split_walk_5_7_13"
    assert data["primes"] == [5, 7, 13]
    assert data["density_num"] == 36 and data["density_den"] == 455
    assert data["total_states_closed"] == 38220
    assert data["total_states_possible"] == 38220

    # Dirichlet witness r0 = 73 mod 2730
    dw = data["dirichlet_witness"]
    r0, mod = dw["r0"], dw["modulus"]
    assert r0 == 73 and mod == 2730
    assert math.gcd(r0, mod) == 1
    assert r0 % 6 == 1 and r0 % 5 in (2, 3) and r0 % 7 in (3, 5, 6) and r0 % 13 in (2, 5, 6, 7, 8, 11)
    assert len(data["qual_mod_455"]) == 36
    assert (r0 % 455) in data["qual_mod_455"]

    # W_4 stats and empirical 10k-prime check
    w4 = data["w4_stats"]
    assert w4["states_covered"] == 391
    assert w4["total_states"] == 420
    assert w4["total_slots"] == 1564
    assert len(data["w4_slots"]) == 391
    emp = data["empirical_10k_primes"]
    assert emp["checked"] == 10000 and emp["failures"] == 0

    # Orthogonality of O_3(Z) and all 32 split-prime operators
    o3z = data["o3z"]
    assert len(o3z) == 48
    for M in o3z:
        assert _check_mat_quad(M, (1, 1, 1), 1)
    for pname, p, expected_len in (("ops3", 3, 4), ("ops5", 5, 6), ("ops7", 7, 8), ("ops13", 13, 14)):
        ops = data[pname]
        assert len(ops) == expected_len
        for op in ops:
            assert _check_mat_quad(op["mat"], (1, 1, 1), p)

    # Layer counts
    assert len(data["layer2_hops"]) == 7
    assert sum(len(h["entries"]) for h in data["layer2_hops"]) == 18
    assert len(data["layer3_dec"]) == 993
    assert len(data["layer3_farkas"]) == 7
    assert len(data["layer3_final"]) == 1


def test_phase9b_m67_recon_schema() -> None:
    cert = CERT_DIR / "phase9b_m67_recon.json"
    assert cert.exists(), f"Missing {cert}"
    data = json.loads(cert.read_text(encoding="utf-8"))
    assert data["schema_version"] == "phase9b_m67_v1"
    assert data["subtriple"] == [8, 10, 11]
    assert data["D"] == 11951
    assert data["D_factors"] == [17, 19, 37]
    assert data["D_sq"] == 142826401
    assert data["r0"] == 83 and data["c0"] == 82323549
    assert data["D_sq"] * data["r0"] == 144 * data["c0"] + 227
    assert data["split"] == "4tri"
    assert data["cone_counts"] == [24, 24, 24, 24]
    assert data["total_matrices"] == 96
    assert data["empirical_checked_k"] == 10000
    assert data["empirical_failures_10k"] == 0
    assert data["ankeny_det6_checked"] == 500
    assert data["ankeny_det6_mod3_invariant_verified"] is True
    assert data["hensel_p9_p12_smooth"] == {"17": True, "19": True, "37": True}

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

    cones = data["cones"]
    covers = data["covers"]
    assert len(cones) == 4 and len(covers) == 4
    for rays, cov in zip(cones, covers):
        assert len(cov) == 24
        covered = set()
        for R in cov:
            assert _check_mat_quad(R, (1, 2, 3), 11951)
            assert R[0][1] % 2 == 0 and R[2][1] % 2 == 0
            assert R[0][1] % 3 == 0 and R[0][2] % 3 == 0
            assert R[1][0] % 3 == 0 and R[1][2] % 3 == 0
            for ray in rays:
                for row in R:
                    assert row[0] * ray[0] + row[1] * ray[1] + row[2] * ray[2] >= 0
            h2 = [
                i
                for i, (x, y, z) in enumerate(c2)
                if (R[0][0] * x + R[0][1] * y + R[0][2] * z) % 8 == 7
                and (R[1][0] * x + R[1][1] * y + R[1][2] * z) % 2 == 1
                and (R[2][0] * x + R[2][1] * y + R[2][2] * z) % 4 == 0
            ]
            h3 = [
                j
                for j, (x, y, z) in enumerate(c3)
                if (R[0][0] * x + R[0][1] * y + R[0][2] * z) % 3 == 0
                and (R[1][0] * x + R[1][1] * y + R[1][2] * z) % 9 == 2
                and (R[2][0] * x + R[2][1] * y + R[2][2] * z) % 3 == 2
            ]
            for i in h2:
                for j in h3:
                    covered.add((i, j))
        assert len(covered) == 288


def test_phase10_m4_c2_recon_schema() -> None:
    cert = CERT_DIR / "phase10_m4_c2_recon.json"
    assert cert.exists(), f"Missing {cert}"
    data = json.loads(cert.read_text(encoding="utf-8"))
    assert data["subtriple"] == [5, 6, 8] and data["free_var"] == 7
    assert data["d"] == 125 and data["d_sq"] == 15625 and data["c0"] == 7812
    assert data["threshold_n"] == 610257816
    assert data["split"] == "16tri" and data["num_cones"] == 16
    assert data["eff_classes"] == 96
    assert data["per_cone_counts"] == [8] * 16 and data["total_matrices"] == 128
    assert data["real_seed_check"] == {"checked": 5001, "failures": 0}
    assert data["ankeny_3m0_check"] == {"checked": 499, "failures": 0}
    assert data["poly7_bijection"] == {"5^2": True, "5^4": True, "5^6": True}
    wb = data["witness_bounds"]
    assert wb["lo"] == 1118 and wb["hi"] == 79239 and wb["count"] == 78122
    assert wb["max_x"] < 256 and wb["max_y"] < 256 and wb["max_w"] < 32
    assert wb["small_exceptions"] == [4, 25, 82, 95, 130, 164, 206, 1117]

    classes_eff = [
        (u, w, v)
        for u in range(12)
        for w in range(3)
        for v in range(12)
        if (u * u + 2 * w * w + 3 * v * v) % 6 == 3 and (u % 3 != 0 or w % 3 != 0)
    ]
    assert len(classes_eff) == 96

    cones = data["cones"]
    assert len(cones) == 16
    for cone in cones:
        rays = cone["rays"]
        mats = cone["matrices"]
        assert len(rays) == 3 and len(mats) == 8
        covered = set()
        for entry in mats:
            R = entry["R"]
            sy = entry["sign_y"]
            assert sy in (1, -1)
            assert _check_mat_quad(R, (1, 2, 3), 125)
            assert R[0][1] % 2 == 0 and R[2][1] % 2 == 0
            for u, w, v in rays:
                up = R[0][0] * u + R[0][1] * w + R[0][2] * v
                wp = R[1][0] * u + R[1][1] * w + R[1][2] * v
                vp = R[2][0] * u + R[2][1] * w + R[2][2] * v
                assert up + 3 * vp >= 0 and sy * (up - vp) >= 0 and wp >= 0
            for i, (u, w, v) in enumerate(classes_eff):
                up = R[0][0] * u + R[0][1] * w + R[0][2] * v
                wp = R[1][0] * u + R[1][1] * w + R[1][2] * v
                vp = R[2][0] * u + R[2][1] * w + R[2][2] * v
                if (up + 3 * vp + 1) % 6 == 0 and (sy * (up - vp) + 1) % 4 == 0 and (wp + 1) % 3 == 0:
                    covered.add(i)
        assert len(covered) == 96


def test_phase11_split_walk_513_certificate() -> None:
    from fractions import Fraction
    import math

    cert = CERT_DIR / "phase11_split_walk_513.json"
    assert cert.exists(), f"Missing {cert}"
    data = json.loads(cert.read_text(encoding="utf-8"))
    assert data["problem"] == "OeisA160324.phase11_split_walk_5_13_killers_7_29_37_41"
    assert data["base_primes"] == [5, 13]
    assert data["killer_primes"] == [7, 29, 37, 41]
    assert data["crt_modulus"] == 20016815
    assert data["nat_density_num"] == 37452 and data["nat_density_den"] == 219965
    assert Fraction(37452, 219965) > Fraction(17, 100)
    assert data["prime_density_num"] == 15 and data["prime_density_den"] == 64

    # Verify exact CRT densities independently from split_residues
    sr = {int(k): set(v) for k, v in data["split_residues"].items()}
    for p in (5, 13, 7, 29, 37, 41):
        assert len(sr[p]) == (p - 1) // 2
        for r in sr[p]:
            assert 1 <= r < p and pow(-2 * r, (p - 1) // 2, p) == 1
    nat_num = len(sr[5]) * len(sr[13]) * (
        math.prod(p for p in (7, 29, 37, 41)) - math.prod(p - len(sr[p]) for p in (7, 29, 37, 41))
    )
    cop_num = len(sr[5]) * len(sr[13]) * (
        math.prod(p - 1 for p in (7, 29, 37, 41)) - math.prod(p - 1 - len(sr[p]) for p in (7, 29, 37, 41))
    )
    phi = math.prod(p - 1 for p in (5, 13, 7, 29, 37, 41))
    assert Fraction(nat_num, 20016815) == Fraction(37452, 219965)
    assert Fraction(cop_num, phi) == Fraction(15, 64)

    w4 = data["w4_stats"]
    assert w4["states_covered"] == 1270 and w4["total_states"] == 1365
    assert w4["total_slots"] == 5080 and w4["num_shards"] == 13
    assert data["w_star_size"] == 1351
    assert data["hop_sizes"] == [40, 25, 10, 6]
    assert len(data["b14"]) == 14

    expected_counts = {
        7: (8, 28, 392, 392, 0, 0, 0, 0),
        29: (30, 435, 6090, 6075, 4, 3, 3, 5),
        37: (38, 703, 9842, 9836, 2, 4, 0, 0),
        41: (42, 861, 12054, 12050, 1, 3, 0, 0),
    }
    for p, (n_ops, n_st, tot, dec, f2, f3, fr3, it1) in expected_counts.items():
        kc = data["killers"][str(p)]
        assert (kc["num_ops"], kc["num_states"], kc["total_triples"], kc["decoupled"]) == (n_ops, n_st, tot, dec)
        assert (kc["f2"], kc["f3"], kc["fr3"], kc["it1"], kc["surviving"]) == (f2, f3, fr3, it1, 0)
        assert len(kc["ops_mats"]) == n_ops
        for M in kc["ops_mats"]:
            assert _check_mat_quad(M, (1, 1, 1), p)

    emp = data["empirical_10k_primes"]
    assert emp["checked"] == 10000 and emp["failures"] == 0





