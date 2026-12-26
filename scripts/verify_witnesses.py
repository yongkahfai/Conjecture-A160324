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
