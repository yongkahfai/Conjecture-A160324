# OEIS A160324 Conjectures 1–5 & Fermat–Cauchy Polygonal Number Theorem — Lean 4 Formalization (`v5.0`)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)

Formal Lean 4 proofs, **two standalone Mathlib4 PR candidates**, GitHub Actions CI, and Google Colab verification certificates for **OEIS A160324** (Zhi-Wei Sun, 2009), matching the upstream statements in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/OEIS/160324.lean`, **all 5 conjectures `conjecture1`–`conjecture5` addressed**), plus a from-scratch proof of the **complete Legendre Three-Square Theorem** and the **full Fermat–Cauchy Polygonal Number Theorem** (`∀ k ≥ 3, ∀ n : ℕ`):

```lean
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

theorem cauchy_polygonal_number_theorem (k n : ℕ) (hk : 3 ≤ k) :
    ∃ x : Fin k → ℕ, n = ∑ i : Fin k, polygonalNumber k (x i)
```

## Documentation & Archival White Paper (`v5.0`)

- **Self-Contained Bilingual Monograph (English + 简体中文, Phases 1–6):**
  - PDF: [`docs/WHITEPAPER_A160324_BILINGUAL.pdf`](docs/WHITEPAPER_A160324_BILINGUAL.pdf)
  - Markdown: [`docs/WHITEPAPER_A160324_BILINGUAL.md`](docs/WHITEPAPER_A160324_BILINGUAL.md)
  - XeLaTeX source: [`docs/WHITEPAPER_A160324_BILINGUAL.tex`](docs/WHITEPAPER_A160324_BILINGUAL.tex)
- **Verification Walkthrough:** [`WALKTHROUGH.md`](WALKTHROUGH.md)
- **Standalone Mathlib4 PR Candidates (outside `lakefile.toml`, `-DwarningAsError=true`):**
  - [`artifacts/SumThreeSquares_MathlibPR.lean`](artifacts/SumThreeSquares_MathlibPR.lean) (`1,564` lines — complete Legendre three-square theorem + Gauss's Eureka theorem)
  - [`artifacts/CauchyPolygonal_MathlibPR.lean`](artifacts/CauchyPolygonal_MathlibPR.lean) (`2,258` lines — complete Legendre + Gauss's Eureka + full Fermat–Cauchy Polygonal Number Theorem)

## Headline Verified Results (`103` Audited Theorems, `8,532` Lines Exact LF/`wc -l`)

All 9 proof modules compile with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, default `maxHeartbeats`, and standard axioms `[propext, Classical.choice, Quot.sound]` (or strict subsets) only:

1. **Complete Legendre Three-Square Theorem & Gauss's Eureka Theorem (`GaussEureka.lean`, `1,010`; `SquareDivisors.lean`, `1,959`; `LegendreThreeSquares.lean`, `351`):**
   - From-scratch Ankeny (1957) proofs covering all three congruence classes (`N ≡ 3 mod 8`, `2M` for odd `M`, and `N ≡ 1, 5 mod 8`) plus `4^a(8b+7)` necessity (`legendre_sum_three_squares_iff`).
2. **Quadratic & Phase 3 (`v2.0`) Regimes (`Target1`, `355`; `Quadratic`, `641`; `SuperQuadratic`, `1,115`):**
   - `conjecture4_beyond_quadratic` (`n ≤ m * (m + 2)`), `conjecture4_tight_interval` (`r ≤ m - 4`), cubic `conjecture2_cubic` (`∀ m ≥ 12, n ≤ m ^ 3 / 4`), unbounded bands, and three exact `m = 3` quadratic families.
3. **Phase 4 (`v3.1`) Breakthroughs (`SquareDivisors.lean`, `1,959`):**
   - `m = 3` orthogonal octant sphere bijection, positive-density APs `d = 49` and `d = 35` bridged to `conjecture1` (`≈ 0.1216%`), forced square divisors `exists_remainder_dvd_sq` (`m ≥ d² + 2`), `conjecture2_quintic` (`∀ m ≥ 40, n ≤ m ^ 5 / 32`), and `conjecture2_degree_tower` (`32 * m * (m / 64) ^ (2 ^ t)`).
4. **Phase 5 (`v4.0`) Breakthroughs (`LegendreThreeSquares.lean`, `351`; `MultiLayer.lean`, `1,657`):**
   - `rot3_tri_balance`, `skew_layer_bridged_by_neighbors`, `conjecture4_beyond_quadratic_v4` (`∀ m > 2, ∀ n ≤ m * (m + 3)`), `conjecture2_cubic_sharpened` (`∀ m ≥ 14, ∀ n ≤ m ^ 3`), `conjecture2_degree_tower_sharpened` (`4 * m * (m / 8) ^ (2 ^ t)`), and `conjecture1_union_density_gt_quarter_percent` (**`65409522221 / 18832103971373 ≈ 0.34733% > 1 / 400`** across `{49, 35, 31, 43, 53, 55}`).
5. **Phase 6 (`v5.0`) Grand Finale (`CauchyPolygonal.lean`, `683`; `OeisA160324_EllipsoidAndC3.lean`, `761` — all 7 `v4.0` modules byte-identical to `phase5-v4`):**
   - **Full Fermat–Cauchy Polygonal Number Theorem (`∀ k ≥ 3, ∀ n : ℕ`):** pure-integer Nathanson (1987) proof (`nathanson_cauchy_lemma`), `cauchy_triangular`, `cauchy_square`, `cauchy_strong_large` (`n ≥ 141m`), 6-chunk pure-kernel `decide` chain `cauchy_strong_small` (`n ≤ 145m`, 291 nodes), `cauchy_polygonal_strong` (`∀ k ≥ 5`), and **`cauchy_polygonal_number_theorem`**.
   - **Complete Upstream `conjecture3` Coverage:** structurally recursive binary-search evaluator `aFast` (`a_eq_aFast`), pure-kernel **`conjecture3_le_30`** (`1 ≤ k ≤ 30`, `max_n = 1,046`), and pigeonhole **`conjecture3_a_unbounded`** (`∀ M, ∃ n, M ≤ a n`).
   - **Complete Upstream `conjecture5` (`r = 0`) Coverage:** `Conjecture5At`, **`conjecture5_m3_of_dvd_union_phase5`** (`0.34733%` positive density at `m = 3`), `conjecture5_infinite_diagonal`, and `conjecture5_unbounded`.
   - **Corrected 3D Clifford/Cayley Anisotropic Ellipsoid Automorph Engine (`m ≥ 4`):** `cayley_ellipsoid_norm_eq` (`Rᵀ diag(d₁, d₂, d₃) R = Δ² diag(d₁, d₂, d₃)` identically over `ℤ`), `m4_reduced_ellipsoid_int`, `conjecture5_m4_cayley_lift` (`d = 61`), **`conjecture5_m4_nondiagonal_family`** (`61² * ((27k² + 33k + 10)/2) + 1457 = p₅(99k+36) + p₆(61k+46) + p₇(106k+75)` for ALL `k : ℕ`), and `conjecture5_cayley_lift_general`.
   - **Newly Discovered `m = 5` Exact Orthogonal Octant Sphere Bijection:** `m5_orthogonal_sphere_int` (`S² + T² + U² = 60(n - r) + 41`), `m5_of_orthogonal_cone`, `m5_sphere_exists` (seeded directly by `LegendreThreeSquares`), and `conjecture5_m5_euler_lift` (`d = 11` rotation with exact linear form `17S + 46T - 35U + 15`).

> **Open-Problem Status:** Unrestricted `conjecture1`–`conjecture5` in `google-deepmind/formal-conjectures` remain open research problems in mathematics.

## Repository Layout

| Path | Description |
| :--- | :--- |
| `docs/WHITEPAPER_A160324_BILINGUAL.*` | Self-contained bilingual `v5.0` (EN / 简体中文) monograph in Markdown, XeLaTeX, and compiled PDF. |
| `WALKTHROUGH.md` | Sanitized repository walkthrough covering Phases 1–6, 103-theorem axiom audit, exact line counts, and Colab runs. |
| `proofs/GaussEureka.lean` | Ankeny (1957) proof of `sum_three_squares_of_mod_eight_eq_three` and `gauss_eureka` (`1,010` lines). |
| `proofs/OeisA160324_Target1.lean` | Algebraic reductions, `n ≤ 2m` bound, base cases (`m = 3, 4`), and `conjecture2At_of_conjecture4At` (`355` lines). |
| `proofs/OeisA160324_Quadratic.lean` | Canonical Eureka ordering, 4-perm stitching, and quadratic regime `n ≤ m(m+1)` (`641` lines). |
| `proofs/OeisA160324_SuperQuadratic.lean` | Phase 3: 6-perm covering, `tri_split_mod3`, `conjecture4_beyond_quadratic`, `conjecture2_cubic` (`1,115` lines). |
| `proofs/OeisA160324_SquareDivisors.lean` | Phase 4: `m = 3` sphere bijection, `d = 49, 35` APs, `conjecture1` bridge, `conjecture2_quintic`, tower (`1,959` lines). |
| `proofs/LegendreThreeSquares.lean` | Phase 5: `N ≡ 1, 5 (mod 8)`, `4^a(8b+7)` necessity, and `legendre_sum_three_squares_iff` (`351` lines). |
| `proofs/OeisA160324_MultiLayer.lean` | Phase 5: `R₃` balancing, `n ≤ m(m+3)`, `n ≤ m^3`, sharpened tower, `0.34733%` `conjecture1` union (`1,657` lines). |
| `proofs/CauchyPolygonal.lean` | Phase 6: full Fermat–Cauchy Polygonal Number Theorem (`∀ k ≥ 3, ∀ n : ℕ`) (`683` lines). |
| `proofs/OeisA160324_EllipsoidAndC3.lean` | Phase 6: `conjecture3`, `conjecture5`, 3D Clifford/Cayley `m ≥ 4` engine, `m = 5` sphere bijection (`761` lines). |
| `artifacts/SumThreeSquares_MathlibPR.lean` | Standalone Mathlib4 PR candidate: Legendre + Gauss's Eureka (`1,564` lines; NOT in `lakefile.toml`). |
| `artifacts/CauchyPolygonal_MathlibPR.lean` | Standalone Mathlib4 PR candidate: Legendre + Eureka + Cauchy Polygonal (`2,258` lines; NOT in `lakefile.toml`). |
| `.github/workflows/lean_ci.yml` | GitHub Actions workflow automating token audit, 9-module build, both standalone PR checks, `#print axioms`, and `pytest`. |
| `scripts/verify_lean.ps1` & `check_axioms.lean` | Strict verifier across all 9 Lean modules (`-DwarningAsError=true`, `103` audited theorems). |
| `scripts/verify_witnesses.py` | Exact Python `int` witness verifier and `pytest` schema suite (`7 passed`). |
| `colab_jobs/` & `certificates/` | Live Google Colab reconnaissance scripts and verified JSON certificates (Phases 1–6). |

## Reproduction

```powershell
# Strict 9-module Lean 4 verification
powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1

# Root Lake workspace & both standalone Mathlib4 PR artifacts
lake build GaussEureka OeisA160324_Target1 OeisA160324_Quadratic OeisA160324_SuperQuadratic OeisA160324_SquareDivisors LegendreThreeSquares OeisA160324_MultiLayer CauchyPolygonal OeisA160324_EllipsoidAndC3 Challenge Solution
lake env lean -DwarningAsError=true artifacts/SumThreeSquares_MathlibPR.lean
lake env lean -DwarningAsError=true artifacts/CauchyPolygonal_MathlibPR.lean

# Exact Python witness & certificate suite (7 tests)
pytest -v scripts/verify_witnesses.py
```
