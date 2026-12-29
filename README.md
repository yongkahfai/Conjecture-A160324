# OEIS A160324 Conjectures 1–5, Legendre's Three-Square Theorem, Cauchy's Polygonal Number Theorem, and Dickson Regularity — Lean 4 Formalization (`v6.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25709354.svg)](https://doi.org/10.5281/zenodo.25709354)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0004--6461--3938-A6CE39.svg)](https://orcid.org/0009-0004-6461-3938)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`, ORCID: [`0009-0004-6461-3938`](https://orcid.org/0009-0004-6461-3938))

Formal Lean 4 proofs (**14 proof modules, 14,916 exact LF/`wc -l` lines, 129 `#print axioms`-audited theorems**), **two standalone Mathlib4 PR candidates**, GitHub Actions CI, and computational verification certificates for **OEIS A160324** (Zhi-Wei Sun, 2009), matching the upstream statements in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/OEIS/160324.lean`, **Conjectures 1–5**), alongside from-scratch formalizations of **Gauss's Eureka theorem**, **Legendre's complete three-square theorem**, **Cauchy's polygonal number theorem** (`∀ k ≥ 3, ∀ n : ℕ`), and **Dickson's regular ternary quadratic form `2X² + 5Y² + 10Z²`** (`M % 8 = 7, M % 5 = 2`):

```lean
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

theorem cauchy_polygonal_number_theorem (k n : ℕ) (hk : 3 ≤ k) :
    ∃ x : Fin k → ℕ, n = ∑ i : Fin k, polygonalNumber k (x i)

theorem conjecture2_m5_all_nat (n : ℕ) : Conjecture2At 5 n
```

> **Note on `Challenge.lean`:** The `sorry` stubs in [`Challenge.lean`](Challenge.lean) are intentional statement-only interfaces for Palomar's `lake comparator` verification. All 14 proof modules under `proofs/` and [`Solution.lean`](Solution.lean) are 100% `sorry`-free and `native_decide`-free, depending solely on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Documentation & Archival Monograph (`v6.0`)

- **Bilingual Monograph (English + 简体中文, Phases 1–7):**
  - Markdown: [`docs/WHITEPAPER_A160324_BILINGUAL.md`](docs/WHITEPAPER_A160324_BILINGUAL.md)
  - XeLaTeX source: [`docs/WHITEPAPER_A160324_BILINGUAL.tex`](docs/WHITEPAPER_A160324_BILINGUAL.tex)
  - Compiled PDF (`v5.0`; `v6.0` XeLaTeX rebuild pending): [`docs/WHITEPAPER_A160324_BILINGUAL.pdf`](docs/WHITEPAPER_A160324_BILINGUAL.pdf)
- **Verification Walkthrough:** [`WALKTHROUGH.md`](WALKTHROUGH.md)
- **Citation & Archival Metadata:** [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`formalization.yaml`](formalization.yaml)
- **Standalone Mathlib4 PR Candidates (outside `lakefile.toml`, `-DwarningAsError=true`):**
  - [`artifacts/SumThreeSquares_MathlibPR.lean`](artifacts/SumThreeSquares_MathlibPR.lean) (`1,564` lines — complete Legendre three-square theorem + Gauss's Eureka theorem)
  - [`artifacts/CauchyPolygonal_MathlibPR.lean`](artifacts/CauchyPolygonal_MathlibPR.lean) (`2,258` lines — complete Legendre + Gauss's Eureka + full Fermat–Cauchy Polygonal Number Theorem)

## Headline Verified Results (`129` Audited Theorems, `14,916` Lines Exact LF/`wc -l`)

All 14 proof modules compile with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, default `maxHeartbeats`, and standard axioms `[propext, Classical.choice, Quot.sound]` (or strict subsets) only:

1. **From-Scratch Classical Formalizations (`GaussEureka.lean`, `1,010`; `SquareDivisors.lean`, `1,959`; `LegendreThreeSquares.lean`, `351`; `CauchyPolygonal.lean`, `683`; `DicksonRegular2510.lean`, `1,111`):**
   - **Gauss's Eureka & Complete Legendre Three-Square Theorem (`legendre_sum_three_squares_iff`):** Ankeny (1957) proofs covering all three congruence classes (`N ≡ 3 mod 8`, `2M` for odd `M`, and `N ≡ 1, 5 mod 8`) plus `4^a(8b+7)` necessity.
   - **Cauchy's Polygonal Number Theorem (`cauchy_polygonal_number_theorem`, `∀ k ≥ 3, ∀ n : ℕ`):** pure-integer Nathanson (1987) proof (`n ≥ 141m`) stitched with a 6-chunk 291-node pure-kernel `decide` chain (`n ≤ 145m`).
   - **Dickson Regularity (`dickson_2_5_10_of_mod_40`):** elementary real-free, Minkowski-free, descent-free proof that every `M` with `M % 8 = 7` and `M % 5 = 2` is represented by `2X² + 5Y² + 10Z²`.
2. **Phases 1–3 Results (`Target1`, `355`; `Quadratic`, `641`; `SuperQuadratic`, `1,115`):**
   - `conjecture4_beyond_quadratic` (`n ≤ m * (m + 2)`), `conjecture4_tight_interval` (`r ≤ m - 4`), cubic `conjecture2_cubic` (`∀ m ≥ 12, n ≤ m ^ 3 / 4`), unbounded bands, and three exact `m = 3` quadratic families.
3. **Phase 4 Results (`SquareDivisors.lean`, `1,959`):**
   - `m = 3` orthogonal octant sphere bijection, positive-density APs `d = 49` and `d = 35` bridged to `conjecture1` (`≈ 0.1216%`), forced square divisors `exists_remainder_dvd_sq` (`m ≥ d² + 2`), `conjecture2_quintic` (`∀ m ≥ 40, n ≤ m ^ 5 / 32`), and `conjecture2_degree_tower` (`32 * m * (m / 64) ^ (2 ^ t)`).
4. **Phase 5 (`v4.0`) Results (`LegendreThreeSquares.lean`, `351`; `MultiLayer.lean`, `1,657`):**
   - `rot3_tri_balance`, `skew_layer_bridged_by_neighbors`, `conjecture4_beyond_quadratic_v4` (`∀ m > 2, ∀ n ≤ m * (m + 3)`), `conjecture2_cubic_sharpened` (`∀ m ≥ 14, ∀ n ≤ m ^ 3`), `conjecture2_degree_tower_sharpened` (`4 * m * (m / 8) ^ (2 ^ t)`), and `conjecture1_union_density_gt_quarter_percent` (`65409522221 / 18832103971373 ≈ 0.34733% > 1 / 400` across `{49, 35, 31, 43, 53, 55}`).
5. **Phase 6 (`v5.0`) Results (`CauchyPolygonal.lean`, `683`; `OeisA160324_EllipsoidAndC3.lean`, `761`):**
   - `conjecture3_le_30` (`1 ≤ k ≤ 30`, `max_n = 1,046`), `conjecture3_a_unbounded` (`∀ M, ∃ n, M ≤ a n`), `conjecture5_m3_of_dvd_union_phase5`, `cayley_ellipsoid_norm_eq`, `conjecture5_m4_nondiagonal_family` (`61² * ((27k² + 33k + 10)/2) + 1457`), `m5_orthogonal_sphere_int`, and `conjecture5_m5_euler_lift` (`d = 11`).
6. **Phase 7 (`v6.0`) Results (`OnePercentDensity`, `2,390`; `M5PositiveDensity`, `815`; `DicksonRegular2510`, `1,111`; `M4PositiveDensity`, `646`; `Conjecture2M5Complete`, `1,422`):**
   - **`conjecture1` `> 1.013%` Density & `conjecture3_le_100`:** 13-modulus union `L13 = [23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59]` (`conjecture1_of_dvd_union_one_percent`) with zero-recursion 2-term Bonferroni lower bound **`conjecture1_bonf2_gt_one_percent`** (`72290141312904807192119691025506439 / 7134970047771531913411136891581680625 ≈ 1.01318% > 1/100`), plus `conjecture3_le_100` (`1 ≤ k ≤ 100`, `max_n = 14,696`).
   - **Conjecture 5 (`r = 0`) Positive Density at `m = 4` and `m = 5`:** unconditional arithmetic progressions for **`m = 4`** (`conjecture5_m4_pos_density_1309`: `1713481k + 671113`, density `1/1309²`) and **`m = 5`** (`conjecture5_m5_pos_density_299`: `89401k + 61090`, density `1/299²`), together with their `Conjecture4At` and `Conjecture2At` corollaries.
   - **Complete Resolution of Conjecture 2 at `m = 5` (`∀ n : ℕ`):** `conjecture2_m5_all_nat` proves Conjecture 2 at `m = 5` for every natural number `n` with zero exceptions via a quadratic Hensel lift modulo `89401 = 13² × 23²` (`poly9_add_poly10_surj_mod_89401`), 2-stage polygonal buffer bootstrapping, and a 15-chunk pure-kernel base certificate (`[0, 15,000]`).
   - **Pell & `m = 7` Orthogonal Sphere Identities:** `pell_orthogonal_sphere_identity` (generalizing `m = 3` to `m = 2w² + v²` for all Pell pairs) and `m7_orthogonal_sphere_int` / `m7_sphere_exists`.

> **Open-Problem Status:** Unrestricted `conjecture1`, `conjecture2` (general `m`), `conjecture3`, `conjecture4`, and `conjecture5` in `google-deepmind/formal-conjectures` remain open research problems in mathematics.

## Repository Layout

| Path | Description |
| :--- | :--- |
| `docs/WHITEPAPER_A160324_BILINGUAL.{md,tex,pdf}` | Bilingual (EN / 简体中文) monograph (`.md`/`.tex` at `v6.0`; `.pdf` at `v5.0`, rebuild pending). |
| `WALKTHROUGH.md` | Sanitized repository walkthrough covering Phases 1–7, 129-theorem axiom audit, exact line counts, and certificates. |
| `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` | Palomar Registry `v6.0` verification bundle (**15 comparator declarations**, `v0.4` metadata schema). |
| `.zenodo.json`, `CITATION.cff` | Archival Zenodo and CFF `1.2.0` citation metadata (ORCID `0009-0004-6461-3938`, DOI `10.5281/zenodo.25709354`). |
| `proofs/GaussEureka.lean` | Ankeny (1957) proof of `sum_three_squares_of_mod_eight_eq_three` and `gauss_eureka` (`1,010` lines). |
| `proofs/OeisA160324_Target1.lean` | Algebraic reductions, `n ≤ 2m` bound, base cases (`m = 3, 4`), and `conjecture2At_of_conjecture4At` (`355` lines). |
| `proofs/OeisA160324_Quadratic.lean` | Canonical Eureka ordering, 4-perm stitching, and quadratic regime `n ≤ m(m+1)` (`641` lines). |
| `proofs/OeisA160324_SuperQuadratic.lean` | Phase 3: 6-perm covering, `tri_split_mod3`, `conjecture4_beyond_quadratic`, `conjecture2_cubic` (`1,115` lines). |
| `proofs/OeisA160324_SquareDivisors.lean` | Phase 4: `m = 3` sphere bijection, `d = 49, 35` APs, `conjecture1` bridge, `conjecture2_quintic`, tower (`1,959` lines). |
| `proofs/LegendreThreeSquares.lean` | Phase 5: `N ≡ 1, 5 (mod 8)`, `4^a(8b+7)` necessity, and `legendre_sum_three_squares_iff` (`351` lines). |
| `proofs/OeisA160324_MultiLayer.lean` | Phase 5: `R₃` balancing, `n ≤ m(m+3)`, `n ≤ m^3`, sharpened tower, `0.34733%` `conjecture1` union (`1,657` lines). |
| `proofs/CauchyPolygonal.lean` | Phase 6: full Fermat–Cauchy Polygonal Number Theorem (`∀ k ≥ 3, ∀ n : ℕ`) (`683` lines). |
| `proofs/OeisA160324_EllipsoidAndC3.lean` | Phase 6: `conjecture3_le_30`, `conjecture5`, 3D Clifford/Cayley `m ≥ 4` engine, `m = 5` sphere bijection (`761` lines). |
| `proofs/OeisA160324_OnePercentDensity.lean` | Phase 7a: `L13` union (`> 1.013%` zero-recursion Bonferroni) and `conjecture3_le_100` (`2,390` lines). |
| `proofs/OeisA160324_M5PositiveDensity.lean` | Phase 7b: `m = 5` `r = 0` positive density at `d = 299` (`89401k + 61090`, 388 matrices) (`815` lines). |
| `proofs/DicksonRegular2510.lean` | Phase 7c: elementary proof of Dickson regularity for `2X² + 5Y² + 10Z²` (`M % 8 = 7, M % 5 = 2`) (`1,111` lines). |
| `proofs/OeisA160324_M4PositiveDensity.lean` | Phase 7c: `m = 4` `r = 0` positive density at `D = 1309` (`1713481k + 671113`, 140 matrices) (`646` lines). |
| `proofs/OeisA160324_Conjecture2M5Complete.lean` | Phase 7d: complete `conjecture2_m5_all_nat` (`∀ n : ℕ`), Pell identity, and `m = 7` sphere bijection (`1,422` lines). |
| `artifacts/SumThreeSquares_MathlibPR.lean` | Standalone Mathlib4 PR candidate: Legendre + Gauss's Eureka (`1,564` lines; NOT in `lakefile.toml`). |
| `artifacts/CauchyPolygonal_MathlibPR.lean` | Standalone Mathlib4 PR candidate: Legendre + Eureka + Cauchy Polygonal (`2,258` lines; NOT in `lakefile.toml`). |
| `.github/workflows/lean_ci.yml` | GitHub Actions workflow automating token audit, 14-module `-DwarningAsError=true` build, both standalone PR checks, `#print axioms`, and `pytest`. |
| `scripts/verify_lean.ps1` & `check_axioms.lean` | Strict verifier across all 14 Lean modules (`-ChangedOnly` / `-Full`, `129` audited theorems). |
| `scripts/verify_witnesses.py` | Exact Python `int` witness verifier and `pytest` schema suite (`8 passed`). |
| `colab_jobs/` & `certificates/` | Computational reconnaissance scripts and verified JSON certificates (Phases 1–7). |

## Reproduction

```powershell
# Cached parallel root build (per-lib -DwarningAsError=true on all 14 proof modules) + Challenge & Solution
lake build

# Fast incremental verification (forbidden-token scan + changed modules + full 129-theorem axiom audit)
powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1 -ChangedOnly

# Full cold sequential compile of all 14 proof modules
powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1 -Full

# Standalone Mathlib4 PR candidates
lake env lean -DwarningAsError=true artifacts/SumThreeSquares_MathlibPR.lean
lake env lean -DwarningAsError=true artifacts/CauchyPolygonal_MathlibPR.lean

# Exact Python witness & certificate suite (8 tests)
pytest -v scripts/verify_witnesses.py
```
