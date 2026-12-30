# OEIS A160324 Conjectures 1–5, Legendre's Three-Square Theorem, Cauchy's Polygonal Number Theorem, Dickson Regularity, and RegularForm123 — Lean 4 Formalization (`v9.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25709354.svg)](https://doi.org/10.5281/zenodo.25709354)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0004--6461--3938-A6CE39.svg)](https://orcid.org/0009-0004-6461-3938)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`, ORCID: [`0009-0004-6461-3938`](https://orcid.org/0009-0004-6461-3938))

Formal Lean 4 proofs (**29 proof modules, 26,777 exact LF/`wc -l` lines, 152 `#print axioms`-audited theorems**), a published standalone real-free classical package ([`lean-classical-number-theory`](https://github.com/yongkahfai/lean-classical-number-theory), `v0.1.0`, DOI [`10.5281/zenodo.25778092`](https://doi.org/10.5281/zenodo.25778092)), GitHub Actions CI, and **17 JSON verification certificates** for **OEIS A160324** (Zhi-Wei Sun, 2009), matching the upstream statements in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/OEIS/160324.lean`, **Conjectures 1–5**), alongside from-scratch formalizations of **Gauss's Eureka theorem**, **Legendre's complete three-square theorem**, **Cauchy's polygonal number theorem** (`∀ k ≥ 3, ∀ n : ℕ`), **Dickson's regular ternary quadratic form `2X² + 5Y² + 10Z²`** (`M % 8 = 7, M % 5 = 2`), and the **regular ternary quadratic form `X² + 2Y² + 3Z²`** (`M % 24 = 11` and `3 * m0` with odd `m0`):

```lean
theorem conjecture2_all_m_ge_4 (m n : ℕ) (hm : 4 ≤ m) : Conjecture2At m n

theorem conjecture2_iff_conjecture1 :
    (∀ m > 2, ∀ n : ℕ, Conjecture2At m n) ↔ (∀ n : ℕ, 0 < a n)

theorem conjecture1_split_5_7_13 (n : ℕ)
    (h5 : (6 * n + 1) % 5 = 2 ∨ (6 * n + 1) % 5 = 3)
    (h7 : (6 * n + 1) % 7 = 3 ∨ (6 * n + 1) % 7 = 5 ∨ (6 * n + 1) % 7 = 6)
    (h13 : (6 * n + 1) % 13 = 2 ∨ (6 * n + 1) % 13 = 5 ∨ (6 * n + 1) % 13 = 6 ∨
           (6 * n + 1) % 13 = 7 ∨ (6 * n + 1) % 13 = 8 ∨ (6 * n + 1) % 13 = 11) :
    0 < a n

theorem conjecture1_infinitely_many_primes (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Nat.Prime (6 * n + 1) ∧ 0 < a n
```

> **Note on `Challenge.lean`:** The `sorry` stubs in [`Challenge.lean`](Challenge.lean) are intentional statement-only interfaces for Palomar's `lake comparator` verification (**16 declarations**). All 29 proof modules under `proofs/` and [`Solution.lean`](Solution.lean) are 100% `sorry`-free and `native_decide`-free, depending solely on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Documentation & Archival Monograph (`v9.0`)

- **Bilingual Monograph (English + 简体中文, Phases 1–10):**
  - Markdown: [`docs/WHITEPAPER_A160324_BILINGUAL.md`](docs/WHITEPAPER_A160324_BILINGUAL.md)
  - XeLaTeX source: [`docs/WHITEPAPER_A160324_BILINGUAL.tex`](docs/WHITEPAPER_A160324_BILINGUAL.tex)
  - Compiled PDF: [`docs/WHITEPAPER_A160324_BILINGUAL.pdf`](docs/WHITEPAPER_A160324_BILINGUAL.pdf)
- **Research Chronicle:** [`docs/Chronological Research.md`](docs/Chronological%20Research.md)
- **Standalone Reservoir-Ready Classical Package (`ClassicalNumberTheory` `v0.1.0`):** <https://github.com/yongkahfai/lean-classical-number-theory> (DOI: <https://doi.org/10.5281/zenodo.25778092>) — deduplicated, real-free extraction (`3,131` lines, 6 modules, zero `ℝ` / `MeasureTheory` / `FreeModule.PID`) aligned with Mathlib4's mid-2026 standalone-repository guidance.
- **Classical Packaging & Mathlib4 Reference Plan:** [`docs/MATHLIB4_STACKED_PR_PLAN.md`](docs/MATHLIB4_STACKED_PR_PLAN.md)
- **Verification Walkthrough:** [`WALKTHROUGH.md`](WALKTHROUGH.md)
- **Citation & Archival Metadata:** [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`formalization.yaml`](formalization.yaml)
- **Archived Standalone Classical Snapshots (outside `lakefile.toml`, `-DwarningAsError=true`, retained for reproducibility):**
  - [`artifacts/SumThreeSquares_MathlibPR.lean`](artifacts/SumThreeSquares_MathlibPR.lean) (`1,564` lines — complete Legendre three-square theorem + Gauss's Eureka theorem)
  - [`artifacts/CauchyPolygonal_MathlibPR.lean`](artifacts/CauchyPolygonal_MathlibPR.lean) (`2,258` lines — complete Legendre + Gauss's Eureka + full Fermat–Cauchy Polygonal Number Theorem)

## Headline Verified Results (`152` Audited Theorems, `26,777` Lines Exact LF/`wc -l`)

All 29 proof modules compile with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, default `maxHeartbeats`, and standard axioms `[propext, Classical.choice, Quot.sound]` (or strict subsets) only:

1. **From-Scratch Classical Formalizations (`GaussEureka.lean`, `1,010`; `SquareDivisors.lean`, `1,959`; `LegendreThreeSquares.lean`, `351`; `CauchyPolygonal.lean`, `683`; `DicksonRegular2510.lean`, `1,111`; `RegularForm123.lean`, `1,203`):**
   - **Gauss's Eureka & Complete Legendre Three-Square Theorem (`legendre_sum_three_squares_iff`):** Ankeny (1957) proofs covering all three congruence classes (`N ≡ 3 mod 8`, `2M` for odd `M`, and `N ≡ 1, 5 mod 8`) plus `4^a(8b+7)` necessity.
   - **Cauchy's Polygonal Number Theorem (`cauchy_polygonal_number_theorem`, `∀ k ≥ 3, ∀ n : ℕ`):** pure-integer Nathanson (1987) proof (`n ≥ 141m`) stitched with a 6-chunk 291-node pure-kernel `decide` chain (`n ≤ 145m`).
   - **Dickson Regularity (`dickson_2_5_10_of_mod_40`):** elementary real-free, Minkowski-free, descent-free proof that every `M` with `M % 8 = 7` and `M % 5 = 2` is represented by `2X² + 5Y² + 10Z²`.
   - **Regular Ternary Form `X² + 2Y² + 3Z²` (`regular_1_2_3_of_mod_24`):** elementary real-free `det = 6` Ankeny proof separating `diag(1, 2, 3)` from `diag(1, 1, 6)` via a mod-3 isotropic-outside-radical unimodular invariant for all `M % 24 = 11`.
2. **Phases 1–3 Results (`Target1`, `355`; `Quadratic`, `641`; `SuperQuadratic`, `1,115`):**
   - `conjecture4_beyond_quadratic` (`n ≤ m * (m + 2)`), `conjecture4_tight_interval` (`r ≤ m - 4`), cubic `conjecture2_cubic` (`∀ m ≥ 12, n ≤ m ^ 3 / 4`), unbounded bands, and three exact `m = 3` quadratic families.
3. **Phase 4 Results (`SquareDivisors.lean`, `1,959`):**
   - `m = 3` orthogonal octant sphere bijection, positive-density APs `d = 49` and `d = 35` bridged to `conjecture1` (`≈ 0.1216%`), forced square divisors `exists_remainder_dvd_sq` (`m ≥ d² + 2`), `conjecture2_quintic` (`∀ m ≥ 40, n ≤ m ^ 5 / 32`), and `conjecture2_degree_tower` (`32 * m * (m / 64) ^ (2 ^ t)`).
4. **Phase 5 (`v4.0`) Results (`LegendreThreeSquares.lean`, `351`; `MultiLayer.lean`, `1,657`):**
   - `rot3_tri_balance`, `skew_layer_bridged_by_neighbors`, `conjecture4_beyond_quadratic_v4` (`∀ m > 2, ∀ n ≤ m * (m + 3)`), `conjecture2_cubic_sharpened` (`∀ m ≥ 14, ∀ n ≤ m ^ 3`), `conjecture2_degree_tower_sharpened` (`4 * m * (m / 8) ^ (2 ^ t)`), and `conjecture1_union_density_gt_quarter_percent` (`65409522221 / 18832103971373 ≈ 0.34733% > 1 / 400` across `{49, 35, 31, 43, 53, 55}`).
5. **Phase 6 (`v5.0`) Results (`CauchyPolygonal.lean`, `683`; `OeisA160324_EllipsoidAndC3.lean`, `761`):**
   - `conjecture3_le_30` (`1 ≤ k ≤ 30`, `max_n = 1,046`), `conjecture3_a_unbounded` (`∀ M, ∃ n, M ≤ a n`), `conjecture5_m3_of_dvd_union_phase5`, `cayley_ellipsoid_norm_eq`, `conjecture5_m4_nondiagonal_family` (`61² * ((27k² + 33k + 10)/2) + 1457`), `m5_orthogonal_sphere_int`, and `conjecture5_m5_euler_lift` (`d = 11`).
6. **Phase 7 (`v6.0`) Results (`OnePercentDensity`, `2,390`; `M5PositiveDensity`, `815`; `DicksonRegular2510`, `1,111`; `M4PositiveDensity`, `646`; `Conjecture2M5Complete`, `1,422`):**
   - **`conjecture1` `> 1.013%` Density & `conjecture3_le_100`:** 13-modulus union `L13 = [23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59]` (`conjecture1_of_dvd_union_one_percent`) with zero-recursion 2-term Bonferroni lower bound **`conjecture1_bonf2_gt_one_percent`** (`≈ 1.01318% > 1/100`), plus `conjecture3_le_100` (`1 ≤ k ≤ 100`, `max_n = 14,696`, using certified-root evaluator `checkAllCert` for `31 ≤ k ≤ 100`).
   - **Conjecture 5 (`r = 0`) Positive Density at `m = 4` and `m = 5`:** unconditional arithmetic progressions for **`m = 4`** (`conjecture5_m4_pos_density_1309`: `1713481k + 671113`, density `1/1309²`) and **`m = 5`** (`conjecture5_m5_pos_density_299`: `89401k + 61090`, density `1/299²`), plus their `Conjecture4At` and `Conjecture2At` corollaries.
   - **Complete Resolution of Conjecture 2 at `m = 5` (`∀ n : ℕ`):** `conjecture2_m5_all_nat` proves Conjecture 2 at `m = 5` for every natural number `n` with zero exceptions via a quadratic Hensel lift modulo `89401 = 13² × 23²` (`poly9_add_poly10_surj_mod_89401`), 2-stage polygonal buffer bootstrapping, and a 15-chunk pure-kernel base certificate (`[0, 15,000]`).
   - **Pell & `m = 7` Orthogonal Sphere Identities:** `pell_orthogonal_sphere_identity` (`m = 2w² + v²`) and `m7_orthogonal_sphere_int` / `m7_sphere_exists`.
7. **Phase 8 (`v7.0`) Results (`SplitWalkCore`, `1,897`; `SplitWalkW4_S1..S4`, `1,103`; `SplitWalk5713`, `1,093`):**
   - **Split-Prime Same-Sphere Walk on `{5, 7, 13}` (Zero Square-Divisor Hypothesis):** Using the 2-wall quarter-sphere reduction (`m3_of_two_wall_cone`), the exact `p`-element tangent-line theorem (`tangent_line_sound`), closed-cone Carathéodory ≤ 3-term Farkas certificates, and `703.8×` lazy mod-36 compression across 4 parallel shards, **`conjecture1_split_5_7_13`** and **`conjecture5_m3_split_5_7_13`** cover **`36/455 ≈ 7.912%` of all `ℕ`** and **`12.5%` of all primes `6n + 1`**.
   - **Infinitely Many Primes `6n + 1`:** **`conjecture1_infinitely_many_primes`** applies Dirichlet's theorem (`r₀ = 73 mod 2730`) to prove `∀ N, ∃ n ≥ N, Nat.Prime (6 * n + 1) ∧ 0 < a n`.
   - **Phase 8A/8B Reconnaissance Diagnostics:** Archived read-only probes documenting why `{13, 17}` exceeds the practical CI budget (`~50.2 min`), why `{5, 13, 11/17}` hits a `mod 36` boundary gap around `n = 11` (`2M = 134`), and why `m = 4` `O(2, 5, 10; p)` Hecke walks were pivoted due to an `8`-vs-`48` symmetry deficit.
8. **Phase 9 (`v8.0`) Results (`Conjecture2AllLargeM`, `1,406`; `RegularForm123`, `1,203`; `Conjecture2M6M7Complete`, `1,780`):**
   - **Conjecture 2 for ALL `m ≥ 8` (`conjecture2_all_m_ge_8`):** Symmetric outside-in pairing (`symmetric_pairing_pair`: `p_{m+1+i}(x) + p_{2m-i}(x) = (3m-3)T(x) + 2x`) reduces four outer pairs to a single `CauchyPolygonal.nathanson_cauchy_lemma` call, proving `conjecture2_large_ge_13` (`n ≥ 650(3m-3)`), certificate-free `conjecture2_all_m_ge_20`, and compact prefix/residue closures for `m ∈ {8..19}`.
   - **Shared `(8, 10, 11)` Positive-Density Cover at `D = 11,951 = 17 × 19 × 37` (`subtriple_8_10_11_pos_density_11951`):** `X² + 2Y² + 3Z² = 144(p₈(x) + p₁₀(y) + p₁₁(z)) + 227` with maximal-order reduced `O(1, 2, 3)` similarities shrinking the CRT space to `288 = 16 × 18` classes (`4tri`, `96` matrices, `24`/cone), seeded by `RegularForm123.regular_1_2_3_of_mod_24`.
   - **Complete Resolution of Conjecture 2 for ALL `m ≥ 5` (`conjecture2_all_m_ge_5`):** Combining `subtriple_8_10_11_pos_density_11951` with the 3-prime smooth Hensel lift `poly9_add_poly12_surj_mod_142826401` (`q ∈ {17, 19, 37}`) and packed base-128 witnesses closes `conjecture2_m6_all_nat` and `conjecture2_m7_all_nat`, uniting `m = 5`, `m = 6`, `m = 7`, and `m ≥ 8` into `∀ m n : ℕ, 5 ≤ m → Conjecture2At m n`.
9. **Phase 10 (`v9.0`) Results (`RegularForm123_ThreeMulOdd`, `332`; `Conjecture2M4Base_S1..S4`, `2,180`; `Conjecture2M4Complete`, `867`):**
   - **Unified `mod 24m₀` Regularity of `X² + 2Y² + 3Z²` (`regular_1_2_3_of_three_mul_odd`):** Reusing `RegularForm123.genus_1_2_3_represents_diag` verbatim with zero `m₀ % 3` case split, every odd `m₀` yields `U² + 2W² + 3V² = 3m₀` with `¬ (3 ∣ U ∧ 3 ∣ W)`.
   - **Signed `(p₅, p₆, p₈)` Ellipsoid Cover at `D = 125` (`subtriple_5_6_8_pos_density_125`):** Choosing `s ∈ {+1, -1}` so `4 ∣ X - sY` maps `(p₅, p₆, p₈)` onto `U² + 2W² + 3V² = 6N + 3`; a `16tri` cover of `128` reduced `O(1, 2, 3)` matrices (`[8] × 16`, `96` non-radical CRT classes) proves `∀ k : ℕ, ∃ x y w, p₅(x) + p₆(y) + p₈(w) = 15625k + 7812`.
   - **Complete Resolution of Conjecture 2 for ALL `m ≥ 4` & Equivalence `conjecture2 ↔ conjecture1`:** Because `p₇'(z) ≡ 1 (mod 5)` everywhere, `poly7_surj_mod_15625` lifts `p₇` bijectively modulo `5⁶ = 15,625`, closing all `n ≥ 610,257,816`. A single `Nat.findGreatest` `p₇` step bridges `[1,118..610,257,816]` onto `[1,118..79,239]`, closed by 4 `Init`-only 21-bit `HexBigNat` shards (`S1..S4`, `6.3–7.7s` each) plus 8 explicit `z = 1` fixes, proving **`conjecture2_m4_all_nat`**, **`conjecture2_all_m_ge_4`** (`∀ m n, 4 ≤ m → Conjecture2At m n`), and **`conjecture2_iff_conjecture1`** (`(∀ m > 2, ∀ n, Conjecture2At m n) ↔ (∀ n, 0 < a n)`).

> **Open-Problem Status:** Unrestricted `conjecture1`, `conjecture2` (order `m = 3`), `conjecture3`, `conjecture4`, and `conjecture5` in `google-deepmind/formal-conjectures` remain open research problems in mathematics.

## Repository Layout

| Path | Description |
| :--- | :--- |
| `docs/WHITEPAPER_A160324_BILINGUAL.{md,tex,pdf}` | Bilingual (EN / 简体中文) `v9.0` monograph in Markdown, XeLaTeX, and compiled PDF. |
| `docs/Chronological Research.md` | Full research log from Phase 0 through Phase 10B (`v9.0`). |
| `docs/MATHLIB4_STACKED_PR_PLAN.md` | Classical packaging & Mathlib4 reference plan (extracted to `lean-classical-number-theory` `v0.1.0`). |
| `WALKTHROUGH.md` | Sanitized repository walkthrough covering Phases 1–10, 152-theorem axiom audit, exact line counts, and certificates. |
| `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` | Palomar Registry `v9.0` verification bundle (**16 comparator declarations**, `v0.4` metadata schema). |
| `.zenodo.json`, `CITATION.cff` | Archival Zenodo and CFF `1.2.0` citation metadata (`9.0.0`, ORCID `0009-0004-6461-3938`, DOI `10.5281/zenodo.25709354`). |
| `proofs/*.lean` (`29` files, `26,777` lines) | Complete zero-`sorry`, zero-`native_decide` Lean 4 proof suite across Phases 1–10. |
| `artifacts/SumThreeSquares_MathlibPR.lean` | Archived standalone classical snapshot: Legendre + Gauss's Eureka (`1,564` lines; NOT in `lakefile.toml`). |
| `artifacts/CauchyPolygonal_MathlibPR.lean` | Archived standalone classical snapshot: Legendre + Eureka + Cauchy Polygonal (`2,258` lines; NOT in `lakefile.toml`). |
| `.github/workflows/lean_ci.yml` | GitHub Actions workflow automating token audit, 29-module `-DwarningAsError=true` build, both standalone PR checks, `#print axioms`, and `pytest`. |
| `scripts/verify_lean.ps1` & `check_axioms.lean` | Strict verifier across all 29 Lean modules (`-ChangedOnly` / `-Full`, `152` audited theorems). |
| `scripts/verify_witnesses.py` | Exact Python `int` witness verifier and `pytest` schema suite (`11 passed`). |
| `colab_jobs/` & `certificates/` | 14 reconnaissance/emitter scripts (`10,094` lines) and 17 verified JSON certificates (Phases 1–10). |

## Reproduction

```powershell
# Cached parallel root build (per-lib -DwarningAsError=true on all 29 proof modules) + Challenge & Solution
lake build

# Fast incremental verification (forbidden-token scan + changed modules + full 152-theorem axiom audit)
powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1 -ChangedOnly

# Full cold sequential compile of all 29 proof modules
powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1 -Full

# Archived standalone classical snapshots
lake env lean -DwarningAsError=true artifacts/SumThreeSquares_MathlibPR.lean
lake env lean -DwarningAsError=true artifacts/CauchyPolygonal_MathlibPR.lean

# Exact Python witness & certificate suite (11 tests)
pytest -v scripts/verify_witnesses.py
```
