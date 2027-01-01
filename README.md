# OEIS A160324 Conjectures 1–5, Legendre's Three-Square Theorem, Cauchy's Polygonal Number Theorem, Dickson Regularity, and RegularForm123 — Lean 4 Formalization (`v10.1`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25709353.svg)](https://doi.org/10.5281/zenodo.25709353)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0004--6461--3938-A6CE39.svg)](https://orcid.org/0009-0004-6461-3938)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`, ORCID: [`0009-0004-6461-3938`](https://orcid.org/0009-0004-6461-3938))

Formal Lean 4 proofs (**49 proof modules, 34,436 exact LF/`wc -l` lines, 157 `#print axioms`-audited theorems**), a published standalone classical package ([`lean-classical-number-theory`](https://github.com/yongkahfai/lean-classical-number-theory), `v0.2.1`, Concept DOI [`10.5281/zenodo.25778091`](https://doi.org/10.5281/zenodo.25778091)), GitHub Actions CI, and **18 JSON verification certificates** for **OEIS A160324** (Zhi-Wei Sun, 2009), matching the upstream statements in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/OEIS/160324.lean`, **Conjectures 1–5**), alongside formalizations of **Gauss's Eureka theorem**, **Legendre's complete three-square theorem**, **Cauchy's polygonal number theorem** (`∀ k ≥ 3, ∀ n : ℕ`), and congruence-class representation theorems for **`2X² + 5Y² + 10Z²`** (`M % 8 = 7, M % 5 = 2`) and **`X² + 2Y² + 3Z²`** (`M % 24 = 11` and `3 * m0` with odd `m0`):

```lean
theorem conjecture2_all_m_ge_4 (m n : ℕ) (hm : 4 ≤ m) : Conjecture2At m n

theorem conjecture2_iff_conjecture1 :
    (∀ m > 2, ∀ n : ℕ, Conjecture2At m n) ↔ (∀ n : ℕ, 0 < a n)

theorem conjecture1_split_5_13_killers_7_29_37_41 (n : ℕ)
    (h : isSplit513KillersMod (6 * n + 1) = true) : 0 < a n

theorem conjecture1_split_5_13_nat_density :
    ((((Finset.range 20016815).filter fun n => isSplit513KillersMod (6 * n + 1) = true).card : ℚ) /
      (20016815 : ℚ) = 37452 / 219965) ∧
    (17 : ℚ) / 100 <
      (((Finset.range 20016815).filter fun n => isSplit513KillersMod (6 * n + 1) = true).card : ℚ) /
        (20016815 : ℚ)

theorem conjecture1_split_5_13_prime_density :
    ((((Finset.range 20016815).filter fun n =>
        Nat.Coprime (6 * n + 1) 20016815 ∧ isSplit513KillersMod (6 * n + 1) = true).card : ℚ) /
      (((Finset.range 20016815).filter fun n =>
        Nat.Coprime (6 * n + 1) 20016815).card : ℚ) = 15 / 64)

theorem conjecture1_infinitely_many_primes (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Nat.Prime (6 * n + 1) ∧ 0 < a n
```

> **Note on `Challenge.lean`:** The `sorry` stubs in [`Challenge.lean`](Challenge.lean) are intentional statement-only interfaces for Palomar's `lake comparator` verification (**18 declarations**). All 49 proof modules under `proofs/` and [`Solution.lean`](Solution.lean) are 100% `sorry`-free and `native_decide`-free, depending solely on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Documentation (`v10.1`)

- **Whitepaper (English + 简体中文):** *Sun's Conjectures on Sums of Polygonal Numbers in Lean 4*. Start here for the method, a worked example, and a comparison with earlier work.
  - Markdown: [`docs/WHITEPAPER_A160324_BILINGUAL.md`](docs/WHITEPAPER_A160324_BILINGUAL.md)
  - XeLaTeX source: [`docs/WHITEPAPER_A160324_BILINGUAL.tex`](docs/WHITEPAPER_A160324_BILINGUAL.tex)
  - Compiled PDF: [`docs/WHITEPAPER_A160324_BILINGUAL.pdf`](docs/WHITEPAPER_A160324_BILINGUAL.pdf)
- **Research Chronicle:** [`docs/Chronological Research.md`](docs/Chronological%20Research.md)
- **Standalone Reservoir-Ready Classical Package (`ClassicalNumberTheory` `v0.2.1`):** <https://github.com/yongkahfai/lean-classical-number-theory> (Concept DOI: <https://doi.org/10.5281/zenodo.25778091>) — deduplicated extraction (`4,280` exact LF lines, `7` modules including `RegularForm123`; no direct reference to `ℝ`, `MeasureTheory`, or `FreeModule.PID`; its representation theorems still depend on real and complex analysis through Mathlib's Dirichlet theorem) aligned with Mathlib4's mid-2026 standalone-repository guidance.
- **Classical Packaging & Mathlib4 Reference Plan:** [`docs/MATHLIB4_STACKED_PR_PLAN.md`](docs/MATHLIB4_STACKED_PR_PLAN.md)
- **Verification Walkthrough:** [`WALKTHROUGH.md`](WALKTHROUGH.md)
- **Citation & Archival Metadata:** [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`formalization.yaml`](formalization.yaml)
- **Archived Standalone Classical Snapshots (outside `lakefile.toml`, `-DwarningAsError=true`, retained for reproducibility):**
  - [`artifacts/SumThreeSquares_MathlibPR.lean`](artifacts/SumThreeSquares_MathlibPR.lean) (`1,564` lines — complete Legendre three-square theorem + Gauss's Eureka theorem)
  - [`artifacts/CauchyPolygonal_MathlibPR.lean`](artifacts/CauchyPolygonal_MathlibPR.lean) (`2,258` lines — complete Legendre + Gauss's Eureka + full Fermat–Cauchy Polygonal Number Theorem)

## Headline Verified Results (`157` Audited Theorems, `34,436` Lines Exact LF/`wc -l`)

All 49 proof modules compile with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, default `maxHeartbeats`, and standard axioms `[propext, Classical.choice, Quot.sound]` (or strict subsets) only:

1. **Classical Formalizations (`GaussEureka.lean`, `1,010`; `SquareDivisors.lean`, `1,959`; `LegendreThreeSquares.lean`, `351`; `CauchyPolygonal.lean`, `683`; `DicksonRegular2510.lean`, `1,111`; `RegularForm123.lean`, `1,203`; `RegularForm123_ThreeMulOdd.lean`, `332`):**
   - **Gauss's Eureka & Complete Legendre Three-Square Theorem (`legendre_sum_three_squares_iff`):** Ankeny (1957) proofs covering all three congruence classes (`N ≡ 3 mod 8`, `2M` for odd `M`, and `N ≡ 1, 5 mod 8`) plus `4^a(8b+7)` necessity.
   - **Cauchy's Polygonal Number Theorem (`cauchy_polygonal_number_theorem`, `∀ k ≥ 3, ∀ n : ℕ`):** Nathanson (1987) argument with integer bounds (`n ≥ 141m`), resting on the three-square theorem for `N ≡ 3 mod 8`, stitched with a 6-chunk 291-node pure-kernel `decide` chain (`n ≤ 145m`).
   - **Dickson Regularity (`dickson_2_5_10_of_mod_40`):** Minkowski-free, descent-free proof, combining a genus reduction that avoids real analysis with Mathlib's Dirichlet theorem, that every `M` with `M % 8 = 7` and `M % 5 = 2` is represented by `2X² + 5Y² + 10Z²`.
   - **Regular Ternary Form `X² + 2Y² + 3Z²` (`regular_1_2_3_of_mod_24`, `regular_1_2_3_of_three_mul_odd`):** `det = 6` Ankeny proof, combining a genus reduction that avoids real analysis with Mathlib's Dirichlet theorem, and separating `diag(1, 2, 3)` from `diag(1, 1, 6)` via a mod-3 isotropic-outside-radical unimodular invariant for all `M % 24 = 11` and all `3 * m0` with odd `m0`.
2. **Phases 1–3 Results (`Target1`, `355`; `Quadratic`, `641`; `SuperQuadratic`, `1,115`):**
   - `conjecture4_beyond_quadratic` (`n ≤ m * (m + 2)`), `conjecture4_tight_interval` (`r ≤ m - 4`), cubic `conjecture2_cubic` (`∀ m ≥ 12, n ≤ m ^ 3 / 4`), unbounded bands, and three exact `m = 3` quadratic families.
3. **Phase 4 Results (`SquareDivisors.lean`, `1,959`):**
   - `m = 3` orthogonal octant sphere bijection, positive-density APs `d = 49` and `d = 35` bridged to `conjecture1` (`≈ 0.1216%`), forced square divisors `exists_remainder_dvd_sq` (`m ≥ d² + 2`), `conjecture2_quintic` (`∀ m ≥ 40, n ≤ m ^ 5 / 32`), and `conjecture2_degree_tower` (`32 * m * (m / 64) ^ (2 ^ t)`).
4. **Phase 5 (`v4.0`) Results (`LegendreThreeSquares.lean`, `351`; `MultiLayer.lean`, `1,657`):**
   - `rot3_tri_balance`, `skew_layer_bridged_by_neighbors`, `conjecture4_beyond_quadratic_v4` (`∀ m > 2, ∀ n ≤ m * (m + 3)`), `conjecture2_cubic_sharpened` (`∀ m ≥ 14, ∀ n ≤ m ^ 3`), `conjecture2_degree_tower_sharpened` (`4 * m * (m / 8) ^ (2 ^ t)`), and `conjecture1_union_density_gt_quarter_percent` (`65409522221 / 18832103971373 ≈ 0.34733% > 1 / 400` across `{49, 35, 31, 43, 53, 55}`).
5. **Phase 6 (`v5.0`) Results (`CauchyPolygonal.lean`, `683`; `OeisA160324_EllipsoidAndC3.lean`, `761`):**
   - `conjecture3_le_30` (`1 ≤ k ≤ 30`, `max_n = 1,046`), `conjecture3_a_unbounded` (`∀ M, ∃ n, M ≤ a n`), `conjecture5_m3_of_dvd_union_phase5`, `cayley_ellipsoid_norm_eq`, `conjecture5_m4_nondiagonal_family` (`61² * ((27k² + 33k + 10)/2) + 1457`), `m5_orthogonal_sphere_int`, and `conjecture5_m5_euler_lift` (`d = 11`).
6. **Phase 7 (`v6.0`) Results (`OnePercentDensity`, `2,390`; `M5PositiveDensity`, `815`; `DicksonRegular2510`, `1,111`; `M4PositiveDensity`, `646`; `Conjecture2M5Complete`, `1,422`):**
   - **`conjecture1` `> 1.013%` Density & `conjecture3_le_100`:** 13-modulus union `L13` (`conjecture1_of_dvd_union_one_percent`) with zero-recursion 2-term Bonferroni lower bound **`conjecture1_bonf2_gt_one_percent`** (`≈ 1.01318% > 1/100`), plus `conjecture3_le_100` (`1 ≤ k ≤ 100`, `max_n = 14,696`).
   - **Conjecture 5 (`r = 0`) Positive Density at `m = 4` and `m = 5`:** unconditional APs for `m = 4` (`1713481k + 671113`, density `1/1309²`) and `m = 5` (`89401k + 61090`, density `1/299²`), plus their `Conjecture4At` and `Conjecture2At` corollaries.
   - **Conjecture 2 at `m = 5` (`∀ n : ℕ`):** `conjecture2_m5_all_nat` via Hensel lift mod `89401 = 13² × 23²` and 15-chunk base certificate (`[0, 15,000]`).
   - **Pell & `m = 7` Orthogonal Sphere Identities:** `pell_orthogonal_sphere_identity` (`m = 2w² + v²`) and `m7_orthogonal_sphere_int` / `m7_sphere_exists`.
7. **Phase 8 (`v7.0`) Results (`SplitWalkCore`, `1,897`; `SplitWalkW4_S1..S4`, `1,103`; `SplitWalk5713`, `1,093`):**
   - **Split-Prime Same-Sphere Walk on `{5, 7, 13}` (Zero Square-Divisor Hypothesis):** `conjecture1_split_5_7_13` and `conjecture5_m3_split_5_7_13` cover `36/455 ≈ 7.912%` of `ℕ` and `12.5%` of primes `6n + 1`; **`conjecture1_infinitely_many_primes`** applies Dirichlet's theorem (`r₀ = 73 mod 2730`).
8. **Phase 9 (`v8.0`) Results (`Conjecture2AllLargeM`, `1,406`; `RegularForm123`, `1,203`; `Conjecture2M6M7Complete`, `1,780`):**
   - `conjecture2_all_m_ge_8` via symmetric outside-in pairing, `subtriple_8_10_11_pos_density_11951` (`D = 11,951 = 17 × 19 × 37`, `96` matrices), `conjecture2_m6_all_nat`, `conjecture2_m7_all_nat`, and `conjecture2_all_m_ge_5`.
9. **Phase 10 (`v9.0`) Results (`RegularForm123_ThreeMulOdd`, `332`; `Conjecture2M4Base_S1..S4`, `2,180`; `Conjecture2M4Complete`, `867`):**
   - `regular_1_2_3_of_three_mul_odd`, signed `(p₅, p₆, p₈)` ellipsoid cover `subtriple_5_6_8_pos_density_125` (`D = 125`, `128` matrices, `96` CRT classes), `poly7_surj_mod_15625`, `conjecture2_m4_all_nat`, **`conjecture2_all_m_ge_4`**, and **`conjecture2_iff_conjecture1`** (reducing unrestricted Conjecture 2 solely to Conjecture 1 at `m = 3`).
10. **Phase 11 (`v10.0` / `v10.1`) Results (`20` new modules, `7,659` exact LF lines, `1,381,518` bytes: `SplitWalk513Core`, `2,041`; `SplitWalk513W4_S1..S13`, `3,597`; `SplitWalk513WStar`, `364`; `SplitWalk513_K7/K29/K37/K41`, `1,130`; `SplitWalk513_7_29_37_41`, `527`):**
    - **`{5, 13}` Shared `4tri` Mod-36 Base & 4-Hop Avalanche (Zero `mod 108`):** `W_4 = 1,270 / 1,365` states (`5,080` slots, `4,068` zero-`R₃` pure mod-12, `110,685` m12 mats, `3,942` r3 mats across `13` parallel shards) expands via 4-hop tangent-line avalanche (`hops = [40, 25, 10, 6]`) to **`W* = 1,351 / 1,365`**, leaving `B_14 = 14` stubborn pairs.
    - **Four Mod-36 Killer Primes `{7, 29, 37, 41}`:** Following the exact mod-36 killer criterion `(-14/p) ≤ 0` and `(-134/p) = -1` (for `p ≤ 61`), `K7` (`392/392` decoupled), `K29` (`6,075/6,090`, `f2 = 4, f3 = 3, fr3 = 3, it1 = 5`), `K37` (`9,836/9,842`, `f2 = 2, f3 = 4`), and `K41` (`12,050/12,054`, `f2 = 1, f3 = 3`) close all `28,378` triples (`28,353` decoupled, `25` non-decoupled = **`50` Farkas certs** + **`5` Wave-1 `it1`**, `surv = 0`) using `opEscapesP` bitmasks and `O(p²)` sorted projective completeness (`sortedCovers`).
    - **Exact CRT Density Theorems (Zero Square-Divisor Hypothesis):** **`conjecture1_split_5_13_killers_7_29_37_41`**, **`conjecture5_m3_split_5_13_killers_7_29_37_41`**, and **`conjecture2_m3_split_5_13_killers_7_29_37_41`** hold across **`37,452 / 219,965 > 17 / 100` (`≈ 17.0263%` of `ℕ`, `2.15×` Phase 8; `conjecture1_split_5_13_nat_density`)** and **`15 / 64 = 23.4375%` of coprime/prime classes `6n + 1` (`93.75%` of the `{5, 13}` `25%` ceiling; `conjecture1_split_5_13_prime_density`)**, backed by `10,000 / 10,000` qualifying primes (`max_prime = 1,094,407`, `0` failures).

> **Open-Problem Status:** Unrestricted `conjecture1`, `conjecture2` (order `m = 3`), `conjecture3`, and `conjecture4` in `google-deepmind/formal-conjectures` remain open research problems in mathematics. Unrestricted **`conjecture5`** (that for every `m > 2`, all sufficiently large `n` satisfy `Conjecture5At m n`) was **disproved in Lean 4 at `m = 33`** (polygonal orders `34, 35, 36`) by [`lefttosolve2/open-math-agents#15250`](https://github.com/lefttosolve2/open-math-agents/pull/15250) (merged Nov 28, 2026) and tracked upstream in [`google-deepmind/formal-conjectures#10965`](https://github.com/google-deepmind/formal-conjectures/pull/10965) (approved Dec 23, 2026). Our formalized positive-density progressions for `m = 3, 4, 5` remain valid partial results.

## Prior Work, Archival Status & AI Disclosure

- **Prior Work & Context:**
  - **Zhi-Wei Sun (`arXiv:0905.0635`, 2009; [OEIS A160324](https://oeis.org/A160324)):** posed Conjectures 1–5; notably already proved the `m = 3` case when negative/generalized indices are allowed.
  - **[`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents) (merged Lean 4 proofs):**
    - Conjecture 5 disproof at `m = 33`: PR `#15250` (merged Nov 28, 2026; upstream `google-deepmind/formal-conjectures#10965`, approved Dec 23, 2026).
    - Conjecture 2 (`m ≥ 4` and reduction to `m = 3`): PRs `#95512` (Nov 30), `#110705`, `#239245`, `#110140`, `#16279`, `#27384` (through Dec 10, 2026).
    - Conjecture 1: PR `#288559` (all `n` with `6n + 1` a nonsquare mod `35`, `23/35`, Dec 15, 2026) and PR `#409735` (also mod `13`, in total `371/455`, Dec 30, 2026). **These results contain our `{5, 7, 13}` and `{5, 13}` walk theorems** (`7.9%` and `17.03%` of `ℕ`), because our conditions make `6n + 1` a nonsquare mod `5`.
    - Conjecture 4: PR `#292832` (merged Dec 31, 2026; `2n + 6 ≤ 3m² + 2m` when `n ≥ 30000(m - 1)`).
  - **Yi Yu (Dec 3, 2026; written proofs, not formalized):** Conjecture 2 for `m ≥ 22` ([Zenodo 24769126](https://doi.org/10.5281/zenodo.24769126)) and Conjecture 4 for `n ≤ max(m(m + 1), c·m^(2 + η))` with unspecified constants `c, η > 0` ([Zenodo 24803509](https://doi.org/10.5281/zenodo.24803509)).
  - **[`Ranbaixin/a160324-square-divisors`](https://github.com/Ranbaixin/a160324-square-divisors):** all square divisors `d > 1` (`≈ 8.8%` of `ℕ`) for Conjecture 1. This contains our 13-modulus theorem (`L13`).
- **Prior Work on the Classical Foundation Theorems** (separate from the A160324 results above; these theorems are bundled here because the A160324 proofs use them):
  - **Three squares and polygonal numbers:** Isabelle/HOL AFP [`Three_Squares`](https://www.isa-afp.org/entries/Three_Squares.html) and [`Polygonal_Number_Theorem`](https://www.isa-afp.org/entries/Polygonal_Number_Theorem.html); Lean 4 [`arclabs561/geometry-of-numbers`](https://github.com/arclabs561/geometry-of-numbers); Lean 4 three-square theorem by Juan Pablo Traverso Gianini, registered as [PALOMAR-2026-11-07-000011](https://palomar-registry.org/entry?id=PALOMAR-2026-11-07-000011&version=1); and `lefttosolve2/open-math-agents` [PR `#211303`](https://github.com/lefttosolve2/open-math-agents/pull/211303) (merged Dec 6, 2026; sufficiency direction).
  - **`X² + 2Y² + 3Z²`, full characterization:** Kenta Kitamura, [`KitaKen1/lean-eval-conway-schneeberger-fifteen`](https://github.com/KitaKen1/lean-eval-conway-schneeberger-fifteen) (Aug 2, 2026; also the sufficiency direction for `X² + Y² + 2Z²`), and S. D. Kominers, [Hexagon 2611.00357](https://hexagonmath.org/2611.00357v1), with Lean 4 code at [`scduko/Fibonacci-Universality-Criterion`](https://github.com/scduko/Fibonacci-Universality-Criterion) (Nov 2026).
  - **95 diagonal forms of Jones and Pall, including `X² + 2Y² + 3Z²` and `2X² + 5Y² + 10Z²`:** `lefttosolve2/open-math-agents` [PR `#342411`](https://github.com/lefttosolve2/open-math-agents/pull/342411) (merged Dec 23, 2026; its final statement uses 90 of them) and [PR `#334339`](https://github.com/lefttosolve2/open-math-agents/pull/334339) (merged Dec 30, 2026). Both prove regularity: a number is represented whenever it is represented modulo every positive integer.
  - **Related forms not treated here (`X² + Y² + 2Z²`, `X² + 2Y² + 2Z²`):** `facebookresearch/atlas-lean` [PR `#32145`](https://github.com/facebookresearch/atlas-lean/pull/32145) (merged Dec 11, 2026).
  - For these forms this repository proves less: `M % 8 = 7, M % 5 = 2` for `2X² + 5Y² + 10Z²`, and `M % 24 = 11` and odd multiples of `3` for `X² + 2Y² + 3Z²`. The sources were read but not rebuilt here, the list may be incomplete, and no claim of priority is made.
- **Calibration Note:** Our `conjecture2_all_m_ge_4` and `conjecture2_iff_conjecture1` constitute an **independent Lean 4 formal proof** with zero `sorry`, zero `native_decide`, and standard axioms only. Neither theorem is free of real analysis, nor are the classical representation theorems they use; see [Analytic Dependencies](#analytic-dependencies).
- **Archival Status:** The earlier `v5.0.0` Palomar Registry submission was withdrawn and upstream issue `google-deepmind/formal-conjectures#12029` closed. This repository is archived as an independent GitHub/Zenodo formalization (Concept DOI for all versions [`10.5281/zenodo.25709353`](https://doi.org/10.5281/zenodo.25709353); version DOI for `v10.1` [`10.5281/zenodo.25831890`](https://doi.org/10.5281/zenodo.25831890)); the Palomar-compatible `Challenge.lean`/`Solution.lean` comparator bundle is retained for mechanical auditability.
- **AI Disclosure:** This formalization was developed with assistance from **Gemini** and **Google Antigravity** (used for numerical reconnaissance, proof drafting, and refactoring), under human architecture, mathematical review, and strict mechanical verification by the Lean `4.36.0` kernel (`-DwarningAsError=true`, zero `sorry`/`native_decide`, `#print axioms` audit). **Claude Code** assisted later with the text (including the reorganized whitepaper), metadata corrections, a CI preflight workflow, and the dependency trace below; it did not write or change any proof in `proofs/`. No independent human expert has reviewed the formalization.

## Analytic Dependencies

All results use only the standard axioms, but most headline theorems depend on real and complex analysis through the theorems of Mathlib that they use. The table follows the constants in the compiled proof terms (checked January 1, 2027).

| Results | Real analysis | Dirichlet's theorem | Minkowski's theorem |
| :--- | :---: | :---: | :---: |
| `genus_2_5_10_represents_diag`, `genus_1_2_3_represents_diag` and their 3D Hermite lemmas; `unimodular_two_exists_orthonormal`; `4^a(8b+7)` necessity; `cauchy_strong_small`; `farkas_impossible`; `conjecture1_bonf2_gt_one_percent`; `conjecture3_le_100`; `conjecture3_a_unbounded` | no | no | no |
| Soundness lemmas of the split-prime walk (`jump_step_sound`, `killer_dec_sound`, `killer_f2_sound`, and similar) | only through Mathlib's norm on `ℤ` | no | no |
| `unimodular_three_exists_unit`, `unimodular_three_represents_sq` | yes | no | yes |
| `dickson_2_5_10_of_mod_40`, `regular_1_2_3_of_mod_24`, `regular_1_2_3_of_three_mul_odd`, `conjecture5_m4_pos_density_1309` | yes | yes | no |
| `gauss_eureka`, `legendre_sum_three_squares_iff`, `nathanson_cauchy_lemma`, `cauchy_polygonal_number_theorem`, `conjecture1_of_dvd_union_one_percent`, `conjecture4_beyond_quadratic_v4`, `conjecture5_m5_pos_density_299` | yes | yes | yes |
| `conjecture2_all_m_ge_4`, `conjecture2_iff_conjecture1`, `conjecture1_split_5_13_killers_7_29_37_41`, `conjecture1_infinitely_many_primes` (from the lemmas their source calls) | yes | yes | yes |

Mathlib's proof of Dirichlet's theorem uses `Real`, `Complex`, `LSeries`, and `MeasureTheory`, so every theorem with "yes" in that column depends on them. The two finite counting theorems `conjecture1_split_5_13_nat_density` and `conjecture1_split_5_13_prime_density` were not traced. Some docstrings in the frozen `proofs/` files (`DicksonRegular2510`, `RegularForm123`, `CauchyPolygonal`) use the wording "without real analysis" or "zero `ℝ`" more broadly; this table takes precedence.

## Repository Layout

| Path | Description |
| :--- | :--- |
| `docs/WHITEPAPER_A160324_BILINGUAL.{md,tex,pdf}` | Bilingual (EN / 简体中文) `v10.1` whitepaper in Markdown, XeLaTeX, and compiled PDF. |
| `docs/Chronological Research.md` | Full research log from Phase 0 through Phase 11 (`v10.1`). |
| `docs/MATHLIB4_STACKED_PR_PLAN.md` | Classical packaging & Mathlib4 reference plan (extracted to `lean-classical-number-theory` `v0.2.1`). |
| `WALKTHROUGH.md` | Sanitized repository walkthrough covering Phases 1–11, 157-theorem axiom audit, exact line counts, and certificates. |
| `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` | Palomar-compatible `v10.1` comparator bundle (**18 declarations**, `v0.4` metadata schema). |
| `.zenodo.json`, `CITATION.cff` | Archival Zenodo and CFF `1.2.0` citation metadata (`10.1.0`, ORCID `0009-0004-6461-3938`, Concept DOI `10.5281/zenodo.25709353`). |
| `proofs/*.lean` (`49` files, `34,436` lines) | Complete zero-`sorry`, zero-`native_decide` Lean 4 proof suite across Phases 1–11. |
| `artifacts/SumThreeSquares_MathlibPR.lean` | Archived standalone classical snapshot: Legendre + Gauss's Eureka (`1,564` lines; NOT in `lakefile.toml`). |
| `artifacts/CauchyPolygonal_MathlibPR.lean` | Archived standalone classical snapshot: Legendre + Eureka + Cauchy Polygonal (`2,258` lines; NOT in `lakefile.toml`). |
| `.github/workflows/lean_ci.yml` | GitHub Actions workflow (`timeout-minutes: 120`, `set -euo pipefail`) automating token audit, 49-module `-DwarningAsError=true` build, both standalone PR checks, exact 157-theorem `#print axioms` audit, and `pytest`. |
| `scripts/verify_lean.ps1` & `check_axioms.lean` | Strict verifier across all 49 Lean modules (`-ChangedOnly` / `-Full`, `157` audited theorems). |
| `scripts/verify_witnesses.py` | Exact Python `int` witness verifier and `pytest` schema suite (`12 passed`). |
| `colab_jobs/` & `certificates/` | 15 reconnaissance/emitter scripts (`11,212` lines) and 18 verified JSON certificates (Phases 1–11). |

## Reproduction

```powershell
# Cached parallel root build (per-lib -DwarningAsError=true on all 49 proof modules) + Challenge & Solution
lake build

# Fast incremental verification (forbidden-token scan + changed modules + full 157-theorem axiom audit)
powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1 -ChangedOnly

# Full cold sequential compile of all 49 proof modules
powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1 -Full

# Archived standalone classical snapshots
lake env lean -DwarningAsError=true artifacts/SumThreeSquares_MathlibPR.lean
lake env lean -DwarningAsError=true artifacts/CauchyPolygonal_MathlibPR.lean

# Exact Python witness & certificate suite (12 tests)
pytest -v scripts/verify_witnesses.py
```
