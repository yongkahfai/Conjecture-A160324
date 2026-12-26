# Walkthrough: OEIS A160324 Conjectures 1–5 & Fermat–Cauchy Polygonal Number Theorem (`v5.0`, Phases 1–6)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)  
**Repository:** <https://github.com/yongkahfai/Conjecture-A160324>

For the self-contained bilingual (English / 简体中文) archival monograph (`v5.0`), see:
- [docs/WHITEPAPER_A160324_BILINGUAL.pdf](docs/WHITEPAPER_A160324_BILINGUAL.pdf)
- [docs/WHITEPAPER_A160324_BILINGUAL.md](docs/WHITEPAPER_A160324_BILINGUAL.md)
- [docs/WHITEPAPER_A160324_BILINGUAL.tex](docs/WHITEPAPER_A160324_BILINGUAL.tex)

---

## 1. Exact Line Counts (LF / `wc -l`) & Zero-Regression Baseline

- **Upstream target:** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean `v4.36.0`).
- **Immutable `v4.0` `.lean` modules (100% byte-identical to `phase5-v4`, verified via `git diff phase5-v4`):**
  - [proofs/GaussEureka.lean](proofs/GaussEureka.lean) (`1,010` lines)
  - [proofs/OeisA160324_Target1.lean](proofs/OeisA160324_Target1.lean) (`355` lines)
  - [proofs/OeisA160324_Quadratic.lean](proofs/OeisA160324_Quadratic.lean) (`641` lines)
  - [proofs/OeisA160324_SuperQuadratic.lean](proofs/OeisA160324_SuperQuadratic.lean) (`1,115` lines)
  - [proofs/OeisA160324_SquareDivisors.lean](proofs/OeisA160324_SquareDivisors.lean) (`1,959` lines)
  - [proofs/LegendreThreeSquares.lean](proofs/LegendreThreeSquares.lean) (`351` lines)
  - [proofs/OeisA160324_MultiLayer.lean](proofs/OeisA160324_MultiLayer.lean) (`1,657` lines)
  - *Subtotal (7 immutable `v4.0` modules):* **`7,088` lines**
- **Additive Phase 6 (`v5.0`) `.lean` modules:**
  - [proofs/CauchyPolygonal.lean](proofs/CauchyPolygonal.lean) (`683` lines)
  - [proofs/OeisA160324_EllipsoidAndC3.lean](proofs/OeisA160324_EllipsoidAndC3.lean) (`761` lines)
- **Total Lean 4 proof suite (9 modules):** **`8,532` lines** (exact LF count matching `wc -l`).
- **Standalone Mathlib4 PR artifacts (NOT in `lakefile.toml`):**
  - [artifacts/SumThreeSquares_MathlibPR.lean](artifacts/SumThreeSquares_MathlibPR.lean) (`1,564` lines)
  - [artifacts/CauchyPolygonal_MathlibPR.lean](artifacts/CauchyPolygonal_MathlibPR.lean) (`2,258` lines)

---

## 2. Verification Summary (`scripts/verify_lean.ps1`, Root `lake build`, Standalone PRs, `pytest`)

- `powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1` → **`ALL LEAN CHECKS PASSED.`**
  - `[1/4]` Comment-stripped forbidden-token scan across all 9 modules: **OK: none found.**
  - `[2/4]` `lake build FormalConjectures.OEIS.«160324»`: **OK (18,863 jobs).**
  - `[3/4]` Compile all 9 modules with `-DwarningAsError=true`: **zero errors, zero warnings.**
  - `[4/4]` `#print axioms` audit via [scripts/check_axioms.lean](scripts/check_axioms.lean): **`103` theorems, `BAD=0` (standard Lean axioms only).**
- Root `lake build` (all 9 proof libs + `Challenge` + `Solution`): **`BUILD_EC=0` (`18,284` jobs).**
- `lake env lean -DwarningAsError=true artifacts/SumThreeSquares_MathlibPR.lean`: **`S3_EC=0`.**
- `lake env lean -DwarningAsError=true artifacts/CauchyPolygonal_MathlibPR.lean`: **`PR_EC=0 AX_EC=0`** (all 7 headline theorems strictly `[propext, Classical.choice, Quot.sound]`).
- `pytest -v scripts/verify_witnesses.py`: **`7 passed in 0.18s`.**

---

## 3. Phase 6 (`v5.0`) Audited Theorems (`24` New; `103` Total)

All 79 Phases 1–5 theorems remain unchanged and audited in [scripts/check_axioms.lean](scripts/check_axioms.lean). The 24 new Phase 6 theorems are:

| Module | Theorem / Lemma | Axioms |
| :--- | :--- | :--- |
| `CauchyPolygonal` | `cauchy_triangular` | `[propext, Classical.choice, Quot.sound]` |
| `CauchyPolygonal` | `cauchy_square` | `[propext, Classical.choice, Quot.sound]` |
| `CauchyPolygonal` | `nathanson_cauchy_lemma` | `[propext, Classical.choice, Quot.sound]` |
| `CauchyPolygonal` | `cauchy_strong_large` (`n ≥ 141 * m`) | `[propext, Classical.choice, Quot.sound]` |
| `CauchyPolygonal` | `cauchy_strong_small` (`n ≤ 145 * m`, 6-chunk `decide`) | `[propext, Quot.sound]` |
| `CauchyPolygonal` | `cauchy_polygonal_strong` (`∀ k ≥ 5, ∀ n`) | `[propext, Classical.choice, Quot.sound]` |
| `CauchyPolygonal` | **`cauchy_polygonal_number_theorem`** (`∀ k ≥ 3, ∀ n`) | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `a_eq_aFast` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | **`conjecture3_le_30`** (`1 ≤ k ≤ 30`, `max_n = 1,046`) | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | **`conjecture3_a_unbounded`** (`∀ M, ∃ n, M ≤ a n`) | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | **`conjecture5_m3_of_dvd_union_phase5`** (`0.34733%`) | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `conjecture5_infinite_diagonal` | `[propext, Quot.sound]` |
| `EllipsoidAndC3` | `conjecture5_unbounded` | `[propext, Quot.sound]` |
| `EllipsoidAndC3` | **`cayley_ellipsoid_norm_eq`** (`Rᵀ D R = Δ² D`) | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `cayley_ellipsoid_vec_norm_eq` | `[propext, Quot.sound]` |
| `EllipsoidAndC3` | `m4_reduced_ellipsoid_int` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `m4_of_reduced_ellipsoid` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `conjecture5_m4_cayley_lift` (`d = 61`) | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | **`conjecture5_m4_nondiagonal_family`** (`61²*((27k²+33k+10)/2)+1457`) | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `conjecture5_cayley_lift_general` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | **`m5_orthogonal_sphere_int`** (`S²+T²+U²=60(n-r)+41`) | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `m5_of_orthogonal_cone` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `m5_sphere_exists` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | **`conjecture5_m5_euler_lift`** (`d = 11`, `17S+46T-35U+15`) | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Google Colab Verification Runs (Phases 1–6)

1. **Deep Sieve (`colab_deep_verification.json`, `4.16 s`):** **27,000,017** `(m, n)` pairs (`m ∈ [3..100]`, `0` counterexamples).
2. **Ordered Coverage (`window_coverage_summary_colab.json`, `1.63 s`):** `N_tri(m) = 2m + 1` (`m ∈ [3..50]`).
3. **Phase 3 Recon (`colab_superquadratic_recon.json`, `1.693 s`):** `7,140` canonical triples / `0` violations.
4. **Phase 4 Recon (`colab_phase4_sqdiv_recon.json`, `41.198 s`):** `9,667,737` sphere checks; `d = 49, 35`; `295,059` square-divisor triples (`0` failures).
5. **Phase 5 Recon (`colab_phase5_multilayer_recon.json`, `10.184 s`):** `1,470` `R₃` triples; union gap `> 2.0m²`; `[49, 35, 31, 43, 53, 55]` exact density **`0.34733%`**.
6. **Phase 6 Recon (`colab_phase6_recon.json`, `5.947 s`):**
   - Probe 1 (`1.011 s`): 291-node universal Cauchy chain `(0,0) → (145,36)`, `0` small-`m` failures (`m ∈ [3..50]`), `0 / 290,551` large-`n` failures (`m ∈ [3..60]`).
   - Probe 2 (`4.55 s`): `m = 4` reduced ellipsoid `5u₁² + 15v₂² + 3u₃² = 120(n-r) + 47`, `d = 61` universal lift; `m = 5` sphere bijection `0 / 1,550,036` failures (`n ≤ 50,000`), `d = 11` Euler lift, mod-60 coverage up to `4,374 / 8,640` (`d = 49`) / `7,020 / 8,640` (`d = 109`).
   - Probe 3 (`0.38 s`): `conjecture3` witnesses for `k ∈ [1..30]` (`max_n = 1,046`) and `k ∈ [1..50]` (`max_n = 3,557`); `conjecture5` largest exceptions in `[0, 20000]` for `m ∈ [3..20]`.
