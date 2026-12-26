# OEIS A160324 Conjectures 1, 2, & 4 — Lean 4 Formalization (`v4.0`)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)

Formal Lean 4 proofs, a standalone Mathlib4 PR candidate, GitHub Actions CI, and Google Colab verification certificates for **OEIS A160324** (Zhi-Wei Sun, 2009), matching the upstream statements in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/OEIS/160324.lean`):

```lean
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

theorem conjecture4 (m : ℕ) (hm : 2 < m) (n : ℕ) :
    ∃ x1 x2 x3 r : ℕ, r ≤ m - 3 ∧
      n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 + r
```

## Documentation & Archival White Paper (`v4.0`)

- **Self-Contained Bilingual Monograph (English + 简体中文, Phases 1–5):**
  - PDF: [`docs/WHITEPAPER_A160324_BILINGUAL.pdf`](docs/WHITEPAPER_A160324_BILINGUAL.pdf)
  - Markdown: [`docs/WHITEPAPER_A160324_BILINGUAL.md`](docs/WHITEPAPER_A160324_BILINGUAL.md)
  - XeLaTeX source: [`docs/WHITEPAPER_A160324_BILINGUAL.tex`](docs/WHITEPAPER_A160324_BILINGUAL.tex)
- **Verification Walkthrough:** [`WALKTHROUGH.md`](WALKTHROUGH.md)
- **Standalone Mathlib4 PR Candidate:** [`artifacts/SumThreeSquares_MathlibPR.lean`](artifacts/SumThreeSquares_MathlibPR.lean) (`1,564` lines; compiles standalone with `-DwarningAsError=true`)

## Headline Verified Results (`79` Audited Theorems, `7,088` Lines Exact `wc -l`)

All 7 proof modules compile with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, default `maxHeartbeats`, and standard axioms `[propext, Classical.choice, Quot.sound]` (or strict subsets) only:

1. **Complete Legendre Three-Square Theorem & Gauss's Eureka Theorem (`proofs/GaussEureka.lean`, `1,010` lines; `proofs/OeisA160324_SquareDivisors.lean`, `1,959` lines; `proofs/LegendreThreeSquares.lean`, `351` lines):**
   - From-scratch Ankeny (1957) proofs covering all three congruence classes: `N ≡ 3 (mod 8)` (giving `gauss_eureka`), `2M` for odd `M` (`sum_three_squares_of_two_mul_odd`), and `N ≡ 1, 5 (mod 8)` (`sum_three_squares_of_mod_eight_eq_one_or_five`, direct symmetric Gram matrix without prime-square descent), plus `4^a(8b+7)` necessity via 2-adic descent.
   - Full characterization: **`legendre_sum_three_squares_int_iff`** and **`legendre_sum_three_squares_iff`**.
   - Extracted into the standalone, self-contained Mathlib4 PR artifact `artifacts/SumThreeSquares_MathlibPR.lean` (`1,564` lines, not included in `lakefile.toml`).
2. **Quadratic & Phase 3 (`v2.0`) Regimes (`Target1`, `355` lines; `Quadratic`, `641` lines; `SuperQuadratic`, `1,115` lines):**
   - `∀ m > 2, ∀ n ≤ m * (m + 2), Conjecture4At m n` (`conjecture4_beyond_quadratic`), exact 6-permutation covering, `tri_split_mod3`, `conjecture4_tight_interval` (`r ≤ m - 4`), cubic `conjecture2_cubic` (`∀ m ≥ 12, n ≤ m ^ 3 / 4`), unbounded bands, and three exact `m = 3` quadratic families.
3. **Phase 4 (`v3.1`) Breakthroughs (`proofs/OeisA160324_SquareDivisors.lean`, `1,959` lines):**
   - `m = 3` orthogonal octant sphere bijection (`m3_orthogonal_sphere_int`, `m3_of_orthogonal_cone`), positive-density APs `d = 49` (`2401k + 400`) and `d = 35` (`1225k + 204`) bridged directly to `conjecture1` (`0 < a n`, union density `≈ 0.1216%`), forced square divisors `exists_remainder_dvd_sq` (`m ≥ d² + 2`), `conjecture2_quintic` (`∀ m ≥ 40, n ≤ m ^ 5 / 32`), and `conjecture2_degree_tower` (`n ≤ 32 * m * (m / 64) ^ (2 ^ t)`).
4. **Phase 5 (`v4.0`) Breakthroughs (`proofs/LegendreThreeSquares.lean`, `351` lines; `proofs/OeisA160324_MultiLayer.lean`, `1,657` lines — all 5 `v3.1` modules byte-identical to `main`):**
   - **Complete Legendre Three-Square Theorem:** `legendre_sum_three_squares_iff` and `legendre_sum_three_squares_int_iff`.
   - **`R₃` Orthogonal Balancing & Multi-Layer `conjecture4`:** `rot3_tri_balance`, `skew_layer_bridged_by_neighbors`, and **`conjecture4_beyond_quadratic_v4`** (`∀ m > 2, ∀ n ≤ m * (m + 3), Conjecture4At m n`, using the exact zero-remainder hole plug `p_{m+1}(a) + p_{m+2}(3) + p_{m+3}(0)`).
   - **Sharpened `conjecture2` Bounds:** **`conjecture2_cubic_sharpened`** (`∀ m ≥ 14, ∀ n ≤ m ^ 3, Conjecture2At m n` — **4× sharper** than `m^3 / 4`) and **`conjecture2_degree_tower_sharpened`** (`∀ t m n, max 128 (16 * (4 * t + 10)^2) ≤ m → n ≤ 4 * m * (m / 8) ^ (2 ^ t) → Conjecture2At m n` — **`8^(2^t - 1)×` stronger** than `v3.1`).
   - **Generic `Mod12Mat` Rotation-Cover Engine & `0.34733%` Positive Density for Sun's `conjecture1`:** pure kernel `decide` covers for `d ∈ {31, 43, 53, 55}` combined with `{49, 35}` (`conjecture1_of_dvd_union_phase5`), plus kernel-proved **`conjecture1_union_density_gt_quarter_percent`**: exact rational union density **`65409522221 / 18832103971373 ≈ 0.34733% > 1 / 400`** (nearly **3×** `v3.1`'s `0.1216%`).
   - **Automated CI:** [`.github/workflows/lean_ci.yml`](.github/workflows/lean_ci.yml) runs forbidden-token audits, full `lake build`, standalone Mathlib4 PR verification, `#print axioms` checks, and `pytest`.

> **Open-Problem Status:** Unrestricted `conjecture4` (`n > m * (m + 3)`), unrestricted `conjecture2` (fixed `m`, arbitrarily large `n`), and unrestricted `conjecture1` (`m = 3` for large squarefree `6n + 1`) remain open research problems in mathematics.

## Repository Layout

| Path | Description |
| :--- | :--- |
| `docs/WHITEPAPER_A160324_BILINGUAL.*` | Self-contained bilingual `v4.0` (EN / 简体中文) monograph in Markdown, XeLaTeX, and compiled PDF. |
| `WALKTHROUGH.md` | Sanitized repository walkthrough covering Phases 1–5, 79-theorem axiom audit, exact line counts, and Colab runs. |
| `proofs/GaussEureka.lean` | From-scratch Ankeny (1957) proof of `sum_three_squares_of_mod_eight_eq_three` and `gauss_eureka` (`1,010` lines). |
| `proofs/OeisA160324_Target1.lean` | Polygonal decompositions, covering lemmas, sharp `n ≤ 2 * m` bound, base cases (`m = 3, 4`), and `conjecture2At_of_conjecture4At` (`355` lines). |
| `proofs/OeisA160324_Quadratic.lean` | Canonical Eureka ordering, 4-perm stitching, unbounded `Q → Q + 1` overlap, and quadratic regime theorems (`641` lines). |
| `proofs/OeisA160324_SuperQuadratic.lean` | Phase 3: 6-perm covering, `tri_split_mod3`, `conjecture4_beyond_quadratic`, `conjecture2_cubic`, and unbounded families (`1,115` lines). |
| `proofs/OeisA160324_SquareDivisors.lean` | Phase 4 (`v3.1`): `m = 3` sphere bijection, even-sphere Ankeny, positive-density APs (`d = 49, 35`), `conjecture1` bridge, `exists_remainder_dvd_sq`, `conjecture2_quintic`, and `conjecture2_degree_tower` (`1,959` lines). |
| `proofs/LegendreThreeSquares.lean` | Phase 5 (`v4.0`): `N ≡ 1, 5 (mod 8)`, `4^a(8b+7)` necessity, and full `legendre_sum_three_squares_iff` (`351` lines). |
| `proofs/OeisA160324_MultiLayer.lean` | Phase 5 (`v4.0`): `R₃` balancing, neighbor bridge, `conjecture4_beyond_quadratic_v4`, `conjecture2_cubic_sharpened`, `conjecture2_degree_tower_sharpened`, generic `Mod12Mat` covers (`d = 31, 43, 53, 55`), and `0.34733%` union density certificate (`1,657` lines). |
| `artifacts/SumThreeSquares_MathlibPR.lean` | Standalone, self-contained Mathlib4 PR candidate (`1,564` lines; NOT in `lakefile.toml`). |
| `.github/workflows/lean_ci.yml` | GitHub Actions workflow automating Lean builds, forbidden-token audit, standalone PR check, `#print axioms`, and `pytest`. |
| `scripts/verify_lean.ps1` | Strict PowerShell verifier across all 7 Lean modules (`-DwarningAsError=true`, `#print axioms`). |
| `scripts/check_axioms.lean` | `#print axioms` audit across all 79 theorems. |
| `scripts/verify_witnesses.py` | Exact Python `int` witness verifier and `pytest` schema suite (`6 passed`). |
| `colab_jobs/` & `certificates/` | Live Google Colab reconnaissance scripts and verified JSON certificates (Phases 1–5). |

## Reproduction

### Lean 4 Proof Suite (Windows PowerShell)

```powershell
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures checkout 685248b9d6c7d694d8f07fa39723ebd7d4c32768
Set-Location formal-conjectures
lake exe cache get
Set-Location ..
powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1
```

### Standalone Root Lake Workspace & Mathlib4 PR Artifact

```powershell
lake build GaussEureka OeisA160324_Target1 OeisA160324_Quadratic OeisA160324_SuperQuadratic OeisA160324_SquareDivisors LegendreThreeSquares OeisA160324_MultiLayer Challenge Solution
lake env lean -DwarningAsError=true artifacts/SumThreeSquares_MathlibPR.lean
```

### Exact Python Witness & Certificate Suite

```powershell
pytest -v scripts/verify_witnesses.py
```
