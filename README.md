# OEIS A160324 Conjectures 1, 2, & 4 — Lean 4 Formalization (`v3.1`)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)

Formal Lean 4 proofs and Google Colab verification certificates for **OEIS A160324** (Zhi-Wei Sun, 2009), matching the upstream statements in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/OEIS/160324.lean`):

```lean
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

theorem conjecture4 (m : ℕ) (hm : 2 < m) (n : ℕ) :
    ∃ x1 x2 x3 r : ℕ, r ≤ m - 3 ∧
      n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 + r
```

## Documentation & Archival White Paper (`v3.1`)

- **Self-Contained Bilingual Monograph (English + 简体中文, Phases 1–4):**
  - PDF: [`docs/WHITEPAPER_A160324_BILINGUAL.pdf`](docs/WHITEPAPER_A160324_BILINGUAL.pdf)
  - Markdown: [`docs/WHITEPAPER_A160324_BILINGUAL.md`](docs/WHITEPAPER_A160324_BILINGUAL.md)
  - XeLaTeX source: [`docs/WHITEPAPER_A160324_BILINGUAL.tex`](docs/WHITEPAPER_A160324_BILINGUAL.tex)
- **Verification Walkthrough:** [`WALKTHROUGH.md`](WALKTHROUGH.md)

## Headline Verified Results (`52` Audited Theorems, `5,060` Lines Exact `wc -l`)

All 5 proof modules compile with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` (or strict subsets) only:

1. **Gauss's Eureka Theorem (`proofs/GaussEureka.lean`, 1,006 lines):** From-scratch Ankeny (1957) geometry-of-numbers proof (not in Mathlib4 `v4.36.0` or `v4.38.0-rc2`).
2. **Quadratic Regime (`proofs/OeisA160324_Target1.lean`, 351 lines; `proofs/OeisA160324_Quadratic.lean`, 637 lines):** `∀ m > 2, ∀ n ≤ m * (m + 1)` for both `conjecture4` and `conjecture2`.
3. **Phase 3 (`v2.0`) Breakthroughs (`proofs/OeisA160324_SuperQuadratic.lean`, 1,111 lines):**
   - Exact **6-permutation covering theorem** (`canonical_covers_of_six_perm`), doubling allowable spread to `2 * (m - 2)`.
   - Exact **mod-3 triangular splitting** (`tri_split_mod3`, `gauss_eureka_nonskew`) & **`conjecture4_beyond_quadratic`**: `∀ m > 2, ∀ n ≤ m * (m + 2), Conjecture4At m n`.
   - Tightened overlap (`eureka_step_overlap_tight`) giving `r ≤ m - 4` on `[2m + 3, m * (m - 1)]` (`m ≥ 5`).
   - Unconditional **cubic `Ω(m³)` theorem for `conjecture2`**: `conjecture2_cubic_exact` & **`conjecture2_cubic`** (`∀ m ≥ 12, ∀ n ≤ m ^ 3 / 4`).
   - Explicit **unbounded (`n → ∞`) infinite families** for both conjectures plus three exact zero-remainder `m = 3` quadratic families (`9k^2 + 1`, `3k^2 - k`, `9 * tri k + 3k`).
4. **Phase 4 (`v3.1`) Breakthroughs (`proofs/OeisA160324_SquareDivisors.lean`, 1,955 lines exact `wc -l` — all 4 `v2.0` modules byte-identical):**
   - **`m = 3` orthogonal octant sphere bijection & even-sphere Ankeny theorem:** `m3_orthogonal_sphere_int`, `m3_of_orthogonal_cone`, and `sum_three_squares_of_two_mul_odd` (completing 2 of the 3 congruence classes of Legendre's three-square theorem from scratch).
   - **Unconditional positive-density arithmetic progressions for `m = 3` & Sun's `conjecture1` (pure kernel `decide`, zero lookup tables):**
     - `conjecture4_m3_pos_density_49` (`∀ k, Conjecture4At 3 (2401 * k + 400)`, 0-split Weyl cover, 22 matrices, density `1/2401`).
     - `conjecture4_m3_pos_density_35` (`∀ k, Conjecture4At 3 (1225 * k + 204)`, 2-way Weyl split, 19+17 matrices, density `1/1225`).
     - Direct upstream **`OeisA160324.conjecture1` (`0 < a n`)** bridge: `conjecture1_exists_of_conjecture4At_three`, `conjecture1_of_conjecture4At_three`, **`conjecture1_pos_density_49`**, and **`conjecture1_pos_density_35`** (combined union asymptotic density **`≈ 0.1216%`**), plus `Conjecture2At 3` corollaries.
   - **Forced square divisors for general `m ≥ d² + 2`:** `exists_remainder_dvd_sq` forces `d² ∣ 8(m - 1)m(m + 1)(n - r) + C_m` via `r ≤ m - 3`.
   - **Polygonal buffer-squaring engine for `conjecture2`:**
     - `conjecture2_buffer_extend` (generic `Nat.findGreatest` buffer-squaring step).
     - **`conjecture2_quintic`**: `∀ m ≥ 40, ∀ n ≤ m ^ 5 / 32, Conjecture2At m n`.
     - **`conjecture2_degree_tower` (`Ω(m^(2^t + 1))` super-polynomial tower)**: `∀ t m n, max 128 (16 * (4 * t + 10)^2) ≤ m → n ≤ 32 * m * (m / 64) ^ (2 ^ t) → Conjecture2At m n` (reaching quasi-exponential height `exp(Ω(√m log m))` for `t ≍ √m / 16`).

> **Open-Problem Status:** Unrestricted `conjecture4` (`n > m * (m + 2)`), unrestricted `conjecture2` (fixed `m`, arbitrarily large `n`), and unrestricted `conjecture1` (`m = 3` for large squarefree `6n + 1`) remain open research problems in mathematics.

## Repository Layout

| Path | Description |
| :--- | :--- |
| `docs/WHITEPAPER_A160324_BILINGUAL.*` | Self-contained bilingual `v3.1` (EN / 简体中文) monograph in Markdown, XeLaTeX, and compiled PDF. |
| `WALKTHROUGH.md` | Sanitized repository walkthrough covering Phases 1–4, 52-theorem axiom audit, exact line counts, and Colab runs. |
| `proofs/GaussEureka.lean` | From-scratch Ankeny (1957) proof of `sum_three_squares_of_mod_eight_eq_three` and `gauss_eureka` (`1,006` lines). |
| `proofs/OeisA160324_Target1.lean` | Polygonal decompositions, covering lemmas, sharp `n ≤ 2 * m` bound, base cases (`m = 3, 4`), and `conjecture2At_of_conjecture4At` (`351` lines). |
| `proofs/OeisA160324_Quadratic.lean` | Canonical Eureka ordering, 4-perm stitching, unbounded `Q → Q + 1` overlap, and quadratic regime theorems (`637` lines). |
| `proofs/OeisA160324_SuperQuadratic.lean` | Phase 3: 6-perm covering, `tri_split_mod3`, `conjecture4_beyond_quadratic`, `conjecture2_cubic`, and unbounded families (`1,111` lines). |
| `proofs/OeisA160324_SquareDivisors.lean` | Phase 4 (`v3.1`): `m = 3` sphere bijection, even-sphere Ankeny, positive-density APs (`d = 49, 35`), `conjecture1` bridge, `exists_remainder_dvd_sq`, `conjecture2_quintic`, and `conjecture2_degree_tower` (`1,955` lines). |
| `scripts/verify_lean.ps1` | Strict PowerShell verifier across all 5 Lean modules (`-DwarningAsError=true`, `#print axioms`). |
| `scripts/check_axioms.lean` | `#print axioms` audit across all 52 theorems. |
| `scripts/verify_witnesses.py` | Exact Python `int` witness verifier and `pytest` schema suite (`5 passed`). |
| `colab_jobs/sieve_window_coverage.py` | Numba / PyTorch / NumPy sieve for ordered triangular coverage and full checks. |
| `colab_jobs/sieve_superquadratic.py` | Phase 3 reconnaissance script (6-perm criterion, mod-3 split, multi-`Q` union, gap diagnostics). |
| `colab_jobs/sieve_phase4_sqdiv.py` | Phase 4 reconnaissance script (`t_start` timer fix, `m = 3` sphere bijection, `d = 49/35` covers, square divisors, quintic & tower bounds). |
| `certificates/` | Verified smoke witnesses, Colab 27M deep sieve, ordered coverage, Phase 3 recon, and refreshed Phase 4 recon JSON summaries. |
| `GEMINI.md` | Project conventions and verification guardrails. |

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

### Exact Python Witness & Certificate Suite

```powershell
pytest -v scripts/verify_witnesses.py
```
