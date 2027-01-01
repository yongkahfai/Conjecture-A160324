# Classical Packaging & Mathlib4 Reference Plan (`v7.0`)

> **Status Update (2026-12-31):** In alignment with Mathlib4's mid-2026 `#use-of-ai` standalone-repository guidance, the deduplicated classical theorems described below have **already been extracted and published** as the standalone, Reservoir-ready Lake package **[`ClassicalNumberTheory`](https://github.com/yongkahfai/lean-classical-number-theory)** (`v0.2.1`, `4,280` LF lines across `7` modules including `RegularForm123`; no direct reference to `ℝ`, `MeasureTheory`, or `FreeModule.PID`; its representation theorems still depend on real and complex analysis through Mathlib's Dirichlet theorem; Concept DOI: <https://doi.org/10.5281/zenodo.25778091>). The 6-module breakdown below is retained as a reference decomposition.

**Author:** Jeff Yong Kah Fai (`yongkahfai`, ORCID: `0009-0004-6461-3938`)  
**Source Repository:** <https://github.com/yongkahfai/Conjecture-A160324> (Lean `v4.36.0` / Mathlib `v4.36.0`, Apache-2.0)  
**Target Repository:** <https://github.com/leanprover-community/mathlib4>

> **Scope Note:** This plan splits the classical, OEIS-independent number-theory results from our repository into **six small, reviewable, stacked Mathlib4 pull requests**, avoiding duplicate Ankeny proofs and eliminating `MeasureTheory` / `ℝ` dependencies from unimodular reduction. The standalone snapshots under `artifacts/SumThreeSquares_MathlibPR.lean` (`1,564` lines) and `artifacts/CauchyPolygonal_MathlibPR.lean` (`2,258` lines) remain reference artifacts only; upstream PRs should follow Mathlib4's module layout, naming conventions, and deduplicated dependency graph below.

---

## 1. Stacked Dependency Graph

```text
PR 1: Unimodular.lean          (2D Gauss reduction + real-free 3D Hermite bound: 27*m₁³ ≤ 64*det G)
   ├── PR 2: GaussEureka.lean  (N ≡ 3 mod 8 + Gauss's Eureka theorem)
   ├── PR 3: OddAndEven.lean   (2M for odd M + N ≡ 1, 5 mod 8)
   │      └── PR 4: Legendre.lean  (4^a(8b+7) necessity + full three-square iff, unites PR 2 & PR 3)
   │             └── PR 5: Cauchy.lean  (Fermat–Cauchy polygonal number theorem, ∀ k ≥ 3)
   └── PR 6: Dickson2510.lean  (Regular ternary form 2X² + 5Y² + 10Z² for M ≡ 7 mod 40, reuses PR 1)
```

---

## 2. Pull Request Breakdown

| PR | Suggested Mathlib Path | Source Material | Key Public API (Mathlib Naming) | Approx. Lines | Depends On |
| :-: | :--- | :--- | :--- | :---: | :---: |
| **1** | `Mathlib/NumberTheory/TernaryQuadratic/Unimodular.lean` | `DicksonRegular2510.lean` (2D Gauss reduction & 3D Hermite bound `27 * m₁³ ≤ 64 * det G`) + PID splitting from `GaussEureka.lean` | `Matrix.unimodular_two_exists_orthonormal`, `Matrix.unimodular_three_represents_sq`, `Matrix.hermite_three_bound_int` | ~450 | Mathlib core only |
| **2** | `Mathlib/NumberTheory/SumThreeSquares/GaussEureka.lean` | `GaussEureka.lean` (CRT + Dirichlet + Jacobi reciprocity for `N ≡ 3 mod 8`, squarefree descent) | `Nat.exists_sum_three_squares_of_mod_eight_eq_three`, `Nat.exists_sum_three_triangular` | ~520 | PR 1 |
| **3** | `Mathlib/NumberTheory/SumThreeSquares/OddAndEven.lean` | `OeisA160324_SquareDivisors.lean` (`2M` for odd `M`) + `LegendreThreeSquares.lean` (`N ≡ 1, 5 mod 8`) | `Nat.exists_sum_three_squares_of_two_mul_odd`, `Nat.exists_sum_three_squares_of_mod_eight_eq_one_or_five` | ~380 | PR 1 |
| **4** | `Mathlib/NumberTheory/SumThreeSquares/Legendre.lean` | `LegendreThreeSquares.lean` (`4^a(8b+7)` necessity + `4^a` descent) | `Nat.exists_sum_three_squares_iff`, `Int.exists_sum_three_squares_iff` | ~220 | PR 2, PR 3 |
| **5** | `Mathlib/NumberTheory/Polygonal/Cauchy.lean` | `CauchyPolygonal.lean` (deduplicated; imports PR 4 instead of duplicating Ankeny as in `artifacts/CauchyPolygonal_MathlibPR.lean`) | `Nat.cauchy_polygonal_strong`, `Nat.exists_sum_polygonalNumber` (`∀ k ≥ 3, ∀ n : ℕ`) | ~550 | PR 4 |
| **6** | `Mathlib/NumberTheory/TernaryQuadratic/Dickson2510.lean` | `DicksonRegular2510.lean` (`det = 100` Gram matrix + genus reduction) | `Int.exists_two_five_ten_of_mod_forty` (`M % 8 = 7 ∧ M % 5 = 2`) | ~680 | PR 1 |

### Why PR 1 Uses `DicksonRegular2510`'s Real-Free 3D Hermite Bound
In `GaussEureka.lean`, `unimodular_three_exists_unit` invokes Minkowski's convex body theorem on the real Euclidean ball $B(0, r) \subset \mathbb{R}^3$ ($\frac{4}{3}\pi r^3 > 8$), pulling in `MeasureTheory` and `Real.pi`. By contrast, `DicksonRegular2510.lean` proves the elementary integer inequality
$$27 m_1^3 \le 64 \det G$$
purely via 2D Gauss reduction on the orthogonal complement $v_1^\perp$. For any unimodular positive-definite symmetric integer matrix ($\det G = 1$), this immediately gives $27 m_1^3 \le 64 \implies m_1 \le 1 \implies m_1 = 1$ with **zero `ℝ`, zero `MeasureTheory`, and zero `Real.pi`**. PR 1 can therefore serve both `Legendre` (PR 2–4) and `Dickson2510` (PR 6) cleanly while minimizing Mathlib import weight.

---

## 3. Mathlib4 Quality & Compliance Checklist (Every PR)

- [ ] **Imports & Style:** Replace `public import` / `module` wrappers only as required by current Mathlib4 conventions; keep imports minimal (prefer `Mathlib.NumberTheory.LSeries.PrimesInAP` and `Mathlib.Data.Int.GCD` over umbrella `Mathlib`).
- [ ] **Naming:** Align identifiers to Mathlib4 snake_case/namespace rules (`Nat.exists_sum_three_squares_iff`, `Nat.cauchy_polygonal_strong`, `Nat.exists_sum_polygonalNumber`); verify no clash with existing `Nat.sum_four_squares` conventions.
- [ ] **Module Docstrings & References:** Every file starts with copyright header (`Apache-2.0`), module docstring citing Ankeny (1957), Nathanson (1987), or Dickson (1939), and `/-- ... -/` docstrings on all public declarations.
- [ ] **Zero Forbidden Tactics / Warnings:** Zero `sorry`, `admit`, `native_decide`, `decide +native`, custom `axiom`, or `set_option`; compile cleanly with `-DwarningAsError=true` under default `maxHeartbeats`.
- [ ] **Linters:** Pass `#lint`, `lake exe lint`, `lake exe style` (line width ≤ 100 chars, no trailing whitespace, LF endings, no unused `simp` arguments).
- [ ] **Deduplication Check:** PR 5 (`Cauchy.lean`) must import `Mathlib.NumberTheory.SumThreeSquares.Legendre` directly (zero duplicate Ankeny lemmas); PR 6 (`Dickson2510.lean`) must import PR 1 (`Unimodular.lean`) directly.
- [ ] **Benchmarks:** Ensure `decide +kernel` in PR 5's small-$n$ 291-node Cauchy chain stays fast on Mathlib4 CI runners (consider splitting or simplifying if elaboration exceeds ~1–2s).

---

## 4. AI Disclosure & Human Communication Policy

1. **Mandatory `LLM-generated` Disclosure:** Apply Mathlib4's `LLM-generated` label on every PR description and explicitly state which tools/models assisted with proof drafting (Google Antigravity / Gemini, Lean `v4.36.0` kernel-verified with zero `sorry` / `native_decide` and standard axioms only).
2. **Human-Authored Zulip & PR Replies:** Per Mathlib4 community policy, **all Zulip `#mathlib4` announcement posts, PR opening rationale, and review-comment responses must be written manually by the human author** (`@yongkahfai`), never copy-pasted from or delegated to an LLM agent.
3. **One PR at a Time (or Explicit Stack):** Open PR 1 first, address reviewer feedback until merged (or agreed as API-stable), then rebase PR 2 & PR 3 in order, avoiding flooding reviewers with all six PRs simultaneously.
