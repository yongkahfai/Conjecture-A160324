module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# OEIS A160324 Conjectures 1–5, Legendre's Three-Square Theorem & Fermat–Cauchy — Palomar Challenge Surface (`v5.0`)

Minimal, human-auditable statement file declaring the 12 headline theorems proved
in `Solution.lean` (`proofs/*.lean`, 9 modules, 8,532 lines total, 103 audited
theorems, zero `sorry`, zero `native_decide`, standard axioms only).

Definitions `polygonalNumber`, `pentagonal`, `hexagonal`, and `a` match
`google-deepmind/formal-conjectures` (`FormalConjectures/OEIS/160324.lean`,
commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`) verbatim.

Unrestricted OEIS A160324 Conjectures 1–5 remain open; the OEIS A160324 theorems
below establish unconditional partial, positive-density, polynomial,
super-polynomial, and unbounded results, alongside complete proofs of
Legendre's three-square theorem and the Fermat–Cauchy polygonal number theorem.
-/

@[expose] public section

namespace GaussEureka

/-- Gauss's Eureka theorem: every natural number is a sum of three triangular numbers. -/
theorem gauss_eureka (Q : ℕ) :
    ∃ a b c : ℕ, Q = a * (a - 1) / 2 + b * (b - 1) / 2 + c * (c - 1) / 2 := by
  sorry

end GaussEureka

namespace LegendreThreeSquares

/-- **Legendre's Three-Square Theorem (natural squares form)**:
A natural number `N` is a sum of three natural squares iff it is not of the form
`4 ^ a * (8 * b + 7)`. -/
theorem legendre_sum_three_squares_iff (N : ℕ) :
    (∃ x y z : ℕ, N = x ^ 2 + y ^ 2 + z ^ 2) ↔
      ¬ ∃ a b : ℕ, N = 4 ^ a * (8 * b + 7) := by
  sorry

end LegendreThreeSquares

namespace OeisA160324

/-- $p_k(x) = \frac{(k-2)x(x-1)}{2} + x$ is the $x$-th $k$-gonal number. -/
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

/-- $p_5(y) = \frac{3y^2 - y}{2}$ is the $y$-th pentagonal number. -/
def pentagonal (y : ℕ) : ℕ := polygonalNumber 5 y

/-- $p_6(z) = 2z^2 - z$ is the $z$-th hexagonal number. -/
def hexagonal (z : ℕ) : ℕ := polygonalNumber 6 z

/-- Number of representations of $n$ as sum of square, pentagonal, and hexagonal numbers. -/
def a (n : ℕ) : ℕ :=
  let max_coord_bound := n.sqrt + 2
  ∑ x ∈ Finset.range max_coord_bound,
    ∑ y ∈ Finset.range max_coord_bound,
      ∑ z ∈ Finset.range max_coord_bound,
        if x ^ 2 + pentagonal y + hexagonal z = n then 1 else 0

/-- Pointwise proposition of Zhi-Wei Sun's OEIS A160324 Conjecture 4 at `(m, n)`. -/
def Conjecture4At (m n : ℕ) : Prop :=
  ∃ x1 x2 x3 r : ℕ, r ≤ m - 3 ∧
    n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 + r

/-- Pointwise proposition of Zhi-Wei Sun's OEIS A160324 Conjecture 2 at `(m, n)`. -/
def Conjecture2At (m n : ℕ) : Prop :=
  ∃ x : Fin m → ℕ, n = ∑ i : Fin m, polygonalNumber (m + (i : ℕ) + 1) (x i)

/-- Exact inclusion-exclusion asymptotic density of `⋃_{d ∈ L} {n : ℕ | d² ∣ 6n + 1}` in `ℚ`. -/
def exactUnionDensityQ : List ℕ → ℚ
  | [] => 0
  | d :: rest =>
    exactUnionDensityQ rest +
      (1 : ℚ) / (d ^ 2 : ℚ) -
      exactUnionDensityQ (rest.map (Nat.lcm d))
termination_by L => L.length
decreasing_by all_goals simp

end OeisA160324

namespace CauchyPolygonal

/-- **Fermat–Cauchy Polygonal Number Theorem (`∀ k ≥ 3, ∀ n : ℕ`)**:
For every integer `k ≥ 3` and every natural number `n`, there exist `k` natural numbers
whose `k`-gonal numbers sum to `n`. -/
theorem cauchy_polygonal_number_theorem (k n : ℕ) (hk : 3 ≤ k) :
    ∃ x : Fin k → ℕ, n = ∑ i : Fin k, OeisA160324.polygonalNumber k (x i) := by
  sorry

end CauchyPolygonal

namespace OeisA160324

/-- Conjecture 4 holds unconditionally for all `m > 2` and `n ≤ m * (m + 3)`. -/
theorem conjecture4_beyond_quadratic_v4 (m n : ℕ) (hm : 2 < m) (hn : n ≤ m * (m + 3)) :
    Conjecture4At m n := by
  sorry

/-- Sharpened cubic regime for Conjecture 2: `∀ m ≥ 14, ∀ n ≤ m ^ 3, Conjecture2At m n`. -/
theorem conjecture2_cubic_sharpened (m n : ℕ) (hm : 14 ≤ m) (hn : n ≤ m ^ 3) :
    Conjecture2At m n := by
  sorry

/-- Sharpened super-polynomial degree-doubling tower for Conjecture 2:
`∀ t m n, max 128 (16 * (4 * t + 10) ^ 2) ≤ m → n ≤ 4 * m * (m / 8) ^ (2 ^ t) → Conjecture2At m n`. -/
theorem conjecture2_degree_tower_sharpened (t m n : ℕ)
    (hm : max 128 (16 * (4 * t + 10) ^ 2) ≤ m)
    (hn : n ≤ 4 * m * (m / 8) ^ (2 ^ t)) :
    Conjecture2At m n := by
  sorry

/-- Unified 6-modulus positive-density progression union for Sun's Conjecture 1:
any `n` with `d² ∣ 6n + 1` for some `d ∈ [49, 35, 31, 43, 53, 55]` satisfies `0 < a n`. -/
theorem conjecture1_of_dvd_union_phase5 (n : ℕ)
    (h : ∃ d ∈ ([49, 35, 31, 43, 53, 55] : List ℕ), d ^ 2 ∣ 6 * n + 1) :
    0 < a n := by
  sorry

/-- Exact inclusion-exclusion union density certificate for `{49, 35, 31, 43, 53, 55}`:
equals `65409522221 / 18832103971373` (`≈ 0.34733%`), strictly exceeding `1 / 400` (`0.25%`). -/
theorem conjecture1_union_density_gt_quarter_percent :
    exactUnionDensityQ [49, 35, 31, 43, 53, 55] = 65409522221 / 18832103971373 ∧
    (1 : ℚ) / 400 < exactUnionDensityQ [49, 35, 31, 43, 53, 55] := by
  sorry

/-- Bounded verification of Conjecture 3: every `k` with `1 ≤ k ≤ 30` is attained by `a n`. -/
theorem conjecture3_le_30 (k : ℕ) (hk1 : 1 ≤ k) (hk30 : k ≤ 30) :
    ∃ n : ℕ, a n = k := by
  sorry

/-- Unconditional unboundedness of `a`: for every `M`, there exists `n` with `M ≤ a n`. -/
theorem conjecture3_a_unbounded (M : ℕ) : ∃ n : ℕ, M ≤ a n := by
  sorry

/-- Infinite strictly non-diagonal `r = 0` family for Conjecture 5 at `m = 4`:
`61² * ((27k² + 33k + 10) / 2) + 1457 = p₅(x₁) + p₆(x₂) + p₇(x₃)` with `x₁ ≠ x₂` and `x₂ ≠ x₃`. -/
theorem conjecture5_m4_nondiagonal_family (k : ℕ) :
    ∃ x1 x2 x3 : ℕ,
      x1 ≠ x2 ∧ x2 ≠ x3 ∧
      61 ^ 2 * ((27 * k ^ 2 + 33 * k + 10) / 2) + 1457 =
        polygonalNumber 5 x1 + polygonalNumber 6 x2 + polygonalNumber 7 x3 := by
  sorry

/-- Exact `m = 5` orthogonal octant sphere bijection:
`n = p₆(x₁) + p₇(x₂) + p₈(x₃) + r` maps to the sphere `S² + T² + U² = 60(n - r) + 41`. -/
theorem m5_orthogonal_sphere_int (x1 x2 x3 r n : ℕ)
    (hn : n = polygonalNumber 6 x1 + polygonalNumber 7 x2 + polygonalNumber 8 x3 + r) :
    (10 * (x1 : ℤ) + 5 * (x2 : ℤ) - 4) ^ 2 +
    (4 * (x1 : ℤ) - 10 * (x2 : ℤ) + 6 * (x3 : ℤ)) ^ 2 +
    (2 * (x1 : ℤ) - 5 * (x2 : ℤ) - 12 * (x3 : ℤ) + 5) ^ 2 =
      60 * ((n : ℤ) - (r : ℤ)) + 41 := by
  sorry

end OeisA160324
