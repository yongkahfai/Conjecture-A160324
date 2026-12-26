module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.GCD.Basic

/-!
# OEIS A160324 Conjectures 1, 2, and 4 — Palomar Challenge Surface

Minimal, human-auditable statement file declaring the 10 headline theorems proved
in `Solution.lean` (`proofs/*.lean`, 5,060 lines total, zero `sorry`, zero
`native_decide`, standard axioms only).

Definitions `polygonalNumber`, `pentagonal`, `hexagonal`, and `a` match
`google-deepmind/formal-conjectures` (`FormalConjectures/OEIS/160324.lean`,
commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`) verbatim.
-/

@[expose] public section

namespace GaussEureka

/-- Legendre's three-square theorem for the congruence class `N ≡ 3 (mod 8)`. -/
theorem sum_three_squares_of_mod_eight_eq_three (N : ℕ) (hN : N % 8 = 3) :
    ∃ x y z : ℤ, (N : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  sorry

/-- Gauss's Eureka theorem: every natural number is a sum of three triangular numbers. -/
theorem gauss_eureka (Q : ℕ) :
    ∃ a b c : ℕ, Q = a * (a - 1) / 2 + b * (b - 1) / 2 + c * (c - 1) / 2 := by
  sorry

end GaussEureka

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

/-- Constant term `C_m` in the weighted ternary sum-of-squares reformulation of Conjecture 4. -/
def weightedThreeSqConst (m : ℕ) : ℤ :=
  let a : ℤ := (m : ℤ) - 1
  let b : ℤ := (m : ℤ)
  let c : ℤ := (m : ℤ) + 1
  b * c * (a - 2) ^ 2 + a * c * (b - 2) ^ 2 + a * b * (c - 2) ^ 2

/-- Even-sphere three-squares theorem: every `2M` with `M` odd is a sum of three integer squares. -/
theorem sum_three_squares_of_two_mul_odd (M : ℕ) (hM : M % 2 = 1) :
    ∃ s t u : ℤ, (2 * M : ℤ) = s ^ 2 + t ^ 2 + u ^ 2 := by
  sorry

/-- Conjecture 4 holds unconditionally for all `m > 2` and `n ≤ m * (m + 2)`. -/
theorem conjecture4_beyond_quadratic (m n : ℕ) (hm : 2 < m) (hn : n ≤ m * (m + 2)) :
    Conjecture4At m n := by
  sorry

/-- Forced square-divisor lemma: for odd `d` coprime to `(m - 1)m(m + 1)` with `m ≥ d² + 2`,
some `r ≤ m - 3` forces `d² ∣ 8(m - 1)m(m + 1)(n - r) + C_m`. -/
theorem exists_remainder_dvd_sq (m d n : ℕ) (_hm : 3 ≤ m) (hd_odd : d % 2 = 1)
    (hcop : Nat.Coprime d ((m - 1) * m * (m + 1))) (hm_ge : d ^ 2 + 2 ≤ m) :
    ∃ r : ℕ, r ≤ m - 3 ∧
      (d ^ 2 : ℤ) ∣ 8 * (((m : ℤ) - 1) * (m : ℤ) * ((m : ℤ) + 1)) * ((n : ℤ) - (r : ℤ)) +
        weightedThreeSqConst m := by
  sorry

/-- Cubic regime for Conjecture 2: `∀ m ≥ 12, ∀ n ≤ m^3 / 4, Conjecture2At m n`. -/
theorem conjecture2_cubic (m n : ℕ) (hm : 12 ≤ m) (hn : n ≤ m ^ 3 / 4) :
    Conjecture2At m n := by
  sorry

/-- Quintic regime for Conjecture 2: `∀ m ≥ 40, ∀ n ≤ m^5 / 32, Conjecture2At m n`. -/
theorem conjecture2_quintic (m n : ℕ) (hm : 40 ≤ m) (hn : n ≤ m ^ 5 / 32) :
    Conjecture2At m n := by
  sorry

/-- Super-polynomial degree-doubling tower for Conjecture 2 (`Ω(m^(2^t + 1))`, reaching
quasi-exponential height `exp(Ω(√m log m))` for `t ≍ √m / 16`). -/
theorem conjecture2_degree_tower (t m n : ℕ)
    (hm : max 128 (16 * (4 * t + 10) ^ 2) ≤ m)
    (hn : n ≤ 32 * m * (m / 64) ^ (2 ^ t)) :
    Conjecture2At m n := by
  sorry

/-- Unconditional positive-density progression for Sun's Conjecture 1 (`d = 49`, density `1/2401`). -/
theorem conjecture1_pos_density_49 (k : ℕ) : 0 < a (2401 * k + 400) := by
  sorry

/-- Unconditional positive-density progression for Sun's Conjecture 1 (`d = 35`, density `1/1225`). -/
theorem conjecture1_pos_density_35 (k : ℕ) : 0 < a (1225 * k + 204) := by
  sorry

end OeisA160324
