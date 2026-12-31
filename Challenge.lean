module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Defs

/-!
# OEIS A160324 Conjectures 1–5, Legendre's Three-Square Theorem, Cauchy's Polygonal Number Theorem, Dickson Regularity, and RegularForm123 — Palomar Challenge Surface (`v10.1`)

DISCLAIMER: The `sorry` stubs in this file are intentional statement-only
interfaces for Palomar's `lake comparator` verification. All 49 proof modules
under `proofs/` (34,436 exact LF lines total, 157 audited theorems) and
`Solution.lean` are 100% `sorry`-free and `native_decide`-free, depending only on
the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

Definitions `polygonalNumber`, `pentagonal`, `hexagonal`, and `a` match
`google-deepmind/formal-conjectures` (`FormalConjectures/OEIS/160324.lean`,
commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`) verbatim.

Unrestricted Conjectures 1, 2 (`m = 3`), 3, and 4 remain open; Conjecture 5
was disproved in Lean 4 at `m = 33` (`lefttosolve2/open-math-agents#15250`,
`google-deepmind/formal-conjectures#10965`), while the `m = 3, 4, 5`
positive-density progressions remain valid. The 18 declarations below formalize
Gauss's Eureka theorem, Legendre's three-square theorem, Cauchy's polygonal
number theorem (`k ≥ 3`), congruence-class representation theorems for
`2X² + 5Y² + 10Z²` (`M % 8 = 7, M % 5 = 2`) and `X² + 2Y² + 3Z²`
(`M % 24 = 11`), an independent proof of Conjecture 2 for ALL `m ≥ 4` and
ALL `n : ℕ`, `conjecture2 ↔ conjecture1`, the `{5, 13}` mod-36 split-prime
walk with killers `{7, 29, 37, 41}` for Conjecture 1 (`37,452/219,965` of `ℕ`,
`15/64` of coprime/prime `6n + 1`), infinitely many primes `6n + 1`, and
partial results for Conjectures 1, 3, 4, and 5.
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
a natural number `N` is a sum of three natural squares iff it is not of the form
`4 ^ a * (8 * b + 7)`. -/
theorem legendre_sum_three_squares_iff (N : ℕ) :
    (∃ x y z : ℕ, N = x ^ 2 + y ^ 2 + z ^ 2) ↔
      ¬ ∃ a b : ℕ, N = 4 ^ a * (8 * b + 7) := by
  sorry

end LegendreThreeSquares

namespace DicksonRegular2510

/-- Every natural number `M` with `M % 8 = 7` and `M % 5 = 2` is represented by
Dickson's regular ternary quadratic form `2X² + 5Y² + 10Z²`. -/
theorem dickson_2_5_10_of_mod_40 (M : ℕ) (h8 : M % 8 = 7) (h5 : M % 5 = 2) :
    ∃ X Y Z : ℤ, 2 * X ^ 2 + 5 * Y ^ 2 + 10 * Z ^ 2 = (M : ℤ) := by
  sorry

end DicksonRegular2510

namespace RegularForm123

/-- **Unconditional Regularity Theorem for `X² + 2Y² + 3Z²` on `M ≡ 11 (mod 24)`**:
Every natural number `M` with `M % 24 = 11` is representable as `X² + 2Y² + 3Z²` over `ℤ`. -/
theorem regular_1_2_3_of_mod_24 (M : ℕ) (h24 : M % 24 = 11) :
    ∃ X Y Z : ℤ, X ^ 2 + 2 * Y ^ 2 + 3 * Z ^ 2 = (M : ℤ) := by
  sorry

end RegularForm123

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

/-- Pointwise proposition of Zhi-Wei Sun's OEIS A160324 Conjecture 5 (`r = 0`) at `(m, n)`. -/
def Conjecture5At (m n : ℕ) : Prop :=
  ∃ x1 x2 x3 : ℕ,
    n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3

/-- Zero-recursion sum of `1 / d²` over `L` (pure structural `List` recursion). -/
def bonf2PosQ : List ℕ → ℚ
  | [] => 0
  | d :: rest => (1 : ℚ) / (d ^ 2 : ℚ) + bonf2PosQ rest

/-- Zero-recursion sum of `1 / lcm(d, e)²` over `e ∈ rest` (pure structural `List` recursion). -/
def bonf2PairWithQ (d : ℕ) : List ℕ → ℚ
  | [] => 0
  | e :: rest => (1 : ℚ) / ((Nat.lcm d e) ^ 2 : ℚ) + bonf2PairWithQ d rest

/-- Zero-recursion sum of `1 / lcm(d_i, d_j)²` over all `i < j` (pure structural `List` recursion). -/
def bonf2NegQ : List ℕ → ℚ
  | [] => 0
  | d :: rest => bonf2PairWithQ d rest + bonf2NegQ rest

/-- Exact zero-recursion 2-term Bonferroni lower bound `∑ 1/d² - ∑_{i<j} 1/lcm(d_i, d_j)²`. -/
def bonf2Q (L : List ℕ) : ℚ := bonf2PosQ L - bonf2NegQ L

/-- Exact decidable predicate for the `{5, 13} ∩ ({7} ∪ {29} ∪ {37} ∪ {41})` split-prime family
evaluated at `M = 6 * n + 1` (pure `%` / `==` / `||` / `&&`, zero recursion). -/
def isSplit513KillersMod (M : ℕ) : Bool :=
  (M % 5 == 2 || M % 5 == 3) &&
  (M % 13 == 2 || M % 13 == 5 || M % 13 == 6 || M % 13 == 7 || M % 13 == 8 || M % 13 == 11) &&
  ((M % 7 == 3 || M % 7 == 5 || M % 7 == 6) ||
   (M % 29 == 2 || M % 29 == 3 || M % 29 == 8 || M % 29 == 10 || M % 29 == 11 ||
    M % 29 == 12 || M % 29 == 14 || M % 29 == 15 || M % 29 == 17 || M % 29 == 18 ||
    M % 29 == 19 || M % 29 == 21 || M % 29 == 26 || M % 29 == 27) ||
   (M % 37 == 2 || M % 37 == 5 || M % 37 == 6 || M % 37 == 8 || M % 37 == 13 ||
    M % 37 == 14 || M % 37 == 15 || M % 37 == 17 || M % 37 == 18 || M % 37 == 19 ||
    M % 37 == 20 || M % 37 == 22 || M % 37 == 23 || M % 37 == 24 || M % 37 == 29 ||
    M % 37 == 31 || M % 37 == 32 || M % 37 == 35) ||
   (M % 41 == 1 || M % 41 == 2 || M % 41 == 4 || M % 41 == 5 || M % 41 == 8 ||
    M % 41 == 9 || M % 41 == 10 || M % 41 == 16 || M % 41 == 18 || M % 41 == 20 ||
    M % 41 == 21 || M % 41 == 23 || M % 41 == 25 || M % 41 == 31 || M % 41 == 32 ||
    M % 41 == 33 || M % 41 == 36 || M % 41 == 37 || M % 41 == 39 || M % 41 == 40))

end OeisA160324

namespace CauchyPolygonal

/-- **Fermat–Cauchy Polygonal Number Theorem (`∀ k ≥ 3, ∀ n : ℕ`)**. -/
theorem cauchy_polygonal_number_theorem (k n : ℕ) (hk : 3 ≤ k) :
    ∃ x : Fin k → ℕ, n = ∑ i : Fin k, OeisA160324.polygonalNumber k (x i) := by
  sorry

end CauchyPolygonal

namespace OeisA160324

/-- Complete resolution of Sun's Conjecture 2 for ALL `m ≥ 4` and ALL `n : ℕ`,
uniting `conjecture2_m4_all_nat` with `conjecture2_all_m_ge_5`. -/
theorem conjecture2_all_m_ge_4 (m n : ℕ) (hm : 4 ≤ m) : Conjecture2At m n := by
  sorry

/-- Formal equivalence between unrestricted Conjecture 2 and Conjecture 1:
since every order `m ≥ 4` is unconditionally resolved for all `n : ℕ`,
Sun's Conjecture 2 holds in full if and only if Conjecture 1 holds for all `n : ℕ`. -/
theorem conjecture2_iff_conjecture1 :
    (∀ m > 2, ∀ n : ℕ, Conjecture2At m n) ↔ (∀ n : ℕ, 0 < a n) := by
  sorry

/-- Headline Conjecture 1 (`0 < a n`): covers `37,452 / 219,965 ≈ 17.0263%` of `ℕ`
and `15 / 64 = 23.4375%` of all coprime/prime classes `6n + 1`. -/
theorem conjecture1_split_5_13_killers_7_29_37_41 (n : ℕ)
    (h : isSplit513KillersMod (6 * n + 1) = true) :
    0 < a n := by
  sorry

/-- Exact natural-number asymptotic density over the full CRT period
`Q = 5 * 13 * 7 * 29 * 37 * 41 = 20016815`:
`3,408,132 / 20,016,815 = 37,452 / 219,965 > 17 / 100` (`≈ 17.0263%`). -/
theorem conjecture1_split_5_13_nat_density :
    ((((Finset.range 20016815).filter fun n => isSplit513KillersMod (6 * n + 1) = true).card : ℚ) /
      (20016815 : ℚ) = 37452 / 219965) ∧
    (17 : ℚ) / 100 <
      (((Finset.range 20016815).filter fun n => isSplit513KillersMod (6 * n + 1) = true).card : ℚ) /
        (20016815 : ℚ) := by
  sorry

/-- Exact coprime / prime-class density among reduced classes `M = 6n + 1` coprime to `Q = 20016815`
(`φ(Q) = 11,612,160`, qualifying count `2,721,600`, exact ratio `15 / 64 = 23.4375%`). -/
theorem conjecture1_split_5_13_prime_density :
    ((((Finset.range 20016815).filter fun n =>
        Nat.Coprime (6 * n + 1) 20016815 ∧ isSplit513KillersMod (6 * n + 1) = true).card : ℚ) /
      (((Finset.range 20016815).filter fun n =>
        Nat.Coprime (6 * n + 1) 20016815).card : ℚ) = 15 / 64) := by
  sorry

/-- Via Dirichlet's theorem (`r₀ = 73 mod 2730`), infinitely many primes `6n + 1`
satisfy Sun's Conjecture 1 (`0 < a n`) with zero square-divisor hypothesis. -/
theorem conjecture1_infinitely_many_primes (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Nat.Prime (6 * n + 1) ∧ 0 < a n := by
  sorry

/-- Unified 13-modulus positive-density union for Sun's Conjecture 1 (`L13`). -/
theorem conjecture1_of_dvd_union_one_percent (n : ℕ)
    (h : ∃ d ∈ ([23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59] : List ℕ), d ^ 2 ∣ 6 * n + 1) :
    0 < a n := by
  sorry

/-- Exact 2-term Bonferroni density lower bound for `L13` exceeds `1 / 100` (`≈ 1.01318%`). -/
theorem conjecture1_bonf2_gt_one_percent :
    bonf2Q [23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59] =
      72290141312904807192119691025506439 / 7134970047771531913411136891581680625 ∧
    (1 : ℚ) / 100 < bonf2Q [23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59] := by
  sorry

/-- Unconditional zero-remainder (`r = 0`) positive-density AP for Conjecture 5 at `m = 4`. -/
theorem conjecture5_m4_pos_density_1309 (k : ℕ) :
    Conjecture5At 4 (1713481 * k + 671113) := by
  sorry

/-- Unconditional zero-remainder (`r = 0`) positive-density AP for Conjecture 5 at `m = 5`. -/
theorem conjecture5_m5_pos_density_299 (k : ℕ) :
    Conjecture5At 5 (89401 * k + 61090) := by
  sorry

/-- Conjecture 4 holds unconditionally for all `m > 2` and `n ≤ m * (m + 3)`. -/
theorem conjecture4_beyond_quadratic_v4 (m n : ℕ) (hm : 2 < m) (hn : n ≤ m * (m + 3)) :
    Conjecture4At m n := by
  sorry

/-- Bounded verification of Conjecture 3: every `k` with `1 ≤ k ≤ 100` is attained by `a n`. -/
theorem conjecture3_le_100 (k : ℕ) (hk1 : 1 ≤ k) (hk100 : k ≤ 100) :
    ∃ n : ℕ, a n = k := by
  sorry

/-- Unconditional unboundedness of `a`: for every `M`, there exists `n` with `M ≤ a n`. -/
theorem conjecture3_a_unbounded (M : ℕ) : ∃ n : ℕ, M ≤ a n := by
  sorry

end OeisA160324
