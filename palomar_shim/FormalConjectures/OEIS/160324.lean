module

public import Mathlib

/-!
# OEIS A160324 — Minimal Mathlib-Only Definition Shim

Exact copies of `polygonalNumber`, `pentagonal`, `hexagonal`, and `a` from
`google-deepmind/formal-conjectures` (`FormalConjectures/OEIS/160324.lean`,
commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`), enabling standalone
verification of `proofs/*.lean` with Mathlib `v4.36.0` only (no external
`TauCeti` or `FormalConjecturesUtil` dependency).
-/

@[expose] public section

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

end OeisA160324
