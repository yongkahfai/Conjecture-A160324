module

public import GaussEureka
public import OeisA160324_Target1
public import OeisA160324_Quadratic
public import OeisA160324_SuperQuadratic
public import OeisA160324_SquareDivisors

/-!
# OEIS A160324 Conjectures 1, 2, and 4 — Palomar Solution Surface

Re-exports all 10 headline theorems declared in `Challenge.lean` from the five
unmodified, zero-`sorry`, zero-`native_decide` proof modules under `proofs/`
(5,060 lines total; 52 `#print axioms`-audited theorems using only standard Lean
axioms `propext`, `Classical.choice`, and `Quot.sound`).
-/

@[expose] public section
