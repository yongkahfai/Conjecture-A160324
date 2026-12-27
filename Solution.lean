module

public import GaussEureka
public import OeisA160324_Target1
public import OeisA160324_Quadratic
public import OeisA160324_SuperQuadratic
public import OeisA160324_SquareDivisors
public import LegendreThreeSquares
public import OeisA160324_MultiLayer
public import CauchyPolygonal
public import OeisA160324_EllipsoidAndC3

/-!
# OEIS A160324 Conjectures 1–5, Legendre's Three-Square Theorem & Fermat–Cauchy — Palomar Solution Surface (`v5.0`)

Re-exports all 11 headline theorems declared in `Challenge.lean` from the nine
unmodified, zero-`sorry`, zero-`native_decide` proof modules under `proofs/`
(8,532 lines total; 103 `#print axioms`-audited theorems using only standard Lean
axioms `propext`, `Classical.choice`, and `Quot.sound`).
-/

@[expose] public section
