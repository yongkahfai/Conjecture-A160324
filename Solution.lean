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
public import OeisA160324_OnePercentDensity
public import OeisA160324_M5PositiveDensity
public import DicksonRegular2510
public import OeisA160324_M4PositiveDensity
public import OeisA160324_Conjecture2M5Complete
public import OeisA160324_SplitWalkCore
public import OeisA160324_SplitWalk5713

/-!
# OEIS A160324 Conjectures 1–5, Legendre's Three-Square Theorem, Cauchy's Polygonal Number Theorem, and Dickson Regularity — Palomar Solution Surface (`v7.0`)

Re-exports all 16 flagship theorems declared in `Challenge.lean` from the 20
zero-`sorry`, zero-`native_decide` proof modules under `proofs/` (19,009 lines
total; 134 `#print axioms`-audited theorems using only standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`).
-/

@[expose] public section
