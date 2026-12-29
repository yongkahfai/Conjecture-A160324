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

/-!
# OEIS A160324 Conjectures 1–5, Legendre's Three-Square Theorem, Cauchy's Polygonal Number Theorem, and Dickson Regularity — Palomar Solution Surface (`v6.0`)

Re-exports all 14 flagship theorems declared in `Challenge.lean` from the 14
zero-`sorry`, zero-`native_decide` proof modules under `proofs/` (14,916 lines
total; 129 `#print axioms`-audited theorems using only standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`).
-/

@[expose] public section
