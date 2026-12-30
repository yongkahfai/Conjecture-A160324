module

public import RegularForm123
public import OeisA160324_M4PositiveDensity
public import OeisA160324_Conjecture2AllLargeM

/-!
# Phase 9B — Complete Resolution of Sun's Conjecture 2 at `m = 6`, `m = 7`, and All `m ≥ 5`

Proves unconditionally (zero `sorry`, zero `native_decide`, zero `set_option`,
zero `termination_by`, default `maxHeartbeats`, standard axioms only):

- `subtriple_8_10_11_ellipsoid_int` and `subtriple_8_10_11_of_cone`: exact bijection
  `X² + 2Y² + 3Z² = 144*(p₈(x) + p₁₀(y) + p₁₁(z)) + 227`.
- `subtriple_8_10_11_pos_density_11951`:
  `∀ k : ℕ, ∃ x y z : ℕ, p₈(x) + p₁₀(y) + p₁₁(z) = 142826401 * k + 82323549`,
  using `RegularForm123.regular_1_2_3_of_mod_24` and a `4tri` partition of `96`
  maximal-order reduced `O(1, 2, 3)` similarities at `D = 11,951 = 17 × 19 × 37`
  (`24` matrices per cone, verified by pure kernel `decide +kernel` over all `288 = 16 × 18`
  effective CRT classes).
- `poly9_add_poly12_surj_mod_142826401`: 3-prime smooth 1-step Hensel surjectivity
  (`17 → 289`, `19 → 361`, `37 → 1369`) + CRT for `p₉ + p₁₂`.
- `conjecture2_m6_all_nat (n : ℕ) : Conjecture2At 6 n`
- `conjecture2_m7_all_nat (n : ℕ) : Conjecture2At 7 n`
- `conjecture2_all_m_ge_5 (m n : ℕ) (hm : 5 ≤ m) : Conjecture2At m n`,
  reducing Zhi-Wei Sun's unrestricted Conjecture 2 (`∀ m > 2, ∀ n : ℕ`) to just `m ∈ {3, 4}`.
-/

@[expose] public section

namespace OeisA160324

/-! ### Part 1: Shared `(8, 10, 11)` Regular-Ellipsoid Bijection & `D = 11,951` Cover -/

private lemma two_mul_poly_int_9b (k x : ℕ) (hk : 2 ≤ k) :
    2 * (polygonalNumber k x : ℤ) =
      ((k : ℤ) - 2) * (x : ℤ) * ((x : ℤ) - 1) + 2 * (x : ℤ) := by
  have hdiv : 2 * (x * (x - 1) / 2) = x * (x - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd
  have h1 : 2 * polygonalNumber k x = (k - 2) * (x * (x - 1)) + 2 * x := by
    unfold polygonalNumber
    calc 2 * ((k - 2) * (x * (x - 1) / 2) + x)
        = (k - 2) * (2 * (x * (x - 1) / 2)) + 2 * x := by ring
      _ = (k - 2) * (x * (x - 1)) + 2 * x := by rw [hdiv]
  have h1z : 2 * (polygonalNumber k x : ℤ) = (((k - 2) * (x * (x - 1)) + 2 * x : ℕ) : ℤ) := by
    exact_mod_cast h1
  by_cases hx : x = 0
  · subst hx; simp [polygonalNumber]
  · push_cast at h1z
    rw [Int.ofNat_sub hk, Int.ofNat_sub (by omega : 1 ≤ x)] at h1z
    push_cast at h1z
    linarith

/-- Exact `(8, 10, 11)` regular-ellipsoid identity:
`(24y - 9)² + 2(18z - 7)² + 3(12x - 4)² = 144(p₈(x) + p₁₀(y) + p₁₁(z)) + 227`. -/
theorem subtriple_8_10_11_ellipsoid_int (x y z : ℕ) :
    (24 * (y : ℤ) - 9) ^ 2 + 2 * (18 * (z : ℤ) - 7) ^ 2 + 3 * (12 * (x : ℤ) - 4) ^ 2 =
      144 * ((polygonalNumber 8 x + polygonalNumber 10 y + polygonalNumber 11 z : ℕ) : ℤ) + 227 := by
  have h8 := two_mul_poly_int_9b 8 x (by norm_num)
  have h10 := two_mul_poly_int_9b 10 y (by norm_num)
  have h11 := two_mul_poly_int_9b 11 z (by norm_num)
  norm_num at h8 h10 h11
  push_cast
  linarith [h8, h10, h11]

/-- Inverse cone lemma: any nonnegative integer point on `X² + 2Y² + 3Z² = 144n + 227`
with `24 ∣ X + 9`, `18 ∣ Y + 7`, `12 ∣ Z + 4` yields `p₈(x) + p₁₀(y) + p₁₁(z) = n`. -/
theorem subtriple_8_10_11_of_cone {n : ℕ} {X Y Z : ℤ}
    (hell : X ^ 2 + 2 * Y ^ 2 + 3 * Z ^ 2 = 144 * (n : ℤ) + 227)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hdX : (24 : ℤ) ∣ X + 9) (hdY : (18 : ℤ) ∣ Y + 7) (hdZ : (12 : ℤ) ∣ Z + 4) :
    ∃ x y z : ℕ, polygonalNumber 8 x + polygonalNumber 10 y + polygonalNumber 11 z = n := by
  obtain ⟨qy, hqy⟩ := hdY
  obtain ⟨qx, hqx⟩ := hdX
  obtain ⟨qz, hqz⟩ := hdZ
  let x := qz.toNat
  let y := qx.toNat
  let z := qy.toNat
  have hx : (x : ℤ) = qz := Int.toNat_of_nonneg (by omega)
  have hy : (y : ℤ) = qx := Int.toNat_of_nonneg (by omega)
  have hz : (z : ℤ) = qy := Int.toNat_of_nonneg (by omega)
  have hX' : X = 24 * (y : ℤ) - 9 := by omega
  have hY' : Y = 18 * (z : ℤ) - 7 := by omega
  have hZ' : Z = 12 * (x : ℤ) - 4 := by omega
  have hbij := subtriple_8_10_11_ellipsoid_int x y z
  rw [← hX', ← hY', ← hZ', hell] at hbij
  have heq : ((polygonalNumber 8 x + polygonalNumber 10 y + polygonalNumber 11 z : ℕ) : ℤ) = (n : ℤ) := by
    omega
  exact ⟨x, y, z, by exact_mod_cast heq⟩

private def isEllipsoid123SimB (R : IntMat3) (d : ℤ) : Bool :=
  decide (R.a11 ^ 2 + 2 * R.a21 ^ 2 + 3 * R.a31 ^ 2 = d ^ 2) &&
  decide (R.a12 ^ 2 + 2 * R.a22 ^ 2 + 3 * R.a32 ^ 2 = 2 * d ^ 2) &&
  decide (R.a13 ^ 2 + 2 * R.a23 ^ 2 + 3 * R.a33 ^ 2 = 3 * d ^ 2) &&
  decide (R.a11 * R.a12 + 2 * R.a21 * R.a22 + 3 * R.a31 * R.a32 = 0) &&
  decide (R.a11 * R.a13 + 2 * R.a21 * R.a23 + 3 * R.a31 * R.a33 = 0) &&
  decide (R.a12 * R.a13 + 2 * R.a22 * R.a23 + 3 * R.a32 * R.a33 = 0) &&
  decide (R.a12 % 2 = 0) && decide (R.a32 % 2 = 0) &&
  decide (R.a12 % 3 = 0) && decide (R.a13 % 3 = 0) &&
  decide (R.a21 % 3 = 0) && decide (R.a23 % 3 = 0)

private lemma isEllipsoid123Sim_norm {R : IntMat3} {d : ℤ} (h : isEllipsoid123SimB R d = true)
    (X0 Y0 Z0 : ℤ) :
    (R.s X0 Y0 Z0) ^ 2 + 2 * (R.t X0 Y0 Z0) ^ 2 + 3 * (R.u X0 Y0 Z0) ^ 2 =
      d ^ 2 * (X0 ^ 2 + 2 * Y0 ^ 2 + 3 * Z0 ^ 2) := by
  simp only [isEllipsoid123SimB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h11, h22⟩, h33⟩, h12⟩, h13⟩, h23⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  unfold IntMat3.s IntMat3.t IntMat3.u
  linear_combination
    X0 ^ 2 * h11 + Y0 ^ 2 * h22 + Z0 ^ 2 * h33 +
    2 * X0 * Y0 * h12 + 2 * X0 * Z0 * h13 + 2 * Y0 * Z0 * h23

private lemma isEllipsoid123Sim_div {R : IntMat3} {d : ℤ} (h : isEllipsoid123SimB R d = true) :
    R.a12 % 2 = 0 ∧ R.a32 % 2 = 0 ∧
    R.a12 % 3 = 0 ∧ R.a13 % 3 = 0 ∧ R.a21 % 3 = 0 ∧ R.a23 % 3 = 0 := by
  simp only [isEllipsoid123SimB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private def rayNonneg123B (R : IntMat3) (x y z : ℤ) : Bool :=
  decide (0 ≤ R.s x y z) && decide (0 ≤ R.t x y z) && decide (0 ≤ R.u x y z)

private def hitsCone123B (R : IntMat3) (r1 r2 r3 : ℤ × ℤ × ℤ) : Bool :=
  rayNonneg123B R r1.1 r1.2.1 r1.2.2 &&
  rayNonneg123B R r2.1 r2.2.1 r2.2.2 &&
  rayNonneg123B R r3.1 r3.2.1 r3.2.2

private def cls2_123 : List (ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun X =>
    (List.range 4).flatMap fun Y =>
      (List.range 8).filterMap fun Z =>
        if (X * X + 2 * Y * Y + 3 * Z * Z) % 16 == 3 then some (X, Y, Z) else none

private def cls3_123 : List (ℕ × ℕ × ℕ) :=
  (List.range 9).flatMap fun X =>
    (List.range 9).flatMap fun Y =>
      (List.range 3).filterMap fun Z =>
        if (X * X + 2 * Y * Y + 3 * Z * Z) % 9 == 2 then some (X, Y, Z) else none

private lemma mem_cls2_123_of_seed {X0 Y0 Z0 : ℤ}
    (h16 : (X0 ^ 2 + 2 * Y0 ^ 2 + 3 * Z0 ^ 2) % 16 = 3) :
    ((X0 % 8).toNat, (Y0 % 4).toNat, (Z0 % 8).toNat) ∈ cls2_123 := by
  have hx_lt : (X0 % 8).toNat < 8 := by omega
  have hy_lt : (Y0 % 4).toNat < 4 := by omega
  have hz_lt : (Z0 % 8).toNat < 8 := by omega
  have hx' : ((X0 % 8).toNat : ℤ) = X0 % 8 := Int.toNat_of_nonneg (by omega)
  have hy' : ((Y0 % 4).toNat : ℤ) = Y0 % 4 := Int.toNat_of_nonneg (by omega)
  have hz' : ((Z0 % 8).toNat : ℤ) = Z0 % 8 := Int.toNat_of_nonneg (by omega)
  have hq16 : ((X0 % 8).toNat * (X0 % 8).toNat + 2 * (Y0 % 4).toNat * (Y0 % 4).toNat +
      3 * (Z0 % 8).toNat * (Z0 % 8).toNat) % 16 = 3 := by
    have hdiv : X0 ^ 2 + 2 * Y0 ^ 2 + 3 * Z0 ^ 2 =
        (X0 % 8) ^ 2 + 2 * (Y0 % 4) ^ 2 + 3 * (Z0 % 8) ^ 2 +
        16 * (4 * (X0 / 8) ^ 2 + (X0 / 8) * (X0 % 8) +
              2 * (Y0 / 4) ^ 2 + (Y0 / 4) * (Y0 % 4) +
              12 * (Z0 / 8) ^ 2 + 3 * (Z0 / 8) * (Z0 % 8)) := by
      have hX : X0 = 8 * (X0 / 8) + X0 % 8 := by omega
      have hY : Y0 = 4 * (Y0 / 4) + Y0 % 4 := by omega
      have hZ : Z0 = 8 * (Z0 / 8) + Z0 % 8 := by omega
      conv_lhs => rw [hX, hY, hZ]
      ring
    have hz : ((X0 % 8) ^ 2 + 2 * (Y0 % 4) ^ 2 + 3 * (Z0 % 8) ^ 2) % 16 = 3 := by omega
    have hcast : (((X0 % 8).toNat * (X0 % 8).toNat + 2 * (Y0 % 4).toNat * (Y0 % 4).toNat +
        3 * (Z0 % 8).toNat * (Z0 % 8).toNat : ℕ) : ℤ) =
        (X0 % 8) ^ 2 + 2 * (Y0 % 4) ^ 2 + 3 * (Z0 % 8) ^ 2 := by
      push_cast; rw [hx', hy', hz']; ring
    have : (((X0 % 8).toNat * (X0 % 8).toNat + 2 * (Y0 % 4).toNat * (Y0 % 4).toNat +
        3 * (Z0 % 8).toNat * (Z0 % 8).toNat : ℕ) : ℤ) % 16 = 3 := by rw [hcast]; exact hz
    exact_mod_cast this
  unfold cls2_123
  rw [List.mem_flatMap]
  refine ⟨(X0 % 8).toNat, List.mem_range.mpr hx_lt, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨(Y0 % 4).toNat, List.mem_range.mpr hy_lt, ?_⟩
  rw [List.mem_filterMap]
  exact ⟨(Z0 % 8).toNat, List.mem_range.mpr hz_lt, by simp [hq16]⟩

private lemma mem_cls3_123_of_seed {X0 Y0 Z0 : ℤ}
    (h9 : (X0 ^ 2 + 2 * Y0 ^ 2 + 3 * Z0 ^ 2) % 9 = 2) :
    ((X0 % 9).toNat, (Y0 % 9).toNat, (Z0 % 3).toNat) ∈ cls3_123 := by
  have hx_lt : (X0 % 9).toNat < 9 := by omega
  have hy_lt : (Y0 % 9).toNat < 9 := by omega
  have hz_lt : (Z0 % 3).toNat < 3 := by omega
  have hx' : ((X0 % 9).toNat : ℤ) = X0 % 9 := Int.toNat_of_nonneg (by omega)
  have hy' : ((Y0 % 9).toNat : ℤ) = Y0 % 9 := Int.toNat_of_nonneg (by omega)
  have hz' : ((Z0 % 3).toNat : ℤ) = Z0 % 3 := Int.toNat_of_nonneg (by omega)
  have hq9 : ((X0 % 9).toNat * (X0 % 9).toNat + 2 * (Y0 % 9).toNat * (Y0 % 9).toNat +
      3 * (Z0 % 3).toNat * (Z0 % 3).toNat) % 9 = 2 := by
    have hdiv : X0 ^ 2 + 2 * Y0 ^ 2 + 3 * Z0 ^ 2 =
        (X0 % 9) ^ 2 + 2 * (Y0 % 9) ^ 2 + 3 * (Z0 % 3) ^ 2 +
        9 * (9 * (X0 / 9) ^ 2 + 2 * (X0 / 9) * (X0 % 9) +
             18 * (Y0 / 9) ^ 2 + 4 * (Y0 / 9) * (Y0 % 9) +
             3 * (Z0 / 3) ^ 2 + 2 * (Z0 / 3) * (Z0 % 3)) := by
      have hX : X0 = 9 * (X0 / 9) + X0 % 9 := by omega
      have hY : Y0 = 9 * (Y0 / 9) + Y0 % 9 := by omega
      have hZ : Z0 = 3 * (Z0 / 3) + Z0 % 3 := by omega
      conv_lhs => rw [hX, hY, hZ]
      ring
    have hz : ((X0 % 9) ^ 2 + 2 * (Y0 % 9) ^ 2 + 3 * (Z0 % 3) ^ 2) % 9 = 2 := by omega
    have hcast : (((X0 % 9).toNat * (X0 % 9).toNat + 2 * (Y0 % 9).toNat * (Y0 % 9).toNat +
        3 * (Z0 % 3).toNat * (Z0 % 3).toNat : ℕ) : ℤ) =
        (X0 % 9) ^ 2 + 2 * (Y0 % 9) ^ 2 + 3 * (Z0 % 3) ^ 2 := by
      push_cast; rw [hx', hy', hz']; ring
    have : (((X0 % 9).toNat * (X0 % 9).toNat + 2 * (Y0 % 9).toNat * (Y0 % 9).toNat +
        3 * (Z0 % 3).toNat * (Z0 % 3).toNat : ℕ) : ℤ) % 9 = 2 := by rw [hcast]; exact hz
    exact_mod_cast this
  unfold cls3_123
  rw [List.mem_flatMap]
  refine ⟨(X0 % 9).toNat, List.mem_range.mpr hx_lt, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨(Y0 % 9).toNat, List.mem_range.mpr hy_lt, ?_⟩
  rw [List.mem_filterMap]
  exact ⟨(Z0 % 3).toNat, List.mem_range.mpr hz_lt, by simp [hq9]⟩

private def checkHit123B (R : IntMat3) (c2 c3 : ℕ × ℕ × ℕ) : Bool :=
  decide ((R.s c2.1 c2.2.1 c2.2.2) % 8 = 7) &&
  decide ((R.t c2.1 c2.2.1 c2.2.2) % 2 = 1) &&
  decide ((R.u c2.1 c2.2.1 c2.2.2) % 4 = 0) &&
  decide ((R.s c3.1 c3.2.1 c3.2.2) % 3 = 0) &&
  decide ((R.t c3.1 c3.2.1 c3.2.2) % 9 = 2) &&
  decide ((R.u c3.1 c3.2.1 c3.2.2) % 3 = 2)

private def checkCone123B (d : ℤ) (r1 r2 r3 : ℤ × ℤ × ℤ) (mats : List IntMat3) : Bool :=
  mats.all (fun R => isEllipsoid123SimB R d && hitsCone123B R r1 r2 r3) &&
  cls2_123.all (fun c2 =>
    cls3_123.all (fun c3 =>
      mats.any (fun R => checkHit123B R c2 c3)))

private lemma cone123_sound_vec (d : ℤ) (r1 r2 r3 : ℤ × ℤ × ℤ) (mats : List IntMat3)
    (hchk : checkCone123B d r1 r2 r3 mats = true)
    {k : ℕ} {X0 Y0 Z0 : ℤ}
    (hnonneg : ∀ R : IntMat3, hitsCone123B R r1 r2 r3 = true →
      0 ≤ R.s X0 Y0 Z0 ∧ 0 ≤ R.t X0 Y0 Z0 ∧ 0 ≤ R.u X0 Y0 Z0)
    (hseed : X0 ^ 2 + 2 * Y0 ^ 2 + 3 * Z0 ^ 2 = 144 * (k : ℤ) + 83)
    {n : ℕ} (hn_eq : d ^ 2 * (144 * (k : ℤ) + 83) = 144 * (n : ℤ) + 227) :
    ∃ x y z : ℕ, polygonalNumber 8 x + polygonalNumber 10 y + polygonalNumber 11 z = n := by
  simp only [checkCone123B, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨hmats, hcov⟩ := hchk
  have hmem2 := mem_cls2_123_of_seed (by omega : (X0 ^ 2 + 2 * Y0 ^ 2 + 3 * Z0 ^ 2) % 16 = 3)
  have hmem3 := mem_cls3_123_of_seed (by omega : (X0 ^ 2 + 2 * Y0 ^ 2 + 3 * Z0 ^ 2) % 9 = 2)
  have hany := hcov _ hmem2 _ hmem3
  rw [List.any_eq_true] at hany
  obtain ⟨R, hRmem, hhit⟩ := hany
  have hRok := hmats R hRmem
  obtain ⟨hsim, hcone⟩ := hRok
  have hdiv := isEllipsoid123Sim_div hsim
  have hnorm := isEllipsoid123Sim_norm hsim X0 Y0 Z0
  rw [hseed, hn_eq] at hnorm
  obtain ⟨hXnn, hYnn, hZnn⟩ := hnonneg R hcone
  simp only [checkHit123B, Bool.and_eq_true, decide_eq_true_eq] at hhit
  obtain ⟨⟨⟨⟨⟨hs8, ht2⟩, hu4⟩, hs3⟩, ht9⟩, hu3⟩ := hhit
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ X0 % 8),
      Int.toNat_of_nonneg (by omega : 0 ≤ Y0 % 4),
      Int.toNat_of_nonneg (by omega : 0 ≤ Z0 % 8)] at hs8 ht2 hu4
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ X0 % 9),
      Int.toNat_of_nonneg (by omega : 0 ≤ Y0 % 9),
      Int.toNat_of_nonneg (by omega : 0 ≤ Z0 % 3)] at hs3 ht9 hu3
  obtain ⟨h12_2, h32_2, _, _, _, h23_3⟩ := hdiv
  have hs8' : (R.s X0 Y0 Z0) % 8 = 7 := by
    have hd : R.s X0 Y0 Z0 - R.s (X0 % 8) (Y0 % 4) (Z0 % 8) =
        8 * (R.a11 * (X0 / 8) + (R.a12 / 2) * (Y0 / 4) + R.a13 * (Z0 / 8)) := by
      unfold IntMat3.s
      have hx : X0 = 8 * (X0 / 8) + X0 % 8 := by omega
      have hy : Y0 = 4 * (Y0 / 4) + Y0 % 4 := by omega
      have hz : Z0 = 8 * (Z0 / 8) + Z0 % 8 := by omega
      have ha12 : R.a12 = 2 * (R.a12 / 2) := by omega
      linear_combination R.a11 * hx + R.a12 * hy + R.a13 * hz + 4 * (Y0 / 4) * ha12
    omega
  have ht2' : (R.t X0 Y0 Z0) % 2 = 1 := by
    have hd : R.t X0 Y0 Z0 - R.t (X0 % 8) (Y0 % 4) (Z0 % 8) =
        2 * (4 * R.a21 * (X0 / 8) + 2 * R.a22 * (Y0 / 4) + 4 * R.a23 * (Z0 / 8)) := by
      unfold IntMat3.t
      have hx : X0 = 8 * (X0 / 8) + X0 % 8 := by omega
      have hy : Y0 = 4 * (Y0 / 4) + Y0 % 4 := by omega
      have hz : Z0 = 8 * (Z0 / 8) + Z0 % 8 := by omega
      linear_combination R.a21 * hx + R.a22 * hy + R.a23 * hz
    omega
  have hu4' : (R.u X0 Y0 Z0) % 4 = 0 := by
    have hd : R.u X0 Y0 Z0 - R.u (X0 % 8) (Y0 % 4) (Z0 % 8) =
        4 * (2 * R.a31 * (X0 / 8) + 2 * (R.a32 / 2) * (Y0 / 4) + 2 * R.a33 * (Z0 / 8)) := by
      unfold IntMat3.u
      have hx : X0 = 8 * (X0 / 8) + X0 % 8 := by omega
      have hy : Y0 = 4 * (Y0 / 4) + Y0 % 4 := by omega
      have hz : Z0 = 8 * (Z0 / 8) + Z0 % 8 := by omega
      have ha32 : R.a32 = 2 * (R.a32 / 2) := by omega
      linear_combination R.a31 * hx + R.a32 * hy + R.a33 * hz + 4 * (Y0 / 4) * ha32
    omega
  have hs3' : (R.s X0 Y0 Z0) % 3 = 0 := by
    have hd : R.s X0 Y0 Z0 - R.s (X0 % 9) (Y0 % 9) (Z0 % 3) =
        3 * (3 * R.a11 * (X0 / 9) + 3 * R.a12 * (Y0 / 9) + R.a13 * (Z0 / 3)) := by
      unfold IntMat3.s
      have hx : X0 = 9 * (X0 / 9) + X0 % 9 := by omega
      have hy : Y0 = 9 * (Y0 / 9) + Y0 % 9 := by omega
      have hz : Z0 = 3 * (Z0 / 3) + Z0 % 3 := by omega
      linear_combination R.a11 * hx + R.a12 * hy + R.a13 * hz
    omega
  have ht9' : (R.t X0 Y0 Z0) % 9 = 2 := by
    have hd : R.t X0 Y0 Z0 - R.t (X0 % 9) (Y0 % 9) (Z0 % 3) =
        9 * (R.a21 * (X0 / 9) + R.a22 * (Y0 / 9) + (R.a23 / 3) * (Z0 / 3)) := by
      unfold IntMat3.t
      have hx : X0 = 9 * (X0 / 9) + X0 % 9 := by omega
      have hy : Y0 = 9 * (Y0 / 9) + Y0 % 9 := by omega
      have hz : Z0 = 3 * (Z0 / 3) + Z0 % 3 := by omega
      have ha23 : R.a23 = 3 * (R.a23 / 3) := by omega
      linear_combination R.a21 * hx + R.a22 * hy + R.a23 * hz + 3 * (Z0 / 3) * ha23
    omega
  have hu3' : (R.u X0 Y0 Z0) % 3 = 2 := by
    have hd : R.u X0 Y0 Z0 - R.u (X0 % 9) (Y0 % 9) (Z0 % 3) =
        3 * (3 * R.a31 * (X0 / 9) + 3 * R.a32 * (Y0 / 9) + R.a33 * (Z0 / 3)) := by
      unfold IntMat3.u
      have hx : X0 = 9 * (X0 / 9) + X0 % 9 := by omega
      have hy : Y0 = 9 * (Y0 / 9) + Y0 % 9 := by omega
      have hz : Z0 = 3 * (Z0 / 3) + Z0 % 3 := by omega
      linear_combination R.a31 * hx + R.a32 * hy + R.a33 * hz
    omega
  exact subtriple_8_10_11_of_cone hnorm hXnn hYnn hZnn (by omega) (by omega) (by omega)

private def cov11951_c0 : List IntMat3 := [
  ⟨649, 16872, -468, 7788, -703, -5616, 2652, 0, 11033⟩,
  ⟨311, 16872, 1092, 3732, -703, 13104, 6188, 0, -5287⟩,
  ⟨674, 570, 20655, 8385, -1349, -765, 765, 9690, -476⟩,
  ⟨2062, 342, 20385, 8271, -1387, -2475, 765, 9690, -476⟩,
  ⟨1778, 16710, 399, 2475, -749, 13965, 6517, -1330, -3572⟩,
  ⟨3419, 16092, -2232, 2106, 415, 14166, 6384, -2964, -2717⟩,
  ⟨1246, -522, 20577, 1521, 11755, 171, 6749, -1734, -1292⟩,
  ⟨10918, -1998, -8055, 3105, -2035, 13383, 1203, 9546, 1340⟩,
  ⟨9905, -9456, 168, 4632, 9667, -3114, 776, 1764, 11677⟩,
  ⟨10831, -3312, -7752, 3144, -605, 13566, 1384, 9556, -323⟩,
  ⟨2053, -660, 20376, 7986, -3295, -2574, 1920, 9372, -125⟩,
  ⟨4681, 216, 19044, 7452, -3473, -5436, 1812, 9336, -1495⟩,
  ⟨3262, 270, 19911, 1005, 11851, -735, 6587, -1250, -3212⟩,
  ⟨10918, -6498, -2745, 3015, 10925, -2817, 1347, 1254, 11620⟩,
  ⟨5683, 14868, 60, 570, -475, 14592, 6052, -4624, -935⟩,
  ⟨4874, -2670, 18615, 7335, -2851, -6375, 1955, 9350, 476⟩,
  ⟨2182, 16302, 3945, 7449, -893, -6825, 3005, -2470, 10324⟩,
  ⟨10246, -4242, -9303, 2709, 11275, 1239, 2779, -2114, 10628⟩,
  ⟨10246, -8682, 687, 339, 1565, 14499, 3541, 8274, -1588⟩,
  ⟨689, 16848, 1128, 8376, -605, -1794, 824, -596, 11843⟩,
  ⟨5926, 14562, -2247, 2769, -835, 13791, 5549, -4906, -3788⟩,
  ⟨5455, 15024, -792, 7368, -5443, -2634, 1224, -476, 11747⟩,
  ⟨10481, -6144, -6504, 2544, -1123, 13890, 2584, 9044, -323⟩,
  ⟨10831, -6288, -4152, 1656, -605, 14334, 2584, 9044, -323⟩
]
private def cov11951_c1 : List IntMat3 := [
  ⟨-6718, 10950, -10641, -1749, 5875, 12381, 5525, 5678, -1700⟩,
  ⟨-3419, 5004, 18864, 8082, 353, 4254, 408, 9316, -3485⟩,
  ⟨-7699, 12060, -5700, 6450, 7445, -2508, -340, 3128, 11305⟩,
  ⟨7699, 12060, -5700, -6450, 7445, -2508, 340, 3128, 11305⟩,
  ⟨8141, 11124, -6636, 1146, 3787, 13740, -4964, 6664, -1513⟩,
  ⟨-8141, 11124, -6636, -1146, 3787, 13740, 4964, 6664, -1513⟩,
  ⟨11209, 4584, 4476, -2724, 5393, 12180, -884, 8296, -6103⟩,
  ⟨6962, 11850, -8511, 1179, 4925, 13179, -5525, 5678, -1700⟩,
  ⟨4846, 1698, 18807, 5871, 7315, -5529, -4099, 7654, 2132⟩,
  ⟨6430, 12006, -9393, 4617, 1387, 12141, -4429, 6774, 3892⟩,
  ⟨5858, 11850, -10719, 5415, 1349, 11115, -4077, 6870, 4708⟩,
  ⟨7991, 11544, -6084, 2964, 703, 13680, -4524, 7104, 2393⟩,
  ⟨-4289, 5832, 17952, -684, 10925, -5814, 6416, 2076, 3587⟩,
  ⟨-8329, 11544, 4524, 2964, 703, 13680, 4316, 7104, -3353⟩,
  ⟨-8699, 11364, -2784, 522, 3103, 14106, 4712, 6764, -2755⟩,
  ⟨-2821, 16404, -984, 8178, 2753, -1494, 608, 684, 11875⟩,
  ⟨-311, 4248, 20028, 8172, 3007, -576, -1748, 9120, -2983⟩,
  ⟨-7394, 10794, -9471, 6363, 7747, -1659, -1547, 4046, 10540⟩,
  ⟨1246, 522, 20577, -1521, 11755, -171, 6749, 1734, -1292⟩,
  ⟨-6286, 12006, -9681, 6933, 6797, -861, -1547, 4046, 10540⟩,
  ⟨-8878, 11190, 2049, 5361, 8885, -3099, 1475, 922, 11620⟩,
  ⟨-5926, 13074, -8169, -297, 5213, 13161, 5987, 4486, -2260⟩,
  ⟨7226, 12762, -5247, -6723, 7027, -2139, 267, 2830, 11428⟩,
  ⟨-166, 3414, 20271, -6327, 7733, -2109, 4573, 7174, -1700⟩
]
private def cov11951_c2 : List IntMat3 := [
  ⟨-670, 11454, 15177, 8433, 173, 921, -221, -7174, 8092⟩,
  ⟨-670, -11454, 15177, 8433, -173, 921, -221, 7174, 8092⟩,
  ⟨-2066, -11346, 14919, 8319, -1123, 2175, -221, 7174, 8092⟩,
  ⟨-2066, 11346, 14919, 8319, 1123, 2175, -221, -7174, 8092⟩,
  ⟨-2053, -5028, 19440, 8310, 65, 2658, -408, 9316, 3485⟩,
  ⟨8315, -5844, 13032, -942, 9727, 8346, -4896, -4556, 6307⟩,
  ⟨-8315, -5844, 13032, 942, 9727, 8346, 4896, -4556, 6307⟩,
  ⟨-9886, 1098, 11553, 3321, -7685, 9621, 2771, 7446, 6052⟩,
  ⟨10679, -5448, 6468, -3636, -4975, 11724, 884, 8296, 6103⟩,
  ⟨649, 16872, 468, 7788, -703, 5616, -2652, 0, 11033⟩,
  ⟨11201, 792, 7152, -2628, -4013, 13014, -1088, 9180, 3587⟩,
  ⟨-311, 16872, 1092, -3732, -703, 13104, 6188, 0, 5287⟩,
  ⟨-2062, -342, 20385, 8271, -1387, 2475, 765, 9690, 476⟩,
  ⟨-2821, -4068, 19488, -906, 11585, 3234, 6664, 476, 3043⟩,
  ⟨-6962, 11850, 8511, 1179, -4925, 13179, 5525, 5678, 1700⟩,
  ⟨6718, 13902, 1785, 5985, -6365, 6783, -2947, 1946, 10540⟩,
  ⟨8951, -7320, 10380, 3420, 10735, 2508, -3620, 728, 10135⟩,
  ⟨-8690, 1254, 14127, 5643, -1843, 10659, 1099, 9614, 748⟩,
  ⟨-5549, -6684, 16404, -3138, 10747, 3384, 5548, 1824, 6745⟩,
  ⟨5549, -6684, 16404, 3138, 10747, 3384, -5548, 1824, 6745⟩,
  ⟨9454, 9318, 5487, 1107, -6883, 11811, -4123, 5890, 6308⟩,
  ⟨7726, -6318, 13767, -5109, 3355, 10911, 3211, 8626, 532⟩,
  ⟨8101, 12300, 2160, -5550, 6401, 7770, 2280, -4180, 10051⟩,
  ⟨8882, 10410, 5409, -4701, 4205, 11019, 2565, -6878, 7220⟩
]
private def cov11951_c3 : List IntMat3 := [
  ⟨6718, 13902, -1785, -5985, 6365, 6783, 2947, -1946, 10540⟩,
  ⟨8101, -5196, 13824, 5358, 8417, -4674, -2568, 6244, 8035⟩,
  ⟨-6430, 12006, 9393, 4617, -1387, 12141, 4429, 6774, -3892⟩,
  ⟨-5714, 7578, 15633, 4959, 9595, -1539, 4509, -3834, 7732⟩,
  ⟨-4955, 11124, 13008, 5358, 8417, -4674, 4504, -2596, 8477⟩,
  ⟨6209, -5928, 16128, 6396, 7315, -3354, -2736, 6916, 6973⟩,
  ⟨8882, 10410, -5409, 4701, -4205, 11019, -2565, 6878, 7220⟩,
  ⟨8158, -7110, 12369, 4959, 9595, -1539, -3005, 4122, 9500⟩,
  ⟨1490, -1434, 20463, -1407, 11717, 1539, 6749, 1734, -1292⟩,
  ⟨8851, -8700, 8940, 5550, 8251, -4440, -980, 4960, 10151⟩,
  ⟨5450, -5286, 17247, -2943, 9547, 7179, 5651, 5014, -3052⟩,
  ⟨-3821, 13476, 10596, 5106, -2923, 11100, 5036, 5384, -4823⟩,
  ⟨7799, -6840, 13260, 5820, 7999, -4080, -2180, 6080, 8551⟩,
  ⟨-6169, 10944, 11604, 4944, -2527, 11460, 4316, 7144, -3223⟩,
  ⟨4010, -3606, 18993, -2103, 10987, 4461, 6269, 3226, -3052⟩,
  ⟨9289, -8184, 8316, 4884, 9583, -2220, -1716, 3416, 10793⟩,
  ⟨-7991, 9672, 9828, 3588, -2753, 12816, 4212, 7680, -1063⟩,
  ⟨8699, -5484, 12504, 4782, 9343, -3834, -2672, 5196, 8995⟩,
  ⟨8374, 10734, -6729, 4191, -1267, 12615, -3539, 7466, 4652⟩,
  ⟨-3214, 4746, 19071, 3021, 10963, -2565, 6171, -2754, 4148⟩,
  ⟨6386, -3966, 16809, 5091, 9317, -2505, -4091, 5666, 6668⟩,
  ⟨8101, -4020, 14400, 5010, 8801, -4770, -3000, 6180, 7651⟩,
  ⟨6463, 14040, -2736, 3996, -2035, 12654, -4800, 5172, 5795⟩,
  ⟨8546, -3402, 13857, 4137, 9893, -4011, -3443, 5110, 8252⟩
]

private lemma hcov11951_c0 :
    checkCone123B 11951 (1, 0, 0) (1, 1, 0) (1, 0, 1) cov11951_c0 = true := by decide +kernel
private lemma hcov11951_c1 :
    checkCone123B 11951 (0, 1, 0) (1, 1, 0) (0, 1, 1) cov11951_c1 = true := by decide +kernel
private lemma hcov11951_c2 :
    checkCone123B 11951 (0, 0, 1) (1, 0, 1) (0, 1, 1) cov11951_c2 = true := by decide +kernel
private lemma hcov11951_c3 :
    checkCone123B 11951 (1, 1, 0) (1, 0, 1) (0, 1, 1) cov11951_c3 = true := by decide +kernel

/-- **Shared `(8, 10, 11)` Positive-Density Theorem at `D = 11,951 = 17 × 19 × 37`**:
For every `k : ℕ`, `142,826,401 * k + 82,323,549` is a sum `p₈(x) + p₁₀(y) + p₁₁(z)`. -/
theorem subtriple_8_10_11_pos_density_11951 (k : ℕ) :
    ∃ x y z : ℕ, polygonalNumber 8 x + polygonalNumber 10 y + polygonalNumber 11 z =
      142826401 * k + 82323549 := by
  obtain ⟨X, Y, Z, hXYZ⟩ := RegularForm123.regular_1_2_3_of_mod_24 (144 * k + 83) (by omega)
  let X0 : ℤ := |X|
  let Y0 : ℤ := |Y|
  let Z0 : ℤ := |Z|
  have hX0 : 0 ≤ X0 := abs_nonneg X
  have hY0 : 0 ≤ Y0 := abs_nonneg Y
  have hZ0 : 0 ≤ Z0 := abs_nonneg Z
  have hseed : X0 ^ 2 + 2 * Y0 ^ 2 + 3 * Z0 ^ 2 = 144 * (k : ℤ) + 83 := by
    simp only [X0, Y0, Z0, sq_abs]
    push_cast at hXYZ ⊢
    exact hXYZ
  have hn_eq : (11951 : ℤ) ^ 2 * (144 * (k : ℤ) + 83) =
      144 * ((142826401 * k + 82323549 : ℕ) : ℤ) + 227 := by
    push_cast; ring
  by_cases hc0 : Y0 + Z0 ≤ X0
  · exact cone123_sound_vec 11951 (1, 0, 0) (1, 1, 0) (1, 0, 1) cov11951_c0 hcov11951_c0
      (fun R hcone => by
        simp only [hitsCone123B, rayNonneg123B, Bool.and_eq_true, decide_eq_true_eq] at hcone
        obtain ⟨⟨⟨⟨hs1, ht1⟩, hu1⟩, ⟨⟨hs2, ht2⟩, hu2⟩⟩, ⟨⟨hs3, ht3⟩, hu3⟩⟩ := hcone
        refine ⟨?_, ?_, ?_⟩
        · have : R.s X0 Y0 Z0 = (X0 - Y0 - Z0) * R.s 1 0 0 + Y0 * R.s 1 1 0 + Z0 * R.s 1 0 1 := by
            unfold IntMat3.s; ring
          rw [this]; nlinarith
        · have : R.t X0 Y0 Z0 = (X0 - Y0 - Z0) * R.t 1 0 0 + Y0 * R.t 1 1 0 + Z0 * R.t 1 0 1 := by
            unfold IntMat3.t; ring
          rw [this]; nlinarith
        · have : R.u X0 Y0 Z0 = (X0 - Y0 - Z0) * R.u 1 0 0 + Y0 * R.u 1 1 0 + Z0 * R.u 1 0 1 := by
            unfold IntMat3.u; ring
          rw [this]; nlinarith)
      hseed hn_eq
  · by_cases hc1 : X0 + Z0 ≤ Y0
    · exact cone123_sound_vec 11951 (0, 1, 0) (1, 1, 0) (0, 1, 1) cov11951_c1 hcov11951_c1
        (fun R hcone => by
          simp only [hitsCone123B, rayNonneg123B, Bool.and_eq_true, decide_eq_true_eq] at hcone
          obtain ⟨⟨⟨⟨hs1, ht1⟩, hu1⟩, ⟨⟨hs2, ht2⟩, hu2⟩⟩, ⟨⟨hs3, ht3⟩, hu3⟩⟩ := hcone
          refine ⟨?_, ?_, ?_⟩
          · have : R.s X0 Y0 Z0 = (Y0 - X0 - Z0) * R.s 0 1 0 + X0 * R.s 1 1 0 + Z0 * R.s 0 1 1 := by
              unfold IntMat3.s; ring
            rw [this]; nlinarith
          · have : R.t X0 Y0 Z0 = (Y0 - X0 - Z0) * R.t 0 1 0 + X0 * R.t 1 1 0 + Z0 * R.t 0 1 1 := by
              unfold IntMat3.t; ring
            rw [this]; nlinarith
          · have : R.u X0 Y0 Z0 = (Y0 - X0 - Z0) * R.u 0 1 0 + X0 * R.u 1 1 0 + Z0 * R.u 0 1 1 := by
              unfold IntMat3.u; ring
            rw [this]; nlinarith)
        hseed hn_eq
    · by_cases hc2 : X0 + Y0 ≤ Z0
      · exact cone123_sound_vec 11951 (0, 0, 1) (1, 0, 1) (0, 1, 1) cov11951_c2 hcov11951_c2
          (fun R hcone => by
            simp only [hitsCone123B, rayNonneg123B, Bool.and_eq_true, decide_eq_true_eq] at hcone
            obtain ⟨⟨⟨⟨hs1, ht1⟩, hu1⟩, ⟨⟨hs2, ht2⟩, hu2⟩⟩, ⟨⟨hs3, ht3⟩, hu3⟩⟩ := hcone
            refine ⟨?_, ?_, ?_⟩
            · have : R.s X0 Y0 Z0 = (Z0 - X0 - Y0) * R.s 0 0 1 + X0 * R.s 1 0 1 + Y0 * R.s 0 1 1 := by
                unfold IntMat3.s; ring
              rw [this]; nlinarith
            · have : R.t X0 Y0 Z0 = (Z0 - X0 - Y0) * R.t 0 0 1 + X0 * R.t 1 0 1 + Y0 * R.t 0 1 1 := by
                unfold IntMat3.t; ring
              rw [this]; nlinarith
            · have : R.u X0 Y0 Z0 = (Z0 - X0 - Y0) * R.u 0 0 1 + X0 * R.u 1 0 1 + Y0 * R.u 0 1 1 := by
                unfold IntMat3.u; ring
              rw [this]; nlinarith)
          hseed hn_eq
      · exact cone123_sound_vec 11951 (1, 1, 0) (1, 0, 1) (0, 1, 1) cov11951_c3 hcov11951_c3
          (fun R hcone => by
            simp only [hitsCone123B, rayNonneg123B, Bool.and_eq_true, decide_eq_true_eq] at hcone
            obtain ⟨⟨⟨⟨hs1, ht1⟩, hu1⟩, ⟨⟨hs2, ht2⟩, hu2⟩⟩, ⟨⟨hs3, ht3⟩, hu3⟩⟩ := hcone
            refine ⟨?_, ?_, ?_⟩
            · have h2s : 2 * R.s X0 Y0 Z0 = (X0 + Y0 - Z0) * R.s 1 1 0 + (X0 + Z0 - Y0) * R.s 1 0 1 +
                  (Y0 + Z0 - X0) * R.s 0 1 1 := by unfold IntMat3.s; ring
              have hnn : 0 ≤ 2 * R.s X0 Y0 Z0 := by
                rw [h2s]
                exact add_nonneg (add_nonneg (mul_nonneg (by omega) hs1) (mul_nonneg (by omega) hs2))
                  (mul_nonneg (by omega) hs3)
              omega
            · have h2t : 2 * R.t X0 Y0 Z0 = (X0 + Y0 - Z0) * R.t 1 1 0 + (X0 + Z0 - Y0) * R.t 1 0 1 +
                  (Y0 + Z0 - X0) * R.t 0 1 1 := by unfold IntMat3.t; ring
              have hnn : 0 ≤ 2 * R.t X0 Y0 Z0 := by
                rw [h2t]
                exact add_nonneg (add_nonneg (mul_nonneg (by omega) ht1) (mul_nonneg (by omega) ht2))
                  (mul_nonneg (by omega) ht3)
              omega
            · have h2u : 2 * R.u X0 Y0 Z0 = (X0 + Y0 - Z0) * R.u 1 1 0 + (X0 + Z0 - Y0) * R.u 1 0 1 +
                  (Y0 + Z0 - X0) * R.u 0 1 1 := by unfold IntMat3.u; ring
              have hnn : 0 ≤ 2 * R.u X0 Y0 Z0 := by
                rw [h2u]
                exact add_nonneg (add_nonneg (mul_nonneg (by omega) hu1) (mul_nonneg (by omega) hu2))
                  (mul_nonneg (by omega) hu3)
              omega)
          hseed hn_eq

/-! ### Part 2: Shared 3-Prime Smooth Hensel Surjectivity (`p₉ + p₁₂` mod `142,826,401`) -/

private lemma poly9_shift_9b (x t q : ℕ) :
    2 * (polygonalNumber 9 (x + t * q) : ℤ) =
      2 * (polygonalNumber 9 x : ℤ) +
        (t : ℤ) * (q : ℤ) * (14 * (x : ℤ) - 5 + 7 * (t : ℤ) * (q : ℤ)) := by
  have h1 := two_mul_poly_int_9b 9 (x + t * q) (by norm_num)
  have h2 := two_mul_poly_int_9b 9 x (by norm_num)
  norm_num at h1 h2; linarith

private lemma poly12_shift_9b (x t q : ℕ) :
    (polygonalNumber 12 (x + t * q) : ℤ) =
      (polygonalNumber 12 x : ℤ) +
        (t : ℤ) * (q : ℤ) * (10 * (x : ℤ) - 4 + 5 * (t : ℤ) * (q : ℤ)) := by
  have h1 := two_mul_poly_int_9b 12 (x + t * q) (by norm_num)
  have h2 := two_mul_poly_int_9b 12 x (by norm_num)
  norm_num at h1 h2; linarith

private def checkHenselSmooth912 (q : ℕ) : Bool :=
  (List.range q).all fun r =>
    (List.range q).any fun x9 =>
      let p9 := polygonalNumber 9 x9
      let d9 := !(Nat.beq ((14 * x9 + 5 * q - 5) % q) 0)
      (List.range q).any fun x12 =>
        let p12 := polygonalNumber 12 x12
        let d12 := !(Nat.beq ((10 * x12 + 4 * q - 4) % q) 0)
        Nat.beq ((p9 + p12) % q) r && (d9 || d12)

private lemma h_smooth912_17 : checkHenselSmooth912 17 = true := by decide +kernel
private lemma h_smooth912_19 : checkHenselSmooth912 19 = true := by decide +kernel
private lemma h_smooth912_37 : checkHenselSmooth912 37 = true := by decide +kernel

private lemma hensel_lift_sq_912 (q : ℕ) (hq : Nat.Prime q) (hq2 : 2 < q)
    (hsmooth : checkHenselSmooth912 q = true) (r : ℕ) :
    ∃ x9 x12 : ℕ, x9 < q ^ 2 ∧ x12 < q ^ 2 ∧
      (polygonalNumber 9 x9 + polygonalNumber 12 x12) % q ^ 2 = r % q ^ 2 := by
  have hrq : r % q < q := Nat.mod_lt r (by omega)
  unfold checkHenselSmooth912 at hsmooth
  rw [List.all_eq_true] at hsmooth
  have h1 := hsmooth (r % q) (List.mem_range.mpr hrq)
  rw [List.any_eq_true] at h1
  obtain ⟨x9, hx9_mem, h2⟩ := h1
  have hx9 : x9 < q := List.mem_range.mp hx9_mem
  rw [List.any_eq_true] at h2
  obtain ⟨x12, hx12_mem, h3⟩ := h2
  have hx12 : x12 < q := List.mem_range.mp hx12_mem
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Bool.not_eq_true'] at h3
  obtain ⟨hmod_q, hd⟩ := h3
  have hq_pos : 0 < q := by omega
  set Q : ℕ := q ^ 2 with hQ_def
  have hQ_pos : 0 < Q := by positivity
  set s0 : ℕ := polygonalNumber 9 x9 + polygonalNumber 12 x12 with hs0_def
  set diff : ℕ := (r % Q + Q - s0 % Q) % Q with hdiff_def
  have hs0_lt : s0 % Q < Q := Nat.mod_lt s0 hQ_pos
  have hr_lt : r % Q < Q := Nat.mod_lt r hQ_pos
  have hdiff_mod_q : diff % q = 0 := by
    have hdvd : q ∣ Q := ⟨q, by rw [hQ_def]; ring⟩
    have h1' : (r % Q) % q = r % q := Nat.mod_mod_of_dvd r hdvd
    have h2' : (s0 % Q) % q = s0 % q := Nat.mod_mod_of_dvd s0 hdvd
    have hsub_z : (q : ℤ) ∣ ((r % Q + Q - s0 % Q : ℕ) : ℤ) := by
      have hcast : ((r % Q + Q - s0 % Q : ℕ) : ℤ) =
          ((r % Q : ℕ) : ℤ) + (Q : ℤ) - ((s0 % Q : ℕ) : ℤ) := by omega
      rw [hcast]
      have hd_r : (q : ℤ) ∣ ((r % Q : ℕ) : ℤ) - ((r % q : ℕ) : ℤ) :=
        ⟨((r % Q) / q : ℕ), by
          have := Nat.div_add_mod (r % Q) q; rw [h1'] at this
          have hz : (q : ℤ) * ((r % Q) / q : ℕ) + ((r % q : ℕ) : ℤ) = ((r % Q : ℕ) : ℤ) := by
            exact_mod_cast this
          linarith⟩
      have hd_s : (q : ℤ) ∣ ((s0 % Q : ℕ) : ℤ) - ((s0 % q : ℕ) : ℤ) :=
        ⟨((s0 % Q) / q : ℕ), by
          have := Nat.div_add_mod (s0 % Q) q; rw [h2'] at this
          have hz : (q : ℤ) * ((s0 % Q) / q : ℕ) + ((s0 % q : ℕ) : ℤ) = ((s0 % Q : ℕ) : ℤ) := by
            exact_mod_cast this
          linarith⟩
      have hd_Q : (q : ℤ) ∣ (Q : ℤ) := ⟨(q : ℤ), by rw [hQ_def]; push_cast; ring⟩
      have heq_sub : ((r % Q : ℕ) : ℤ) + (Q : ℤ) - ((s0 % Q : ℕ) : ℤ) =
          (((r % Q : ℕ) : ℤ) - ((r % q : ℕ) : ℤ)) - (((s0 % Q : ℕ) : ℤ) - ((s0 % q : ℕ) : ℤ)) +
          (Q : ℤ) := by rw [hmod_q]; ring
      rw [heq_sub]; exact dvd_add (dvd_sub hd_r hd_s) hd_Q
    have hd_nat : q ∣ (r % Q + Q - s0 % Q) := by exact_mod_cast hsub_z
    calc diff % q = ((r % Q + Q - s0 % Q) % Q) % q := rfl
      _ = (r % Q + Q - s0 % Q) % q := Nat.mod_mod_of_dvd _ hdvd
      _ = 0 := Nat.mod_eq_zero_of_dvd hd_nat
  set k : ℕ := diff / q
  have hk_eq : k * q = diff := by
    have := Nat.div_add_mod diff q; rw [hdiff_mod_q, add_zero, mul_comm] at this; exact this
  have hs0_add_diff : (s0 + diff) % Q = r % Q := by
    have hdiff_mod : (s0 + diff) % Q = (s0 % Q + (r % Q + Q - s0 % Q)) % Q := by
      dsimp only [diff]
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    rw [hdiff_mod]
    have hsum : s0 % Q + (r % Q + Q - s0 % Q) = r % Q + Q := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
  have : Fact (Nat.Prime q) := ⟨hq⟩
  rcases hd with hd9 | hd12
  · have hder_nz : (14 * x9 + 5 * q - 5) % q ≠ 0 := by intro h0; simp [h0] at hd9
    set a : ℕ := (14 * x9 + 5 * q - 5) % q
    have ha_nz : (a : ZMod q) ≠ 0 := by
      intro h0
      exact hder_nz (by have hd := (ZMod.natCast_eq_zero_iff a q).mp h0; exact Nat.eq_zero_of_dvd_of_lt hd (Nat.mod_lt _ hq_pos))
    let tz : ZMod q := (2 * (k : ZMod q)) * (a : ZMod q)⁻¹
    let t : ℕ := tz.val
    have ht_lt : t < q := ZMod.val_lt tz
    have hx9'_lt : x9 + t * q < Q := by
      have h1 : x9 ≤ q - 1 := by omega
      have h2 : t ≤ q - 1 := by omega
      have h3 : x9 + t * q ≤ (q - 1) + (q - 1) * q := by nlinarith
      rw [hQ_def]; nlinarith
    have hx12_lt : x12 < Q := by rw [hQ_def]; nlinarith
    have hcong : (q : ℤ) ∣ (t : ℤ) * (14 * (x9 : ℤ) - 5) - 2 * (k : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have ha_eq : (14 * (x9 : ZMod q) - 5 : ZMod q) = (a : ZMod q) := by
        have hsub : 14 * (x9 : ℤ) - 5 = ((14 * x9 + 5 * q - 5 : ℕ) : ℤ) - 5 * (q : ℤ) := by omega
        have hz : ((14 * (x9 : ℤ) - 5 : ℤ) : ZMod q) =
            (((14 * x9 + 5 * q - 5 : ℕ) : ℤ) - 5 * (q : ℤ) : ZMod q) := by rw [hsub]; push_cast; rfl
        have hq0 : (q : ZMod q) = 0 := ZMod.natCast_self q
        simpa [a, hq0, ZMod.natCast_mod] using hz
      push_cast; rw [ha_eq]
      have ht_eq : (t : ZMod q) = tz := ZMod.natCast_zmod_val tz
      rw [ht_eq]; dsimp [tz]; field_simp [ha_nz]; ring
    obtain ⟨m, hm⟩ := hcong
    have hshift := poly9_shift_9b x9 t q
    have hQ_dvd_2 : (Q : ℤ) ∣ 2 * (((polygonalNumber 9 (x9 + t * q) + polygonalNumber 12 x12 : ℕ) : ℤ) -
        ((s0 + diff : ℕ) : ℤ)) := by
      refine ⟨m + 7 * (t : ℤ) ^ 2, ?_⟩
      have hQeq : (Q : ℤ) = (q : ℤ) * (q : ℤ) := by rw [hQ_def]; push_cast; ring
      have hkz : (k : ℤ) * (q : ℤ) = (diff : ℤ) := by exact_mod_cast hk_eq
      rw [hs0_def]; push_cast; rw [hQeq]
      linear_combination hshift + (q : ℤ) * hm + 2 * hkz
    have hcop_Q2 : IsCoprime (Q : ℤ) 2 := by
      have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
      have hQ_odd : Q % 2 = 1 := by rw [hQ_def, sq, Nat.mul_mod, hq_odd]
      have hcop : Nat.Coprime Q 2 := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm, hQ_odd]; decide
      exact hcop.isCoprime
    have hQ_dvd : (Q : ℤ) ∣ ((polygonalNumber 9 (x9 + t * q) + polygonalNumber 12 x12 : ℕ) : ℤ) -
        ((s0 + diff : ℕ) : ℤ) :=
      hcop_Q2.dvd_of_dvd_mul_left hQ_dvd_2
    refine ⟨x9 + t * q, x12, hx9'_lt, hx12_lt, ?_⟩
    obtain ⟨c, hc⟩ := hQ_dvd
    have hz : ((polygonalNumber 9 (x9 + t * q) + polygonalNumber 12 x12 : ℕ) : ℤ) % (Q : ℤ) =
        ((s0 + diff : ℕ) : ℤ) % (Q : ℤ) := by
      have : ((polygonalNumber 9 (x9 + t * q) + polygonalNumber 12 x12 : ℕ) : ℤ) =
          ((s0 + diff : ℕ) : ℤ) + (Q : ℤ) * c := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have hnat : (polygonalNumber 9 (x9 + t * q) + polygonalNumber 12 x12) % Q = (s0 + diff) % Q := by
      exact_mod_cast hz
    rw [hnat, hs0_add_diff]
  · have hder_nz : (10 * x12 + 4 * q - 4) % q ≠ 0 := by intro h0; simp [h0] at hd12
    set a : ℕ := (10 * x12 + 4 * q - 4) % q
    have ha_nz : (a : ZMod q) ≠ 0 := by
      intro h0
      exact hder_nz (by have hd := (ZMod.natCast_eq_zero_iff a q).mp h0; exact Nat.eq_zero_of_dvd_of_lt hd (Nat.mod_lt _ hq_pos))
    let tz : ZMod q := (k : ZMod q) * (a : ZMod q)⁻¹
    let t : ℕ := tz.val
    have ht_lt : t < q := ZMod.val_lt tz
    have hx9_lt : x9 < Q := by rw [hQ_def]; nlinarith
    have hx12'_lt : x12 + t * q < Q := by
      have h1 : x12 ≤ q - 1 := by omega
      have h2 : t ≤ q - 1 := by omega
      have h3 : x12 + t * q ≤ (q - 1) + (q - 1) * q := by nlinarith
      rw [hQ_def]; nlinarith
    have hcong : (q : ℤ) ∣ (t : ℤ) * (10 * (x12 : ℤ) - 4) - (k : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have ha_eq : (10 * (x12 : ZMod q) - 4 : ZMod q) = (a : ZMod q) := by
        have hsub : 10 * (x12 : ℤ) - 4 = ((10 * x12 + 4 * q - 4 : ℕ) : ℤ) - 4 * (q : ℤ) := by omega
        have hz : ((10 * (x12 : ℤ) - 4 : ℤ) : ZMod q) =
            (((10 * x12 + 4 * q - 4 : ℕ) : ℤ) - 4 * (q : ℤ) : ZMod q) := by rw [hsub]; push_cast; rfl
        have hq0 : (q : ZMod q) = 0 := ZMod.natCast_self q
        simpa [a, hq0, ZMod.natCast_mod] using hz
      push_cast; rw [ha_eq]
      have ht_eq : (t : ZMod q) = tz := ZMod.natCast_zmod_val tz
      rw [ht_eq]; dsimp [tz]; field_simp [ha_nz]; ring
    obtain ⟨m, hm⟩ := hcong
    have hshift := poly12_shift_9b x12 t q
    have hQ_dvd : (Q : ℤ) ∣ ((polygonalNumber 9 x9 + polygonalNumber 12 (x12 + t * q) : ℕ) : ℤ) -
        ((s0 + diff : ℕ) : ℤ) := by
      refine ⟨m + 5 * (t : ℤ) ^ 2, ?_⟩
      have hQeq : (Q : ℤ) = (q : ℤ) * (q : ℤ) := by rw [hQ_def]; push_cast; ring
      have hkz : (k : ℤ) * (q : ℤ) = (diff : ℤ) := by exact_mod_cast hk_eq
      rw [hs0_def]; push_cast; rw [hQeq]
      linear_combination hshift + (q : ℤ) * hm + hkz
    refine ⟨x9, x12 + t * q, hx9_lt, hx12'_lt, ?_⟩
    obtain ⟨c, hc⟩ := hQ_dvd
    have hz : ((polygonalNumber 9 x9 + polygonalNumber 12 (x12 + t * q) : ℕ) : ℤ) % (Q : ℤ) =
        ((s0 + diff : ℕ) : ℤ) % (Q : ℤ) := by
      have : ((polygonalNumber 9 x9 + polygonalNumber 12 (x12 + t * q) : ℕ) : ℤ) =
          ((s0 + diff : ℕ) : ℤ) + (Q : ℤ) * c := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have hnat : (polygonalNumber 9 x9 + polygonalNumber 12 (x12 + t * q)) % Q = (s0 + diff) % Q := by
      exact_mod_cast hz
    rw [hnat, hs0_add_diff]

/-- **Shared 3-Prime Smooth Hensel Surjectivity Theorem**:
`p₉(x) + p₁₂(y)` hits every residue class mod `142,826,401 = 17² × 19² × 37²`. -/
theorem poly9_add_poly12_surj_mod_142826401 (r : ℕ) :
    ∃ x y : ℕ, x < 142826401 ∧ y < 142826401 ∧
      (polygonalNumber 9 x + polygonalNumber 12 y) % 142826401 = r % 142826401 := by
  obtain ⟨a1, b1, _, _, h1⟩ := hensel_lift_sq_912 17 (by decide) (by decide) h_smooth912_17 r
  obtain ⟨a2, b2, _, _, h2⟩ := hensel_lift_sq_912 19 (by decide) (by decide) h_smooth912_19 r
  obtain ⟨a3, b3, _, _, h3⟩ := hensel_lift_sq_912 37 (by decide) (by decide) h_smooth912_37 r
  have h12_cop : Nat.Coprime 289 361 := by decide
  let cx12 := Nat.chineseRemainder h12_cop a1 a2
  let cy12 := Nat.chineseRemainder h12_cop b1 b2
  have h123_cop : Nat.Coprime (289 * 361) 1369 := by decide
  let cx := Nat.chineseRemainder h123_cop cx12.val a3
  let cy := Nat.chineseRemainder h123_cop cy12.val b3
  set x := cx.val % 142826401
  set y := cy.val % 142826401
  have hM : 289 * 361 * 1369 = 142826401 := by norm_num
  have hmod_poly : ∀ (k u v m : ℕ), 2 ≤ k → m % 2 = 1 → u ≡ v [MOD m] →
      polygonalNumber k u % m = polygonalNumber k v % m := by
    intro k u v m hk hodd huv
    have hd : (m : ℤ) ∣ (u : ℤ) - (v : ℤ) := by
      have := (Nat.modEq_iff_dvd.mp huv)
      obtain ⟨c, hc⟩ := this
      exact ⟨-c, by linarith⟩
    have h2 : (m : ℤ) ∣ 2 * ((polygonalNumber k u : ℤ) - (polygonalNumber k v : ℤ)) := by
      have hu := two_mul_poly_int_9b k u hk
      have hv := two_mul_poly_int_9b k v hk
      obtain ⟨c, hc⟩ := hd
      refine ⟨c * (((k : ℤ) - 2) * ((u : ℤ) + (v : ℤ) - 1) + 2), ?_⟩
      linear_combination hu - hv + (((k : ℤ) - 2) * ((u : ℤ) + (v : ℤ) - 1) + 2) * hc
    have hcop2 : IsCoprime (m : ℤ) 2 := by
      have : Nat.Coprime m 2 := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm, hodd]; decide
      exact this.isCoprime
    have hdvd : (m : ℤ) ∣ (polygonalNumber k u : ℤ) - (polygonalNumber k v : ℤ) :=
      hcop2.dvd_of_dvd_mul_left h2
    obtain ⟨c, hc⟩ := hdvd
    have hz : (polygonalNumber k u : ℤ) % (m : ℤ) = (polygonalNumber k v : ℤ) % (m : ℤ) := by
      have : (polygonalNumber k u : ℤ) = (polygonalNumber k v : ℤ) + (m : ℤ) * c := by linarith
      rw [this, Int.add_mul_emod_self_left]
    exact_mod_cast hz
  have hx1 : x ≡ a1 [MOD 289] := by
    have hd : 289 ∣ 142826401 := by norm_num
    exact (Nat.mod_modEq cy.val 142826401 |> fun _ =>
      (Nat.ModEq.of_dvd hd (Nat.mod_modEq cx.val 142826401))).trans
      ((Nat.ModEq.of_dvd (by norm_num : 289 ∣ 289 * 361) cx.property.1).trans cx12.property.1)
  have hx2 : x ≡ a2 [MOD 361] :=
    (Nat.ModEq.of_dvd (by norm_num : 361 ∣ 142826401) (Nat.mod_modEq cx.val 142826401)).trans
      ((Nat.ModEq.of_dvd (by norm_num : 361 ∣ 289 * 361) cx.property.1).trans cx12.property.2)
  have hx3 : x ≡ a3 [MOD 1369] :=
    (Nat.ModEq.of_dvd (by norm_num : 1369 ∣ 142826401) (Nat.mod_modEq cx.val 142826401)).trans cx.property.2
  have hy1 : y ≡ b1 [MOD 289] :=
    (Nat.ModEq.of_dvd (by norm_num : 289 ∣ 142826401) (Nat.mod_modEq cy.val 142826401)).trans
      ((Nat.ModEq.of_dvd (by norm_num : 289 ∣ 289 * 361) cy.property.1).trans cy12.property.1)
  have hy2 : y ≡ b2 [MOD 361] :=
    (Nat.ModEq.of_dvd (by norm_num : 361 ∣ 142826401) (Nat.mod_modEq cy.val 142826401)).trans
      ((Nat.ModEq.of_dvd (by norm_num : 361 ∣ 289 * 361) cy.property.1).trans cy12.property.2)
  have hy3 : y ≡ b3 [MOD 1369] :=
    (Nat.ModEq.of_dvd (by norm_num : 1369 ∣ 142826401) (Nat.mod_modEq cy.val 142826401)).trans cy.property.2
  have hm1 : (polygonalNumber 9 x + polygonalNumber 12 y) ≡ r [MOD 289] := by
    rw [Nat.ModEq, Nat.add_mod, hmod_poly 9 x a1 289 (by norm_num) (by norm_num) hx1,
      hmod_poly 12 y b1 289 (by norm_num) (by norm_num) hy1, ← Nat.add_mod]
    simpa using h1
  have hm2 : (polygonalNumber 9 x + polygonalNumber 12 y) ≡ r [MOD 361] := by
    rw [Nat.ModEq, Nat.add_mod, hmod_poly 9 x a2 361 (by norm_num) (by norm_num) hx2,
      hmod_poly 12 y b2 361 (by norm_num) (by norm_num) hy2, ← Nat.add_mod]
    simpa using h2
  have hm3 : (polygonalNumber 9 x + polygonalNumber 12 y) ≡ r [MOD 1369] := by
    rw [Nat.ModEq, Nat.add_mod, hmod_poly 9 x a3 1369 (by norm_num) (by norm_num) hx3,
      hmod_poly 12 y b3 1369 (by norm_num) (by norm_num) hy3, ← Nat.add_mod]
    simpa using h3
  have hm12 : (polygonalNumber 9 x + polygonalNumber 12 y) ≡ r [MOD 289 * 361] :=
    (Nat.modEq_and_modEq_iff_modEq_mul h12_cop).mp ⟨hm1, hm2⟩
  have hm123 : (polygonalNumber 9 x + polygonalNumber 12 y) ≡ r [MOD 142826401] := by
    rw [← hM]; exact (Nat.modEq_and_modEq_iff_modEq_mul h123_cop).mp ⟨hm12, hm3⟩
  exact ⟨x, y, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), hm123⟩

private lemma fiveVar_8_9_10_11_12_ge_N0 (n : ℕ) (hn : 173400000000000000 ≤ n) :
    ∃ x8 x9 x10 x11 x12 : ℕ,
      polygonalNumber 8 x8 + polygonalNumber 9 x9 + polygonalNumber 10 x10 +
      polygonalNumber 11 x11 + polygonalNumber 12 x12 = n := by
  let r : ℕ := (n + 142826401 - 82323549) % 142826401
  obtain ⟨x9, x12, hx9, hx12, hmod⟩ := poly9_add_poly12_surj_mod_142826401 r
  have hp9_bd : polygonalNumber 9 x9 ≤ polygonalNumber 9 142826400 := by
    unfold polygonalNumber
    exact Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))) (by omega)
  have hp12_bd : polygonalNumber 12 x12 ≤ polygonalNumber 12 142826400 := by
    unfold polygonalNumber
    exact Nat.add_le_add (Nat.mul_le_mul_left 10 (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))) (by omega)
  have hsum_bd : polygonalNumber 9 142826400 + polygonalNumber 12 142826400 + 82323549 ≤ 173400000000000000 := by
    norm_num [polygonalNumber]
  have hle : polygonalNumber 9 x9 + polygonalNumber 12 x12 + 82323549 ≤ n := by omega
  set rem := n - (polygonalNumber 9 x9 + polygonalNumber 12 x12)
  have hdvd : 142826401 ∣ (rem - 82323549) := by
    have hrem_eq : rem = n - (polygonalNumber 9 x9 + polygonalNumber 12 x12) := rfl
    have h1 : (polygonalNumber 9 x9 + polygonalNumber 12 x12 + 82323549) % 142826401 = n % 142826401 := by
      rw [Nat.add_mod, hmod, ← Nat.add_mod]
      dsimp [r]; omega
    omega
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨x8, x10, x11, h81011⟩ := subtriple_8_10_11_pos_density_11951 k
  exact ⟨x8, x9, x10, x11, x12, by omega⟩

/-! ### Part 3: Compact Packed Witness Bases, `poly_step_cover`, and Complete `m = 6, 7` -/

private lemma poly_step_cover_9b (P : ℕ → Prop) (k L U X : ℕ)
    (hk : 2 ≤ k) (hstep : (k - 2) * (X - 1) + 1 ≤ U - L)
    (hbase : ∀ n, L ≤ n → n ≤ U → P n)
    (n : ℕ) (hn1 : L ≤ n) (hn2 : n ≤ polygonalNumber k X + U) :
    ∃ x : ℕ, x ≤ X ∧ polygonalNumber k x ≤ n ∧ P (n - polygonalNumber k x) := by
  by_cases h0 : n ≤ U
  · exact ⟨0, by omega, by simp [polygonalNumber], by simpa [polygonalNumber] using hbase n hn1 h0⟩
  · have hex : ∃ t : ℕ, t ≤ X ∧ n - polygonalNumber k t ≤ U :=
      ⟨X, le_refl X, by omega⟩
    set t := Nat.find hex with ht_def
    obtain ⟨htX, htle⟩ := Nat.find_spec hex
    rw [← ht_def] at htX htle
    have ht_pos : 1 ≤ t := by
      by_contra h
      have ht0 : t = 0 := by omega
      rw [ht0] at htle; simp [polygonalNumber] at htle; omega
    have hprev : U < n - polygonalNumber k (t - 1) := by
      by_contra hle; push Not at hle
      exact Nat.find_min hex (by rw [← ht_def]; omega) ⟨by omega, hle⟩
    have hdiff : polygonalNumber k t - polygonalNumber k (t - 1) = (k - 2) * (t - 1) + 1 := by
      have hz1 := two_mul_poly_int_9b k t hk
      have hz2 := two_mul_poly_int_9b k (t - 1) hk
      rw [Int.ofNat_sub ht_pos] at hz2
      push_cast at hz2
      have hsub_z : (polygonalNumber k t : ℤ) - (polygonalNumber k (t - 1) : ℤ) =
          ((k : ℤ) - 2) * ((t : ℤ) - 1) + 1 := by linarith [hz1, hz2]
      have hrhs : (((k - 2) * (t - 1) + 1 : ℕ) : ℤ) = ((k : ℤ) - 2) * ((t : ℤ) - 1) + 1 := by
        push_cast
        rw [Int.ofNat_sub hk, Int.ofNat_sub ht_pos]
        push_cast; ring
      have hle_p : polygonalNumber k (t - 1) ≤ polygonalNumber k t := by
        have : 0 ≤ (((k - 2) * (t - 1) + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
        omega
      have hcast : ((polygonalNumber k t - polygonalNumber k (t - 1) : ℕ) : ℤ) =
          (((k - 2) * (t - 1) + 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_sub hle_p, hsub_z, hrhs]
      exact_mod_cast hcast
    have hstep_t : polygonalNumber k t - polygonalNumber k (t - 1) ≤ U - L :=
      hdiff ▸ le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (k - 2) (by omega)) 1) hstep
    have hlow : L ≤ n - polygonalNumber k t := by omega
    have hp_le_n : polygonalNumber k t ≤ n := by omega
    exact ⟨t, htX, hp_le_n, hbase _ hlow htle⟩

private def check4Var781011 : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, w :: ws =>
      let a := w % 128
      let b := (w / 128) % 128
      let c := (w / 16384) % 128
      let d := w / 2097152
      Nat.beq (polygonalNumber 7 a + polygonalNumber 8 b + polygonalNumber 10 c + polygonalNumber 11 d) cur &&
      check4Var781011 (cur + 1) ws

private def check3Var81011 : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, w :: ws =>
      let a := w % 128
      let b := (w / 128) % 128
      let c := w / 16384
      Nat.beq (polygonalNumber 8 a + polygonalNumber 10 b + polygonalNumber 11 c) cur &&
      check3Var81011 (cur + 1) ws

private def check4Var891011 : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, w :: ws =>
      let a := w % 128
      let b := (w / 128) % 128
      let c := (w / 16384) % 128
      let d := w / 2097152
      Nat.beq (polygonalNumber 8 a + polygonalNumber 9 b + polygonalNumber 10 c + polygonalNumber 11 d) cur &&
      check4Var891011 (cur + 1) ws

private def FourVar781011 (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, polygonalNumber 7 a + polygonalNumber 8 b + polygonalNumber 10 c + polygonalNumber 11 d = n

private def ThreeVar81011 (n : ℕ) : Prop :=
  ∃ a b c : ℕ, polygonalNumber 8 a + polygonalNumber 10 b + polygonalNumber 11 c = n

private def FourVar891011 (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, polygonalNumber 8 a + polygonalNumber 9 b + polygonalNumber 10 c + polygonalNumber 11 d = n

private lemma fourVar781011_of_check (ws : List ℕ) (start n : ℕ)
    (hchk : check4Var781011 start ws = true) (h1 : start ≤ n) (h2 : n < start + ws.length) :
    FourVar781011 n := by
  induction ws generalizing start with
  | nil => simp at h2; omega
  | cons w ws ih =>
      simp only [check4Var781011, Bool.and_eq_true, Nat.beq_eq] at hchk
      by_cases heq : n = start
      · subst heq; exact ⟨w % 128, (w / 128) % 128, (w / 16384) % 128, w / 2097152, hchk.1⟩
      · exact ih (start + 1) hchk.2 (by omega) (by simp at h2; omega)

private lemma threeVar81011_of_check (ws : List ℕ) (start n : ℕ)
    (hchk : check3Var81011 start ws = true) (h1 : start ≤ n) (h2 : n < start + ws.length) :
    ThreeVar81011 n := by
  induction ws generalizing start with
  | nil => simp at h2; omega
  | cons w ws ih =>
      simp only [check3Var81011, Bool.and_eq_true, Nat.beq_eq] at hchk
      by_cases heq : n = start
      · subst heq; exact ⟨w % 128, (w / 128) % 128, w / 16384, hchk.1⟩
      · exact ih (start + 1) hchk.2 (by omega) (by simp at h2; omega)

private lemma fourVar891011_of_check (ws : List ℕ) (start n : ℕ)
    (hchk : check4Var891011 start ws = true) (h1 : start ≤ n) (h2 : n < start + ws.length) :
    FourVar891011 n := by
  induction ws generalizing start with
  | nil => simp at h2; omega
  | cons w ws ih =>
      simp only [check4Var891011, Bool.and_eq_true, Nat.beq_eq] at hchk
      by_cases heq : n = start
      · subst heq; exact ⟨w % 128, (w / 128) % 128, (w / 16384) % 128, w / 2097152, hchk.1⟩
      · exact ih (start + 1) hchk.2 (by omega) (by simp at h2; omega)

private lemma conjecture2At6_of_six (x0 x1 x2 x3 x4 x5 n : ℕ)
    (h : polygonalNumber 7 x0 + polygonalNumber 8 x1 + polygonalNumber 9 x2 +
         polygonalNumber 10 x3 + polygonalNumber 11 x4 + polygonalNumber 12 x5 = n) :
    Conjecture2At 6 n := by
  refine ⟨![x0, x1, x2, x3, x4, x5], ?_⟩
  simp [Fin.sum_univ_six]; omega

private lemma conjecture2At7_of_seven (x0 x1 x2 x3 x4 x5 x6 n : ℕ)
    (h : polygonalNumber 8 x0 + polygonalNumber 9 x1 + polygonalNumber 10 x2 +
         polygonalNumber 11 x3 + polygonalNumber 12 x4 + polygonalNumber 13 x5 +
         polygonalNumber 14 x6 = n) :
    Conjecture2At 7 n := by
  refine ⟨![x0, x1, x2, x3, x4, x5, x6], ?_⟩
  simp [Fin.sum_univ_seven]; omega

private def c6f4_0 : List ℕ := [
  2, 256, 2097408, 32768, 4194304, 4210688, 4210816, 4210817, 258, 2097410, 32770, 33024, 4194560, 4210944, 4227072, 4227200,
  2113920, 2113921, 33026, 4194562, 49152, 2146304, 2146432, 6291456, 6307840, 6307968, 4211072, 4211073, 49408, 2146560, 2146561, 4243456,
  4243584, 6324224, 6324352, 4227456, 4227457, 32772, 4243458, 4243712, 4243713, 6324480, 2146688, 33280, 6291840, 65536, 2162688, 2162816,
  2162817, 2146690, 6340608, 8388608, 8404992, 8405120, 2162944, 2162945, 4259840, 4259968, 6340864, 8388864, 8405248, 8421376, 8421504, 6291968,
  4260096, 4260097, 65920, 2163072, 33408, 8421632, 4211328, 6340992, 8388992, 8405376, 8405377, 6356992, 6357120, 4260224, 8437760, 2179072,
  2179200, 2179201, 8421760, 6357248, 6357249, 66048, 8438016, 2179328, 10485760, 10502144, 10502272, 8389120, 8405504, 8405505, 2179330, 10485762,
  10486016, 10502400, 10518528, 10518656, 2179456, 8421888, 8421889, 8454144, 8454272, 8454273, 10518784, 10518785, 6373376, 6373504, 10502528, 8454400,
  8454401, 10518786, 10486019, 10534912, 10535040, 8405632, 8438272, 98304, 2195456, 2195584, 2195585, 10535168, 8454528, 8454529, 8422016, 98560,
  2195712, 6373760, 4292608, 4292736, 4292737, 8422018, 12582912, 12599296, 8470528, 8470656, 4292864, 4292865, 10551296, 10551424, 12583168, 12599552,
  12615680, 12615808, 6341376, 8389376, 10551552, 6389760, 6389888, 4292992, 12615936, 10486400, 10502784, 12583296, 12599680, 6390016, 6390017, 98816,
  2195968, 12632064, 12632192, 10519168, 4244352, 12616064, 6325120, 6325121, 114688, 2211840, 2211968, 6357760, 6357761, 10567680, 10567808, 12599808,
  114944, 8486912, 8487040, 4308992, 4309120, 10567936, 12632448, 6341504, 12616192, 8487168, 12648448, 12648576, 12648577, 14680064, 14696448, 14696576,
  14696577, 12648450, 12648704, 4293248, 50176, 14680320, 6406144, 14712832, 14712960, 12632576, 12632577, 50178, 6374144, 10551936, 6406400, 14713088,
  115200, 2212352, 14680448, 14696832, 2179968, 10568192, 10584064, 10584192, 14729216, 14729344, 1152, 12664832, 12664960, 10486656, 10584320, 10584321,
  14729472, 131072, 8503296, 8503424, 8406016, 14680576, 14696960, 12600064, 8471296, 131328, 8503552, 10584448, 4325376, 4325504, 6406656, 14713344,
  12665216, 14745600, 14745728, 14745729, 4325632, 6390528, 131456, 8503680, 10535808, 14745856, 14745857, 12649088, 99200, 16777216, 16793600, 6422528,
  6422656, 4325760, 6325376, 12665344, 12681216, 12681344, 16793856, 16809984, 16810112, 131584, 8503808, 12583808, 12681472, 10568448, 66688, 16810240,
  16810241, 8487680, 14761984, 14762112, 6422912, 12616576, 12616577, 10584704, 16826368, 16826496, 14762240, 8519680, 8519808, 14680832, 14697216, 14697217,
  16826624, 16826625, 147456, 2244608, 2244736, 16777728, 16794112, 14762368, 2196480, 2196481, 147712, 2244864, 12681728, 4341760, 4341888, 16810496,
  8520064, 16842752, 16842880, 16842881, 4341762, 12697600, 12697728, 147840, 2244992, 16843008, 14762496, 14778368, 14778496, 12697856, 16777856, 16794240,
  10616832, 10616960, 4342144, 14778624, 14778625, 12681856, 18874368, 18890752, 18890880, 18890881, 12697984, 2245120, 4326144, 6374528, 18874624, 18891008,
  18907136, 18907264, 16859136, 16859264, 10536064, 10617216, 10617217, 18907138, 18907392, 16843264, 16859392, 18874752, 8536064, 8536192, 16794368, 6423296,
  12665728, 18923520, 18923648, 14778880, 8536320, 18907520, 131968, 16859520, 10617344, 18923776, 12649472, 163840, 14794752, 14794880, 12713984, 12714112,
  10487040, 8536448, 16843392, 164096, 14795008, 14795009, 4358144, 4358272, 18907648, 18907649, 18939904, 16875520, 16875648, 16875649, 4358400, 8455424,
  164224, 10633216, 10633344, 16875776, 8536576, 8536577, 10585088, 18875008, 18891392, 6455296, 6455424, 4358528, 16810880, 4342528, 10568832, 18940288,
  16875904, 6455552, 8504320, 164352, 14795264, 12698368, 10633600, 14762880, 20971520, 20987904, 20988032, 18956288, 18956416, 8536704, 6455680, 14697600,
  20971776, 20988160, 21004288, 21004416, 10552576, 14811136, 14811264, 18891520, 2245504, 10633728, 21004544, 21004545, 16891904, 16892032, 20988288, 12730368,
  12730496, 6455808, 16859904, 21020672, 21020800, 21020801, 16843648, 12730624, 12730625, 14730368, 14811520, 21020928, 180224, 2277376, 2277504, 2277505,
  20972032, 16892288, 10633856, 18956800, 18972672, 18972800, 2164224, 4374528, 4374656, 8488192, 10649600, 10649728, 21037056, 21037184, 12714752, 4374784,
  4261376, 180608, 10649856, 2245632, 21037312, 18908032, 4358912, 12730880, 12730881, 18973056, 6471680, 6471808, 4374912, 4342784, 16778368, 10649984,
  6423680, 21037440, 6471936, 21004928, 180736, 16908288, 14827520, 14827648, 16811136, 6456064, 6391168, 14779392, 18973184, 21053440, 21053568, 6472064,
  12731008, 14795648, 10650112, 23068672, 23085056, 18989056, 8568832, 8568960, 12746752, 12746880, 16908672, 23068928, 23085312, 23101440, 23101568, 18940800,
  12747008, 12747009, 21053824, 148608, 2245760, 23101696, 10634112, 10634113, 23069056, 23085440, 18989440, 8569216, 16892672, 12747136, 23117824, 23117952,
  2196992, 18924544, 23101824, 21021440, 8390272, 196608, 21069824, 21069952, 21069953, 4261504, 4294144, 10665984, 10666112, 196864, 21070080, 16811264,
  4390912, 4391040, 4391041, 10666240, 18973440, 23101952, 16924672, 23134208, 23134336, 1792, 196992, 21070208, 21037824, 14730624, 19005440, 14843904,
  14844032, 16892800, 16892801, 6488064, 6488192, 4391296, 19005696, 14844160, 21021568, 12747392, 6472448, 6488320, 23134592, 197120, 21070336, 21070337,
  116224, 181120, 2278272, 19005824, 14844288, 16909056, 14828288, 21086208, 23150592, 12763136, 12763264, 18957312, 4375424, 21054208, 16925184, 8585216,
  8585344, 12763392, 21005312, 23069440, 23085824, 18989824, 19005952, 25165824, 25182208, 25182336, 25182337, 6488576, 21086592, 23150976, 12763520, 25166080,
  25182464, 25198592, 25198720, 21021696, 8585600, 8585601, 25166082, 16925312, 23134848, 25198848, 16909184, 14828416, 25166208, 25182592, 23118592, 19021824,
  19021952, 23166976, 25214976, 25215104, 10682368, 10682496, 212992, 2310144, 2310272, 23167232, 25215232, 10666752, 10682624, 12747648, 213248, 2310400,
  21102592, 4407296, 4407424, 21005440, 19022208, 19022209, 23167360, 25215360, 21102848, 4407552, 12763776, 25231360, 25231488, 16893056, 19006208, 14844672,
  8585856, 8585857, 18941184, 25231616, 6504448, 6504576, 4407680, 19022336, 25166464, 23167488, 25215488, 21070720, 6504704, 21054464, 213504, 2310656,
  25231744, 6456576, 23183360, 23183488, 23086080, 4391808, 8569856, 21086976, 21103104, 6504832, 23183616, 16925568, 25247744, 25247872, 25247873, 8585984,
  8601600, 8601728, 23167616, 25231872, 25248000, 10683008, 18924928, 23183744, 19038208, 19038336, 21005568, 6472832, 6504960, 14812416, 23118848, 23118849,
  16957440, 21118976, 21119104, 12715392, 27262976, 27279360, 27279488, 14828672, 16957696, 21119232, 23183872, 10667008, 27263232, 27279616, 27295744, 27295872,
  4391936, 23167744, 25215744, 14779904, 25248256, 25264128, 25264256, 2310912, 8602112, 14876672, 14876800, 23199744, 23199872, 25264384, 19006464, 27312128,
  2326528, 2326656, 10650880, 23200000, 21038336, 12682880, 25199488, 27312384, 2326784, 21119488, 4423680, 4423808, 27263488, 27279872, 14877056, 23118976,
  23200128, 8602240, 4423936, 14763648, 27312512, 2326912, 27296256, 25215872, 27328512, 27328640, 14812544, 213888, 2311040, 6520832, 6520960, 4424064,
  27328768, 14877184, 21119616, 12795904, 12796032, 6521088, 25280512, 25280640, 2327040, 19054592, 21135360, 21135488, 25248512, 27328896, 25280768, 27296384,
  8602368, 19054848, 21135616, 16877056, 6489216, 23102720, 25264768, 25264769, 12796288, 27344896, 27345024, 25280896, 23216128, 23216256, 19054976, 21135744,
  27329024, 27345152, 25216000, 25216001, 23216384, 6521344, 214016, 23184256, 21087360, 23151744, 12764288, 12796416, 12796417, 197888, 27345280, 6473088,
  21103616, 23216512, 21135872, 10667264, 12683008, 25264896, 8488832, 16811776, 25166976, 27329152, 29360128, 29376512, 29376640, 19039104, 10715136, 25296896,
  25297024, 27345408, 27361280, 27361408, 29392896, 29393024, 10715392, 25297152, 23070080, 27263872, 27361536, 21136000, 29393152, 12748160, 12748161, 29360512,
  245760, 2342912, 2343040, 10715520, 25297280, 29409280, 29409408, 27361664, 246016, 2343168, 27345536, 21151744, 21151872, 29409536, 14877568, 21087488,
  23200640, 21103744, 19070976, 19071104, 27313024, 23232512, 23232640, 25297408, 19039232, 19055360, 19071232, 21071232, 12812288, 12812416, 29425664, 29425792,
  21152128, 21120000, 6473216, 27377664, 27377792, 27280384, 29425920, 19071360, 246272, 2343424, 16990208, 16990336, 29377152, 29409792, 27296768, 10715776,
  25313280, 25313408, 16990464, 29426048, 14845312, 29393536, 14812800, 19023104, 25313536, 14877696, 8634368, 8634496, 10683648, 23233024, 19055488, 29442048,
  29442176, 246400, 8634624, 4311040, 12812800, 25313664, 29426176, 29442304, 21103872, 19039360, 29360896, 27378176, 21152384, 23152000, 10715904, 8634752,
  8521600, 23217024, 16990720, 14909440, 14909568, 27264128, 23233152, 149376, 25313792, 25313793, 18941696, 14909696, 27394048, 27394176, 21071360, 10731520,
  10731648, 2343680, 8634880, 12796928, 21168128, 21168256, 23248896, 23249024, 29458432, 31457280, 31473664, 31473792, 21168384, 2148608, 23249152, 29361024,
  29458688, 31457536, 31473920, 31490048, 31490176, 23233280, 23168384, 27362176, 8602880, 25329664, 2359296, 2359424, 12813056, 29458816, 31457664, 31474048,
  29442688, 25329920, 2359552, 27378432, 31506432, 31506560, 2343808, 10732032, 31490432, 27329664, 16990976, 8390912, 31506688, 12828672, 12828800, 2359680,
  29458944, 31457792, 31474176, 17006592, 17006720, 12828928, 27297024, 6553600
]

private lemma hc6f4_0 : check4Var781011 7 c6f4_0 = true := by decide +kernel

private lemma hlc6f4_0 : c6f4_0.length = 1000 := by decide +kernel

private def c6f4_1 : List ℕ := [
  6553728, 29474816, 29474944, 17006848, 182016, 31522816, 31522944, 6553856, 10732160, 29475072, 12829056, 29426560, 29393920, 31523072, 198272, 23249536,
  17006976, 29459072, 31457920, 31474304, 6553984, 23217280, 29475200, 16991104, 246784, 2343936, 31523200, 8650752, 8650880, 12829184, 10635136, 19023360,
  23135872, 23168512, 25330304, 8651008, 27394816, 19039616, 31539200, 23265280, 23265408, 29475328, 19072000, 19072001, 14925824, 21184512, 21184640, 23265536,
  8651136, 31458048, 25346048, 25346176, 14926080, 21184768, 12829312, 10716288, 25298048, 19055872, 29491200, 29491328, 23265664, 29394048, 8570624, 21006208,
  10747904, 10748032, 29491456, 8651264, 19103744, 19103872, 31523456, 25346432, 10748160, 27394944, 2344064, 2344065, 19104000, 2327936, 27426816, 31555584,
  31555712, 21169024, 8635392, 23249792, 14926336, 10748288, 27427072, 31555840, 6424704, 33554432, 33570816, 33570944, 8651392, 198400, 23233664, 6554368,
  31490944, 33554688, 278528, 33587200, 33587328, 31523584, 25330560, 31539840, 10748416, 21038976, 278784, 33587456, 17022976, 4472832, 12845056, 12845184,
  12797312, 31507328, 27362560, 25346688, 33603584, 33603712, 12845312, 278912, 33587584, 25314432, 12829568, 29507584, 29507712, 14682368, 23249920, 23249921,
  31571968, 31572096, 4473216, 29507840, 6554496, 19104384, 31539968, 23266048, 23281664, 23281792, 279040, 25362432, 25362560, 33619968, 33620096, 27427456,
  23281920, 25330688, 25346816, 25362688, 17023488, 33620224, 21200896, 21201024, 14731520, 10619008, 33555072, 33571456, 8667136, 8667264, 21201152, 27443200,
  27443328, 133376, 33620352, 29508096, 8667392, 14942208, 14942336, 27443456, 31572480, 8603264, 16991488, 21201280, 23266176, 14942464, 33636352, 33636480,
  23282176, 8667520, 21185408, 25362944, 27443584, 19120128, 19120256, 25346944, 10667904, 31588352, 31588480, 31588481, 29508224, 19120384, 21201408, 29492096,
  29492097, 10764288, 10764416, 33636736, 29523968, 29524096, 29524097, 27443712, 21153152, 10764544, 19120512, 8651776, 29524224, 14942720, 31588736, 19072384,
  6489984, 6489985, 23233920, 27427712, 33604352, 117120, 10764672, 33652736, 33652864, 29524352, 10635392, 29508352, 14926848, 19120640, 33555328, 33652992,
  27443840, 31588864, 25347072, 4425344, 21169408, 17039360, 17039488, 279424, 23282432, 10764800, 35651584, 35667968, 25378816, 25378944, 10716672, 12861440,
  12861568, 23298048, 23298176, 35668224, 35684352, 35684480, 4489216, 4489344, 27459584, 27459712, 31604736, 31604864, 35684608, 35684609, 4489472, 35651968,
  27459840, 25379200, 31604992, 21137024, 12861824, 35700736, 35700864, 21217280, 33669120, 6586368, 6586496, 4489600, 27264768, 35700992, 33637120, 21217536,
  33669376, 6586624, 35652096, 35668480, 25379328, 29540352, 29540480, 12861952, 33653376, 23298560, 35701120, 21201792, 21217664, 29540608, 35717120, 35717248,
  27460096, 10765056, 31605248, 23250304, 29524736, 8683520, 14958592, 14958720, 2328320, 2328321, 29540736, 35652224, 35668608, 8683776, 19136512, 19136640,
  33669632, 6586880, 23298688, 35717504, 29378176, 35684992, 19136768, 4489856, 23282688, 27460224, 8683904, 14958976, 14958977, 29540864, 31589248, 35733504,
  35733632, 33685504, 33685632, 31621120, 31621248, 17040128, 35717632, 35733760, 21217920, 33685760, 10780672, 10780800, 25379584, 8684032, 14959104, 12862208,
  17008000, 23298816, 10780928, 14910976, 35733888, 25395200, 25395328, 25395329, 31621504, 27475968, 27476096, 19072640, 33653632, 25395456, 33637376, 10781056,
  10781057, 27476224, 23314432, 23314560, 21169664, 35701504, 17055744, 17055872, 35749888, 35750016, 23314688, 31621632, 25363584, 10619264, 29556736, 29556864,
  35750144, 25379712, 10781184, 31491584, 12862336, 29541120, 29556992, 23314816, 12877824, 12877952, 279808, 17056128, 311296, 2408448, 2408576, 31605632,
  21233664, 21233792, 33701888, 33702016, 37748736, 37765120, 37765248, 4505600, 4505728, 8538496, 33702144, 10781312, 37748992, 37765376, 37781504, 37781632,
  35750400, 311680, 2408832, 29508864, 31637504, 31637632, 37781760, 33702272, 31573248, 35766272, 6602752, 6602880, 31637760, 31524352, 16796160, 37797888,
  37798016, 35766528, 6603008, 37781888, 311808, 2408960, 4490240, 37798144, 21234176, 31637888, 33702400, 14959488, 37749248, 37765632, 35766656, 19152896,
  19153024, 29460096, 31458944, 19137408, 37798272, 25395968, 8699904, 8700032, 37814272, 37814400, 25200768, 27379456, 31638016, 311936, 8700160, 23266816,
  37814528, 35766784, 27492352, 27492480, 19153280, 37749376, 25411584, 25411712, 4506240, 33604992, 27492608, 33718272, 33718400, 37814656, 25411840, 29573120,
  29573248, 31589632, 35782656, 35782784, 35782785, 31638144, 14959616, 29573376, 12878592, 37830656, 37830784, 23330816, 23330944, 2409216, 8700416, 27363200,
  33718656, 37830912, 33702656, 23331072, 29573504, 37765888, 35701888, 35783040, 21218432, 33670272, 27492864, 17056640, 17056641, 31653888, 31654016, 17072128,
  17072256, 33686528, 33572352, 33718784, 31638272, 31654144, 29541504, 17072384, 21153664, 37814912, 35783168, 33588736, 8652416, 12878720, 23250688, 37798656,
  29460224, 21250048, 37847040, 37847168, 17072512, 21234560, 8684672, 25412224, 23266944, 12894208, 12894336, 31491840, 33718912, 14927488, 4490496, 19153664,
  29573760, 12894464, 23315456, 35799040, 35799168, 327680, 2424832, 2424960, 37815040, 31638400, 37831296, 35799296, 33734656, 33734784, 2425088, 6603648,
  4521984, 4522112, 27493120, 25363968, 33734912, 33621504, 25412352, 39845888, 39862272, 39862400, 328064, 2425216, 312320, 2409472, 31654528, 39846144,
  39862528, 39878656, 39878784, 37863424, 37863552, 4522368, 25396352, 4506624, 29589504, 29589632, 27477120, 37863680, 39846272, 39862656, 2425344, 25427968,
  14991360, 14991488, 39895040, 39895168, 33735168, 14813696, 39879040, 25428224, 14991616, 35767296, 39895296, 25412480, 10733440, 29589888, 31670272, 8716288,
  8716416, 31589888, 12651264, 23250816, 25428352, 14991744, 31670528, 8716544, 8716545, 39879168, 35702144, 39911424, 35815424, 35815552, 37831552, 19153920,
  29590016, 4522624, 37847808, 39911680, 35815680, 37749888, 8700928, 25428480, 14991872, 39862912, 39895552, 27379712, 37879808, 37879936, 33621632, 37782656,
  39911808, 35815808, 39879296, 35799808, 10813440, 33751040, 33751168, 8716800, 25315328, 29590144, 35767424, 33719296, 39927808, 39927936, 17057024, 29574144,
  17088512, 17088640, 35783680, 39911936, 39928064, 27281664, 21250944, 39846656, 17088768, 10813824, 21266432, 21266560, 35685888, 21056000, 12895104, 31670912,
  8716928, 39928192, 21266688, 37864192, 37880320, 17088896, 33686912, 8701056, 29590272, 37815424, 328576, 2425728, 10813952, 33751552, 12846848, 21266816,
  14992128, 33735552, 12910592, 12910720, 39928320, 39944192, 39944320, 25412736, 17089024, 29605888, 29606016, 29509376, 27525120, 37896192, 37896320, 8717056,
  29574272, 29606144, 21266944, 35783808, 27525376, 37896448, 344064, 31686656, 31686784, 12895232, 39944576, 39912192, 35816192, 39928448, 344320, 31686912,
  25444352, 4538368, 4538496, 35800064, 25428864, 14992256, 2425856, 39895936, 25444608, 19185664, 19185792, 344448, 31687040, 39944704, 31655040, 27444992,
  4523008, 19185920, 2409856, 41943040, 41959424, 41959552, 39960576, 39960704, 39863296, 15007744, 15007872, 41943296, 41959680, 41975808, 41975936, 31687168,
  17089280, 15008000, 21251200, 12911232, 14715776, 23363584, 23363712, 29574400, 41943424, 41959808, 29606528, 39960960, 39960961, 23363840, 41992192, 41992320,
  8732672, 8732800, 41976192, 23332096, 35800192, 14732160, 37912576, 37912704, 8732928, 10814336, 23363968, 41943552, 41959936, 33735808, 37912832, 8717312,
  35751424, 15008256, 4539008, 41992576, 19154304, 8733056, 35848192, 42008576, 42008704, 29606656, 19186304, 37912960, 27525888, 23364096, 35848448, 39976960,
  39977088, 29460608, 39879808, 31475840, 41943680, 10829824, 10829952, 39977216, 8733184, 17104896, 17105024, 21282816, 21282944, 10830080, 37913088, 4507136,
  25445120, 17105152, 29622272, 29622400, 39977344, 33752064, 23364224, 12911488, 42024960, 42025088, 29622528, 35800320, 39928832, 27541504, 27541632, 42009088,
  42025216, 8733312, 37897088, 41943808, 41960192, 27541760, 39961344, 29622656, 4523264, 15008512, 21267456, 344960, 31687552, 42025344, 31590272, 33783808,
  33783936, 17105408, 27541888, 12926976, 12927104, 23364352, 4539264, 37928960, 37929088, 25460736, 25460864, 12927232, 17025024, 37880960, 41992960, 37929216,
  39993344, 42041344, 42041472, 42041473, 33784192, 27542016, 10830464, 25429248, 39993600, 42041600, 17105536, 39961472, 37929344, 37897216, 25461120, 360448,
  2457600, 2457728, 19202048, 19202176, 27265536, 39993728, 42041728, 35864576, 35864704, 42025600, 4554752, 4554880, 27396352, 33622016, 27542144, 35864832,
  25445376, 25461248, 4555008, 41993088, 360832, 2457984, 23379968, 23380096, 39993856, 42041856, 15024128, 15024256, 35864960, 6651904, 6652032, 4555136,
  33784448, 10750080, 42057728, 42057856, 12927616, 6652160, 39961600, 360960, 44040192, 44056576, 44056704, 23380352, 42009472, 27542272, 37897344, 15024512,
  44040448, 44056832, 44072960, 44073088, 39977856, 23364608, 17057536, 42058112, 31687808, 40009728, 40009856, 33572992, 33572993, 44040576, 44056960, 33784576,
  37945344, 31719424, 31719552, 44089344, 44089472, 6652416, 37913600, 44073344, 37945600, 31719680, 42058240, 44089600, 33719936, 42025856, 40010112, 12847232,
  33800192, 33800320, 27542400, 35784320, 21299200, 21299328, 27557888, 27558016, 33800448, 27347456, 17121280, 42074112, 44105728, 44105856, 10846208, 10846336,
  2458368, 40010240, 17121536, 42074368, 44105984, 33800576, 10846464, 35865344, 37945856, 21299584, 44057216, 27558272, 37929856, 37929857, 25461632, 17121664,
  35880960, 35881088, 29623296, 10846592, 35686400, 39994240, 23380736, 37913728, 35881216, 4539648, 25477120, 25477248, 21299712, 44122112, 44122240, 21267840,
  27445376, 37945984, 25477376, 42074624, 44106240, 44122368, 10846720, 19202944
]

private lemma hc6f4_1 : check4Var781011 1007 c6f4_1 = true := by decide +kernel

private lemma hlc6f4_1 : c6f4_1.length = 1000 := by decide +kernel

private def c6f4_2 : List ℕ := [
  44040960, 44057344, 40026112, 40026240, 12943360, 12943488, 39961856, 25477504, 39978112, 33800832, 40026368, 12928000, 12943616, 21299840, 10830976, 27558528,
  35881472, 40010496, 17106048, 17121920, 42090496, 42090624, 29607296, 40026496, 37946112, 37961728, 37961856, 19218432, 19218560, 44122624, 44138496, 44138624,
  8733952, 37961984, 37767040, 19218688, 31688064, 44041088, 44138752, 23396352, 376832, 2473984, 2474112, 37783424, 12943872, 25445760, 37962112, 23396608,
  377088, 2474240, 17122048, 4571136, 4571264, 31655680, 44122752, 42009856, 33784960, 14993024, 31735808, 15040512, 15040640, 377216, 2474368, 39978240,
  44090240, 33816576, 33816704, 15040768, 29655040, 29655168, 6668288, 6668416, 4571520, 33816832, 42058752, 21284096, 29655296, 33801088, 6668544, 44154880,
  44155008, 2474496, 25477888, 27558784, 39913088, 42091136, 33816960, 44155136, 42075008, 35897344, 35897472, 40042496, 40042624, 42106880, 46137344, 46153728,
  46153856, 35897600, 8765440, 8765568, 44155264, 42107136, 46137600, 46153984, 46170112, 46170240, 8765696, 44090368, 29655552, 21315584, 21315712, 23381120,
  46170368, 4539904, 42107264, 46137728, 46154112, 21315840, 6653056, 8765824, 33801216, 46186496, 46186624, 17137664, 17137792, 46170496, 44139264, 4507648,
  39994624, 46186752, 37978112, 37978240, 44106752, 42107392, 46137856, 10862592, 44171264, 44171392, 37978368, 25493504, 25493632, 41977344, 46186880, 10862848,
  44171520, 35768320, 46202880, 46203008, 46203009, 21316096, 31672064, 37978496, 35881984, 42091392, 46203136, 15041280, 10862976, 44171648, 42107520, 46137984,
  25493888, 46187008, 25478144, 17138176, 29655808, 44123136, 6669056, 46203264, 29510016, 46170752, 37978624, 35670272, 23397248, 377728, 42123264, 42123392,
  44171776, 23300352, 40027136, 46219264, 46219392, 12959744, 12959872, 10847360, 4572032, 35898112, 46203392, 46219520, 40058880, 40059008, 46138112, 46154496,
  15041408, 35752064, 33832960, 31752192, 19234816, 19234944, 33817472, 29575168, 23412736, 44187648, 44187776, 31752448, 19235072, 21316352, 44139520, 19203456,
  23412992, 44187904, 35913728, 35913856, 44155776, 29671424, 29671552, 33833344, 31752576, 19235200, 35913984, 46219776, 46235648, 46235776, 44188032, 39896960,
  40043392, 393216, 2490368, 2490496, 46235904, 12944512, 27559168, 35914112, 44172032, 393472, 2490624, 31752704, 15056896, 15057024, 10847488, 42123904,
  23413248, 46236032, 46203648, 37994496, 37994624, 42091648, 393600, 2490752, 27590656, 27590784, 35914240, 37994752, 19219584, 29671936, 46187392, 6684672,
  6684800, 15057280, 281088, 33833600, 46236160, 19235456, 40011136, 42139648, 42139776, 393728, 2490880, 40043520, 10863488, 46252032, 46252160, 42139904,
  25494400, 19187456, 44204032, 44204160, 6685056, 46252288, 21331968, 21332096, 46171136, 39929728, 44204288, 8781824, 8781952, 46236288, 21332224, 39847936,
  27591168, 21300608, 46252416, 8782080, 19235584, 48234496, 48250880, 48251008, 23413504, 44188416, 15025664, 21332352, 25509888, 25510016, 48251136, 48267264,
  48267392, 37963008, 35914496, 42124160, 25510144, 46252544, 44139776, 48267520, 46220160, 27591296, 48234880, 48251264, 46236416, 35882368, 21332480, 46138496,
  48283648, 48283776, 2491136, 8782336, 48267648, 37767424, 46268416, 46268544, 48283904, 19235712, 44123520, 33849344, 33849472, 48235008, 46268672, 42010368,
  37946880, 31720960, 31737088, 35930112, 31768576, 31768704, 12717312, 48267776, 27591424, 48300032, 48300160, 35930368, 31768832, 10831616, 42124288, 6685440,
  33849728, 48300288, 12896384, 44220416, 44220544, 12960768, 48235136, 48251520, 42156032, 42156160, 17122816, 44220672, 38010880, 38011008, 29687808, 29687936,
  42156288, 23429120, 23429248, 33849856, 38011136, 19251200, 19251328, 46155008, 44220800, 23429376, 48316416, 48316544, 31769088, 19251456, 2475392, 19008640,
  46171392, 38011264, 48316672, 29688192, 6685568, 48235264, 23429504, 46284800, 46284928, 12684672, 19251584, 44220928, 33849984, 44123648, 27298816, 46285056,
  42156544, 394240, 46252928, 17138944, 38011392, 31769216, 40091648, 40091776, 39995136, 27607040, 27607168, 21332864, 46285184, 19251712, 40091904, 10863872,
  48284416, 27607296, 409600, 48332800, 48332928, 15073280, 15073408, 362240, 27591680, 42156672, 409856, 48333056, 42092032, 4603904, 4604032, 46285312,
  40043904, 25510784, 23429760, 35930880, 31769344, 4604160, 19251840, 409984, 48333184, 48300800, 15073664, 48317056, 44236800, 44236928, 40092160, 23397888,
  6701056, 6701184, 4604288, 44221184, 44237056, 48284544, 21332992, 21348352, 21348480, 35882624, 410112, 48333312, 38011648, 15073792, 29688576, 21348608,
  46301184, 42172416, 42172544, 15042048, 48349184, 25526272, 25526400, 40092288, 46301440, 42172672, 27607680, 31753472, 35946496, 35946624, 48300928, 48268288,
  6685824, 44188928, 12652032, 410240, 35946752, 17170432, 17170560, 46285568, 6701568, 48349568, 25526656, 44091136, 44091137, 38027264, 38027392, 21348864,
  48284672, 35946880, 33573632, 29688704, 46236928, 50331648, 50348032, 50348160, 46301696, 42172928, 17170816, 33850368, 48349696, 50331904, 50348288, 50364416,
  50364544, 10895360, 10895488, 48333568, 35947008, 15074048, 48235648, 50364672, 21348992, 10895616, 50332032, 50348416, 46285696, 48365568, 48365696, 40108032,
  50380800, 50380928, 42173056, 44221440, 50364800, 48365824, 10895744, 40108288, 50381056, 19236224, 37979648, 40092544, 44237568, 44253184, 44253312, 42140928,
  6701824, 46317568, 23445504, 23445632, 40108416, 44253440, 17171072, 50364928, 48333696, 50397184, 50397312, 50397313, 33850496, 41961600, 19267584, 12992512,
  12992640, 50397440, 44253568, 8783104, 48349952, 48366080, 19267840, 12992768, 50381312, 35768832, 48301184, 12929024, 35947264, 48235776, 50397568, 46139008,
  50365056, 44237696, 42188800, 42188928, 12992896, 44253696, 40092672, 48268544, 37995904, 46318080, 50413568, 50413696, 21349248, 38028032, 48381952, 48382080,
  40108672, 50397696, 50413824, 48333824, 6686080, 50332416, 48382208, 42189184, 48284928, 48350080, 25527168, 48317568, 42141056, 4604928, 44253824, 50413952,
  23414272, 10896128, 46318208, 48382336, 48382337, 39946496, 15089664, 15089792, 46285952, 44172928, 42189312, 425984, 2523136, 35962880, 35963008, 19268224,
  12993152, 48301312, 50414080, 50429952, 50430080, 33882112, 38043648, 38043776, 29461504, 394752, 46333952, 46334080, 8718720, 33882368, 38043904, 44156672,
  21364736, 21364864, 46334208, 42189440, 50365312, 25527296, 44269568, 44269696, 21364992, 6717440, 6717568, 38044032, 35947520, 19252480, 31801344, 31801472,
  40124416, 40124544, 48366464, 426496, 2523648, 21365120, 31801600, 48398336, 48398464, 42092416, 200064, 44269952, 12929152, 33882624, 6717824, 48398592,
  33850752, 6702208, 46334464, 31801728, 50446336, 8814592, 17186816, 17186944, 21365248, 31769984, 50414336, 17139456, 50446592, 8814848, 17187072, 50365440,
  8734976, 6717952, 42173568, 19268480, 50430592, 48350336, 31801856, 38044288, 29720576, 29720704, 8814976, 42205184, 42205312, 48366592, 48252416, 48398848,
  29720832, 21365376, 394880, 42205440, 25511424, 4605184, 15090432, 44270208, 35883008, 29656960, 10911744, 10911872, 50446848, 29720960, 52428800, 52445184,
  52445312, 40125056, 10912000, 50430720, 44238080, 33882880, 52429056, 52445440, 52461568, 52461696, 46334720, 46350336, 46350464, 50462720, 50462848, 10912128,
  52461824, 44042368, 10896512, 46350592, 52445568, 50462976, 8815232, 17187456, 48414720, 52477952, 52478080, 15090560, 48350464, 52461952, 31802112, 19283968,
  19284096, 52478208, 50463104, 27639808, 27639936, 27639937, 52429312, 44285952, 13008896, 13009024, 33883008, 27640064, 42205824, 48415104, 52478336, 44286208,
  13009152, 41961856, 52494336, 52494464, 19284352, 50463232, 35979264, 38060032, 38060160, 23430656, 52494592, 10912384, 44286336, 13009280, 35979520, 38060288,
  48415232, 52478464, 48317952, 31802240, 42076288, 40125312, 33898496, 33898624, 29721344, 40140800, 40140928, 35979648, 38060416, 35963904, 50479104, 50479232,
  13009408, 40141056, 19204352, 52510720, 52510848, 33883136, 50479360, 40109312, 50382080, 48415360, 52494848, 52510976, 33851008, 8539776, 40141184, 15106048,
  15106176, 35947904, 6605568, 50479488, 27640448, 44254464, 44270592, 31817728, 31817856, 13009536, 23446784, 46351104, 42221568, 2539520, 2539648, 25559040,
  25559168, 48431104, 48431232, 52494976, 46366720, 46366848, 50479616, 4636672, 4636800, 48431360, 50333056, 52511232, 52527104, 52527232, 35964032, 4636928,
  37817088, 42221952, 2539904, 27640576, 52527360, 8815616, 48431488, 15106560, 13009664, 46367104, 6733824, 6733952, 4637056, 52462464, 25414400, 31818240,
  46351232, 52527488, 6734080, 44091648, 42222080, 2540032, 35980032, 50495488, 50495616, 29736960, 29737088, 42206208, 46367232, 48415616, 52478848, 17203200,
  44302336, 44302464, 44254592, 41945600, 52527616, 35818112, 8830976, 8831104, 44302592, 40141568, 10912768, 33851136, 50495872, 52543488, 52543616, 52446208,
  25559680, 25559681, 6734336, 52511488, 17203584, 52543744, 8815744, 52495232, 4637312, 48301824, 48301825, 8831360, 38060928, 52527744, 38044928, 50496000,
  44157056, 29737472, 52543872, 44222208, 35867008, 12961792, 37915136, 17203712, 44302848, 52478976, 35899520, 10928128, 23478272, 23478400, 8831488, 25559808,
  38076416, 38076544, 48447488, 48447616, 23478528, 52544000, 31802624, 35995648, 35995776, 44189696, 40157184, 40157312, 27656192, 27656320, 21317760, 35995904,
  54525952, 54542336, 54542464, 25234944, 27656448, 46383104, 52559872, 52560000, 50511872, 50512000, 54558720, 54558848, 35996032, 46383360, 52560128, 33914880,
  33915008, 27656576, 54558976, 10928640, 23478784, 42237952, 42238080, 33915136, 38076928, 13025280, 13025408, 54575104, 54575232, 42238208, 50480128, 54559104,
  44303104, 13025536, 40157696, 54575360, 33915264, 21366144, 8831744, 50349696, 54526464, 54542848, 42238336, 44270976, 10928768, 46383616, 13025664, 6734720,
  54575488, 38077056, 54559232, 48448128, 54591488, 54591616, 52430080, 33915392
]

private lemma hc6f4_2 : check4Var781011 2007 c6f4_2 = true := by decide +kernel

private lemma hlc6f4_2 : c6f4_2.length = 1000 := by decide +kernel

private def c6f4_3 : List ℕ := [
  31834112, 31834240, 23235968, 40157824, 54591744, 42238464, 29737856, 25560064, 31834368, 44318720, 44318848, 54575616, 17204096, 44303232, 46383744, 52576256,
  52576384, 44318976, 40141952, 54559360, 23479040, 31834496, 15091200, 52576512, 25575424, 25575552, 48448256, 427520, 52511872, 54607872, 54608000, 35996416,
  25575680, 23414912, 21397504, 48463872, 48464000, 54608128, 38045184, 44287232, 31834624, 50528256, 50528384, 48464128, 39930624, 458752, 2555904, 2556032,
  50512640, 50528512, 54608256, 40093568, 40093569, 459008, 2556160, 21397888, 4653056, 4653184, 29753344, 29753472, 52446592, 54592128, 50528640, 48448384,
  4653312, 31834752, 29753600, 2556288, 35996544, 54608384, 54624256, 54624384, 46351744, 27657088, 21398016, 6750208, 6750336, 4653440, 54624512, 29753728,
  52576896, 50528768, 46384000, 6750464, 50447872, 459264, 2556416, 54559616, 52592640, 38092800, 38092928, 40173568, 40173696, 6702976, 54608512, 15107328,
  52592896, 38093056, 29753856, 40173824, 48464512, 13010304, 13026176, 8847360, 36012032, 36012160, 50528896, 42206720, 42222848, 52593024, 42254336, 42254464,
  36012288, 48432384, 40158208, 6750720, 27657216, 12962048, 42254592, 54640640, 54640768, 4653696, 10913280, 29753984, 8847744, 23494656, 23494784, 54640896,
  52593152, 38093312, 21398272, 42254720, 19237120, 27672576, 27672704, 54624896, 33931264, 33931392, 50544640, 50544768, 10944512, 10944640, 2556672, 8847872,
  33931520, 13026304, 44335104, 44335232, 48480256, 48480384, 42254848, 50496768, 4653824, 52593280, 44335360, 48448640, 48480512, 33931648, 8816256, 50545024,
  35996800, 19316736, 19316864, 40158336, 31819136, 23495168, 54625024, 44335488, 8848000, 52609024, 52609152, 6750976, 54592512, 27673088, 50529152, 42254976,
  54657024, 54657152, 50545152, 56623104, 56639488, 56639616, 19317120, 38061568, 54657280, 31850496, 13041664, 13041792, 56639744, 56655872, 56656000, 29754240,
  25316864, 31850752, 13041920, 10913408, 54576256, 56656128, 27673216, 46415872, 46416000, 56639872, 23431296, 50545280, 23479552, 10945152, 56672256, 56672384,
  6751104, 52609536, 56656256, 44335744, 50496896, 48480896, 56672512, 54641408, 54657536, 50529280, 40158464, 56623616, 46416256, 23495424, 38093696, 15107584,
  40174464, 25591808, 25591936, 56672640, 29657600, 56656384, 52561152, 56688640, 56688768, 25592064, 52609664, 48383872, 10945280, 36012928, 17188608, 56688896,
  52577408, 54673408, 54673536, 50561024, 50561152, 56640128, 25592192, 4638208, 29592576, 54673664, 31851136, 29769728, 40189952, 40190080, 56656512, 35980928,
  38061696, 19317504, 52625408, 52625536, 40190208, 48367616, 54673792, 42270720, 56705024, 56705152, 52625664, 40174592, 10686208, 48496640, 475136, 2572288,
  2572416, 40190336, 40142464, 56623872, 56640256, 48496896, 475392, 2572544, 36013056, 36028416, 36028544, 50561536, 42271104, 56705408, 42255360, 17204736,
  44303872, 36028672, 48497024, 44351488, 44351616, 50513280, 19317632, 46416640, 56689280, 46303360, 52625920, 44351744, 6766592, 6766720, 36028800, 42271232,
  56705536, 56721408, 56721536, 33639808, 6766848, 48497152, 475648, 2572800, 44351872, 56721664, 54689792, 54689920, 29770368, 40190592, 31851392, 13042560,
  4638336, 33947648, 33947776, 52626048, 48481280, 460032, 56721792, 56689408, 8863744, 8863872, 52496128, 44352000, 46416768, 46416769, 27688960, 27689088,
  46432256, 46432384, 29754624, 50561792, 6767104, 31835520, 27689216, 35997184, 46432512, 56721920, 36029056, 29770496, 40190720, 8864128, 23495808, 6670976,
  54658048, 54543872, 56737792, 52641792, 50577408, 50577536, 25592704, 42271488, 56705792, 33948160, 56738048, 52642048, 50577664, 10960896, 10961024, 2573056,
  8864256, 38094080, 56722048, 44336256, 40045184, 10961152, 27689472, 56738176, 52642176, 50577792, 31866880, 31867008, 44239104, 27463040, 56673280, 8848640,
  29770624, 40190848, 31867136, 44352256, 42223360, 2541312, 42255616, 52626304, 40126464, 8864384, 56738304, 54706176, 54706304, 56705920, 48513024, 48513152,
  27641728, 46432896, 48497536, 54706432, 2573184, 10961408, 48513280, 56689664, 31835648, 38078080, 54690560, 56754176, 56754304, 27673856, 36029312, 52496256,
  54706560, 33948416, 31867392, 56754432, 52642432, 40206336, 40206464, 58720256, 58736640, 58736768, 44336384, 29770752, 40190976, 40206592, 10961536, 58720512,
  58736896, 58753024, 25608192, 38125568, 38125696, 54609408, 48513536, 42271744, 56706048, 58753280, 25608448, 38125824, 44367872, 44368000, 476160, 54690688,
  52512640, 52610304, 58769408, 58769536, 29786112, 29786240, 58753408, 25608576, 38125952, 36029440, 58769664, 56624384, 52658176, 52658304, 33884288, 58720768,
  58737152, 44368256, 36044800, 36044928, 52658432, 46433152, 31722368, 58769792, 44092288, 29786496, 36045056, 58785792, 56770560, 50593792, 50593920, 46417152,
  48416768, 46448640, 46448768, 58786048, 54722560, 54722688, 40206976, 36045184, 58720896, 46448896, 58769920, 54706944, 54722816, 6703488, 48513792, 476288,
  58786176, 56770944, 50594176, 25608832, 52658688, 46238336, 46449024, 491520, 2588672, 2588800, 36045312, 56754944, 58802176, 58802304, 27689984, 491776,
  2588928, 48351616, 33964032, 33964160, 58802432, 50594304, 42255872, 58721024, 58737408, 46449152, 33964288, 50562304, 491904, 2589056, 31851904, 13043072,
  54707072, 58802560, 17252352, 17252480, 50578432, 6782976, 6783104, 48529408, 48529536, 4654720, 17252608, 54690944, 58786432, 6783232, 50594432, 27705344,
  27705472, 12946304, 46449280, 56673664, 58802688, 58818560, 58818688, 23527424, 23527552, 8864896, 6783360, 428288, 48529792, 58818816, 10897792, 23527680,
  31835904, 8880128, 8880256, 50432256, 27705728, 2541568, 58753920, 25609088, 492160, 8880384, 58818944, 58786560, 23527808, 52674560, 52674688, 48529920,
  21367040, 46449408, 52480128, 31883264, 31883392, 54738944, 54739072, 27705856, 50562432, 29787008, 44255616, 31883520, 56641024, 54739200, 10962048, 23527936,
  29771136, 42303488, 42303616, 17252992, 40061696, 40207360, 58834944, 58835072, 31883648, 42303744, 54739328, 19349504, 19349632, 44384256, 50610176, 50610304,
  27705984, 56771456, 33964800, 19349760, 2573696, 44384512, 50610432, 17205248, 23528064, 54723456, 29755136, 58835328, 38141952, 38142080, 36029824, 48514176,
  19349888, 42174976, 44384640, 50610560, 38142208, 6783744, 56803328, 56803456, 44352896, 42304000, 46465024, 46465152, 492416, 2589568, 56803584, 27706112,
  27706113, 38142336, 46465280, 19350016, 13074432, 13074560, 50610688, 23528192, 58721408, 58737792, 52610688, 25624576, 25624704, 50594816, 44320640, 58851328,
  58851456, 8880896, 42304128, 36061184, 36061312, 29802496, 29802624, 58851584, 36013824, 13074816, 6783872, 36061440, 19350144, 29802752, 56803840, 50610816,
  25624960, 10897920, 46465536, 31884032, 60817408, 60833792, 60833920, 492544, 48545792, 48545920, 29802880, 8524032, 60817664, 21446656, 60850176, 60850304,
  48546048, 42304256, 33965056, 25625088, 25251840, 21446912, 52690944, 52691072, 52643200, 60817792, 60834176, 15171584, 15171712, 48546176, 52691200, 60866560,
  60866688, 13027328, 21447040, 15171840, 6768128, 13075072, 35981568, 60866816, 31884160, 58754304, 54739840, 33980416, 33980544, 60834304, 19270144, 56819712,
  58867712, 58867840, 54691328, 33980672, 60866944, 21447168, 60850688, 56819968, 60882944, 60883072, 46465792, 58835840, 29787392, 58803328, 52691456, 33835904,
  60883200, 8881152, 44385152, 15172096, 56820096, 58868096, 60834432, 50626560, 507904, 2605056, 2605184, 25625344, 8849280, 60883328, 21447296, 50626816,
  508160, 2605312, 29674368, 4702208, 4702336, 29803264, 6784128, 56820224, 27721728, 60899328, 60899456, 17268736, 17268864, 508288, 2605440, 46465920,
  27721984, 60899584, 42319872, 42320000, 60818176, 60834560, 44400640, 44400768, 23543808, 23543936, 42320128, 19350528, 33981056, 27722112, 44400896, 40239104,
  40239232, 2605568, 8881280, 54560896, 31899648, 31899776, 52691712, 40239360, 36062080, 58884096, 58884224, 46481408, 46481536, 23544192, 52675712, 54771712,
  54771840, 58884352, 60915712, 60915840, 40239488, 13011328, 56804352, 54771968, 50627200, 31900032, 60915968, 33981184, 40191744, 38158336, 38158464, 56820480,
  56836096, 56836224, 21447552, 60851072, 54772096, 38158592, 46450048, 52707328, 52707456, 27722368, 60899968, 52691840, 31900160, 58819840, 44385408, 52707584,
  15172480, 48562176, 48562304, 46481920, 19365888, 19366016, 40143232, 10993664, 10993792, 48562432, 60916224, 38127104, 19366144, 38143104, 10962560, 10993920,
  40239744, 58803584, 37964928, 60932096, 60932224, 38158848, 48562560, 56804480, 56836608, 19366272, 58884736, 60932352, 36077568, 36077696, 60851200, 52707840,
  54772352, 56723200, 42320640, 60916352, 36077824, 13075584, 44401408, 17253760, 60932480, 48562688, 58900480, 58900608, 25640960, 25641088, 29818880, 29819008,
  58852480, 36077952, 58900736, 19350784, 25641216, 13090816, 13090944, 8719872, 50642944, 50643072, 58819968, 60932608, 23528832, 13091072, 60900224, 58900864,
  50643200, 25641344, 48562816, 29819264, 36078080, 19366528, 60834944, 42320768, 10994304, 48546944, 13091200, 44401536, 60948480, 60948608, 21447808, 60851328,
  56836864, 56836865, 58900992, 25609856, 60948736, 29544192, 21463040, 21463168, 54788096, 56852480, 56852608, 37997568, 33996800, 33996928, 21463296, 44272256,
  54788352, 56852736, 52496896, 4703232, 33997056, 29787776, 42304896, 10994432, 27722752, 60900352, 62914560, 62930944, 15187968, 15188096, 56852864, 29819520,
  56820864, 33997184, 62914816, 62931200, 62947328, 62947456, 13091456, 44417024, 44417152, 50643584, 23448320, 42336256, 42336384, 60835072, 21463552, 44417280,
  52723712, 52723840, 46450304, 58916864, 46497792, 62963712, 62963840, 56690688, 52723968, 62947712, 58901248, 58917120, 46498048, 60964864, 60964992, 54772736,
  40255488, 40255616, 62915072, 62931456, 15188480, 60965120, 2558208, 21463680, 40255744, 27738112, 27738240, 31884800, 62947840, 33997440, 62980096, 62980224,
  56837120, 524288, 48578560, 48578688, 58852736, 40255872, 62980352, 52708352
]

private lemma hc6f4_3 : check4Var781011 3007 c6f4_3 = true := by decide +kernel

private lemma hlc6f4_3 : c6f4_3.length = 1000 := by decide +kernel

private def c6f4_4 : List ℕ := [
  52724224, 524544, 48578816, 58917376, 17285120, 31916032, 31916160, 58901376, 40240256, 23560192, 23560320, 62980480, 17285376, 31916288, 38174720, 38174848,
  40256000, 23560448, 13091712, 13043840, 42336896, 50643840, 38174976, 62996480, 62996608, 17285504, 31916416, 60933120, 58917504, 46498432, 23560576, 62996736,
  23529088, 524800, 56868864, 56868992, 15188736, 50595584, 60965504, 56674432, 27723008, 50659328, 50659456, 17270016, 62996864, 31916544, 60981248, 60981376,
  52708480, 54804480, 54804608, 8912896, 8913024, 54788992, 60981504, 56869248, 52724480, 54804736, 524928, 8913152, 58933248, 58933376, 50659712, 62996992,
  63012864, 63012992, 40208256, 60981632, 58933504, 36093952, 36094080, 62915456, 63013120, 15188864, 56869376, 46482688, 60933248, 19382272, 19382400, 38175360,
  38127488, 58933632, 60916992, 10930688, 44417920, 19382528, 60981760, 50611840, 11010048, 11010176, 36094336, 8913408, 50579456, 52724608, 21464064, 48531200,
  11010304, 46498688, 19382656, 56869504, 58933760, 31916800, 60900736, 29835264, 29835392, 52740096, 52740224, 15173120, 8785024, 25657344, 25657472, 29835520,
  54659328, 63029248, 63029376, 62931968, 8913536, 25657600, 27739008, 62997248, 58787712, 63029504, 50595712, 62980992, 29835648, 58933888, 52740480, 60997632,
  60997760, 63013504, 25657728, 42337280, 25626240, 60949632, 13107200, 13107328, 44433408, 44433536, 31916928, 58917888, 46498816, 46514176, 46514304, 29835776,
  44433664, 52740608, 56853632, 8913664, 42352640, 42352768, 42126592, 50628096, 40256512, 63029760, 58901760, 56885248, 56885376, 44433792, 29820160, 21479424,
  21479552, 27739136, 46514560, 48594944, 48595072, 58949632, 58949760, 21479680, 29835904, 42353024, 63045632, 63045760, 19238144, 58949888, 13107712, 52692608,
  56885632, 40271872, 40272000, 60982144, 21479808, 46514688, 54805376, 50547072, 48595328, 40272128, 54820864, 54820992, 42353152, 15204352, 15204480, 63046016,
  60998272, 58934144, 54821120, 56885760, 31901184, 15204608, 40272256, 21479936, 54789376, 44434048, 50675712, 50675840, 33998080, 58950144, 46514816, 54821248,
  50383872, 65011712, 65028096, 65028224, 56772608, 42353280, 52611456, 62981248, 61014016, 61014144, 27754496, 65044480, 65044608, 11010944, 60982272, 38191104,
  38191232, 54805504, 27754752, 65044736, 48595584, 15204864, 31932416, 31932544, 44434176, 50514560, 23561344, 63062016, 65060864, 65060992, 31932672, 27754880,
  65044864, 48563712, 50676224, 63062272, 65061120, 36094976, 63030144, 10995200, 62997632, 65012224, 23576576, 2637824, 2637952, 17301504, 17301632, 21480192,
  63062400, 65061248, 52756480, 52756608, 60998528, 65077248, 65077376, 38191616, 11011072, 27739392, 52756736, 50676352, 36079104, 65077504, 31932928, 23576960,
  2638208, 40272640, 17301888, 63062528, 65061376, 44370048, 58966016, 58966144, 6832128, 6832256, 65077632, 27755136, 56901632, 56901760, 36110336, 36110464,
  6832384, 63030272, 23577088, 2638336, 56901888, 17302016, 65093632, 65093760, 48595840, 56837760, 52756992, 58966400, 63062656, 6832512, 65093888, 63046528,
  58918272, 56902016, 65028864, 36110720, 63078400, 63078528, 40272768, 52497280, 61014784, 61030400, 61030528, 65094016, 63078656, 46515200, 58966528, 38191872,
  6832640, 61030656, 15205248, 52757120, 56902144, 48547712, 46530560, 46530688, 29836416, 44449792, 44449920, 54837248, 54837376, 23416192, 46530816, 65110016,
  29851648, 29851776, 63030400, 54837504, 48611328, 48611456, 65012608, 65110272, 29851904, 11026432, 11026560, 46530944, 48611584, 42369024, 25673728, 25673856,
  54837632, 11026688, 52757248, 38176128, 65110400, 42369280, 25673984, 65094272, 33982336, 48611712, 54821888, 31933312, 62997888, 15205376, 34029568, 34029696,
  63062912, 44450304, 42369408, 50692096, 50692224, 63079040, 34029824, 65110528, 29852160, 13028096, 61031040, 50692352, 48611840, 60966400, 36111104, 23577472,
  65126400, 65126528, 40288256, 40288384, 48596096, 63094784, 63094912, 13123584, 13123712, 63030528, 40288512, 65045504, 54837888, 63095040, 62981632, 58982400,
  58982528, 29852288, 40273024, 50563584, 63079168, 65126784, 34030080, 58982656, 21495808, 21495936, 63095168, 50692608, 13123968, 6833024, 42369664, 25674368,
  21496064, 56902528, 61046784, 52772864, 52772992, 56918016, 56918144, 31869312, 65126912, 44450560, 61047040, 52773120, 42353920, 56918272, 52692992, 13124096,
  29852416, 31901568, 52757504, 65029248, 50692736, 65078272, 29820672, 61047168, 38207488, 65142784, 65142912, 27755648, 65045632, 42369792, 15220736, 15220864,
  38207744, 65143040, 63046912, 40288896, 50433152, 38144128, 15220992, 31933568, 13124224, 40273152, 61047296, 27770880, 27771008, 38207872, 65143168, 31948800,
  31948928, 56723968, 54822144, 27771136, 65110912, 29852544, 65094656, 31949056, 63014400, 21496448, 525952, 23577728, 2638976, 44434816, 63111168, 63111296,
  27771264, 65143296, 40289024, 61047424, 54853632, 54853760, 63111424, 13124352, 58853504, 67108864, 67125248, 67125376, 54853888, 50514816, 29804672, 58983168,
  61015296, 67109120, 67125504, 67141632, 67141760, 50449536, 46531584, 31949312, 21496576, 54854016, 65159168, 65159296, 62949120, 56902784, 17317888, 36126720,
  36126848, 52741632, 65159424, 557056, 67158016, 67158144, 17318144, 46546944, 46547072, 11027456, 63095680, 557312, 67158272, 48627712, 4751360, 4751488,
  58998784, 58998912, 44466176, 61063168, 61063296, 48627968, 4751616, 60999168, 58999040, 67158400, 44466432, 61063424, 46547328, 67174400, 67174528, 63111808,
  44434944, 6848512, 6848640, 4751744, 50708480, 50708608, 17318400, 44466560, 61063552, 6848768, 67109504, 557568, 50708736, 61015424, 42385408, 42385536,
  65127424, 29852800, 67174784, 56886784, 67142272, 48628224, 56934400, 56934528, 58999296, 50708864, 44466688, 61063680, 19367936, 8945664, 67190784, 63127552,
  63127680, 29868032, 29868160, 65175552, 65175680, 8945920, 67191040, 19415040, 19415168, 29868288, 67126016, 65175808, 52789248, 52789376, 48628352, 19415296,
  27771776, 58999424, 8946048, 67191168, 52789504, 56919040, 29868416, 34045952, 34046080, 50661120, 65159936, 40304640, 40304768, 52725632, 56934912, 34046208,
  60999296, 52789632, 11042816, 11042944, 67158784, 8946176, 67191296, 67207168, 67207296, 29868544, 11043072, 65176064, 34046336, 48628480, 4752128, 67207424,
  40305024, 11027712, 44466944, 61063936, 52789760, 42370304, 25675008, 11043200, 67142528, 21496960, 54561792, 27771904, 67207552, 67175168, 8946304, 34046464,
  63128192, 6849280, 29868672, 40305152, 65176192, 54870016, 54870144, 25301504, 19415680, 67158912, 11043328, 50693376, 61079552, 61079680, 42386176, 67207680,
  13139968, 13140096, 48628608, 4752256, 65191936, 65192064, 56935168, 44467072, 67223552, 59015168, 59015296, 46531968, 65192192, 8946432, 67191552, 63128320,
  67223808, 59015424, 67175296, 11043456, 65111424, 13140352, 6849408, 19415808, 63143936, 63144064, 65160192, 50677376, 52790016, 67223936, 59015552, 36127744,
  63144192, 13076864, 42370432, 42386304, 61080064, 36079744, 36111872, 34046720, 13140480, 61015680, 61048064, 40305408, 65192448, 63144320, 4752384, 63112320,
  31965184, 31965312, 11043584, 67191680, 27787264, 27787392, 54870656, 15237120, 15237248, 56724224, 67110016, 67126400, 27787520, 61080192, 48644096, 56950784,
  46563328, 67239936, 67240064, 48596736, 50709504, 31965568, 48644352, 56951040, 46563584, 67240192, 59015808, 65160320, 15237504, 50724864, 50724992, 17319040,
  40305536, 44451328, 60918016, 44482560, 44482688, 50725120, 67240320, 11043712, 36143104, 36143232, 54822656, 44482816, 27787776, 65208320, 65208448, 15237632,
  36143360, 29869056, 50725248, 65176576, 23609344, 23609472, 48644608, 56951296, 44482944, 67240448, 56919424, 19352064, 23609600, 52805632, 52805760, 36112000,
  52595712, 31965824, 65208704, 62916736, 60999552, 52805888, 34031104, 42401792, 42401920, 23609728, 69206016, 69222400, 69222528, 61095936, 61096064, 42402048,
  36143616, 46563968, 67256320, 67256448, 69238784, 2670592, 2670720, 67208192, 65127936, 63160320, 63160448, 558336, 69239040, 2670848, 50725504, 4767744,
  4767872, 63160576, 61096320, 54708992, 44483200, 69255168, 69255296, 4768000, 19416192, 69239168, 59031552, 59031680, 54838912, 69255424, 54886400, 54886528,
  46564096, 67240704, 6864896, 6865024, 4768128, 61096448, 54886656, 62982272, 34047104, 6849792, 29884416, 29884544, 40321024, 40321152, 69271552, 69271680,
  13140992, 63160832, 29884672, 54886784, 40321280, 31966080, 69271808, 6865280, 34062336, 34062464, 23562368, 69206656, 69223040, 69255680, 65224704, 65224832,
  19431424, 19431552, 59032064, 69271936, 23610112, 69239424, 65224960, 63128832, 25706496, 25706624, 6865408, 67272704, 67272832, 34062720, 54741632, 69287936,
  69288064, 65128064, 29884928, 67272960, 40321536, 19431808, 69272064, 69288192, 44483456, 61032192, 69206784, 59032192, 15190272, 25706880, 48564608, 54887040,
  56967168, 56967296, 67257088, 11059200, 11059328, 2671360, 65225216, 15238144, 56967424, 63161088, 59016320, 11059456, 54855168, 40321664, 48645120, 69272192,
  25707008, 67240960, 38240256, 38240384, 52774528, 56967552, 56919680, 69288448, 69304320, 69304448, 38240512, 56935808, 42402688, 50725888, 54887168, 65225344,
  69304576, 19432064, 63176704, 63176832, 63128960, 35966464, 61112320, 48660480, 48660608, 25707136, 63176960, 11059712, 67273344, 69304704, 50741248, 50741376,
  69288576, 46579712, 21528576, 21528704, 4768640, 27788416, 50741504, 63177088, 34063104, 46579968, 21528832, 61112704, 67289088, 67289216, 65225472, 59032448,
  69304832, 56967808, 67241088, 50741632, 67289344, 67175936, 52822016, 65241088, 65241216, 69320704, 69320832, 67273472, 44498944, 44499072, 52822272, 65241344,
  63145216, 69320960, 67257344, 59047936, 59048064, 27803648, 27803776, 13109376, 21497600, 46580224, 21529088, 59048192, 65241472, 27803904, 69321088, 4768768,
  56967936, 44499328, 61048576, 63177344, 67289600, 19432320, 67192320, 61112960, 15253504, 36159488, 36159616, 65177088, 27788544, 25707392, 52822528, 54902784,
  54902912, 36159744, 46580352, 21529216, 44499456, 13141376, 48645376, 54903040
]

private lemma hc6f4_4 : check4Var781011 4007 c6f4_4 = true := by decide +kernel

private lemma hlc6f4_4 : c6f4_4.length = 1000 := by decide +kernel

private def c6f4_5 : List ℕ := [
  42418176, 42418304, 29885440, 59048448, 40322048, 15253888, 36159872, 34047488, 42418432, 59000448, 69337088, 69337216, 54903168, 56968064, 61113088, 52822656,
  65241728, 56773504, 69337344, 44483840, 56903680, 23625728, 23625856, 67208704, 15254016, 36160000, 21529344, 46353920, 59048576, 67305472, 67305600, 69337472,
  25707520, 37965824, 63096704, 67273728, 67289856, 67305728, 63112960, 69288960, 42418688, 52742400, 23626112, 63193088, 63193216, 52806912, 52822784, 65241856,
  17350656, 56983552, 56983680, 63193344, 44499712, 40322176, 8947328, 69272704, 17350912, 56983808, 69207296, 59048704, 56952192, 40337408, 40337536, 61128704,
  65257472, 65257600, 67257600, 54839296, 69240064, 589824, 2686976, 2687104, 65257728, 67289984, 38241280, 69353472, 71303168, 71319552, 71319680, 4769024,
  4784128, 4784256, 40337792, 29900800, 29900928, 71319808, 71335936, 71336064, 4784384, 34078720, 34078848, 29901056, 23530368, 21449472, 71336192, 48661504,
  69353856, 34078976, 71319936, 6881280, 6881408, 4784512, 50742272, 71352320, 71352448, 46580736, 69337856, 6881536, 63193728, 590336, 34079104, 71352576,
  31966720, 17351296, 56984192, 69353984, 71303680, 71320064, 36160384, 69207424, 6881664, 25722880, 25723008, 29901312, 59064320, 59064448, 67321856, 50757632,
  71368704, 71368832, 2672000, 17141760, 59064576, 42419072, 67322112, 50757888, 71368960, 13141632, 50678016, 38256640, 38256768, 71303808, 25723264, 52838400,
  52838528, 59064704, 46596096, 46596224, 69369856, 69369984, 52742528, 52838656, 36144640, 526848, 46596352, 21529728, 69370112, 40338176, 63031680, 61129472,
  38257024, 71385088, 71385216, 11060480, 11075584, 11075712, 67322368, 46596480, 71369216, 71385344, 11044608, 69354240, 11075840, 71320320, 38177280, 52823168,
  54919168, 54919296, 69321856, 38257152, 63209472, 44515328, 44515456, 52838912, 54919424, 65273856, 65273984, 65226112, 63209728, 44515584, 27804800, 67322496,
  50758272, 65274112, 40338304, 6882048, 61129600, 54919552, 61113600, 71353088, 67274112, 63209856, 71401472, 21544960, 21545088, 67306496, 65274240, 4769280,
  52839040, 71304064, 31997952, 31998080, 61081344, 69370496, 50726528, 63048064, 61145088, 61145216, 31998208, 71336832, 63209984, 44515840, 67322624, 71401856,
  61145344, 65274368, 56999936, 57000064, 19416960, 69386240, 27820032, 67338240, 67338368, 42434560, 36175872, 36176000, 71353216, 69386496, 27820288, 67338496,
  65258496, 42434816, 36176128, 21545472, 69370624, 63210112, 44515968, 57000320, 34063872, 61032704, 69386624, 71417856, 71417984, 71320576, 42434944, 36176256,
  61145600, 71385856, 58756224, 71418112, 11076352, 71369600, 71336960, 27756928, 15254784, 15269888, 15270016, 71402112, 21545600, 69386752, 27820544, 67338752,
  71418240, 15270144, 36176384, 31998592, 63210240, 44516096, 48645888, 46596992, 42419456, 61145728, 58903296, 19352576, 50710528, 42371328, 15270272, 61000192,
  61129856, 65258624, 69338368, 71418368, 65242496, 59080704, 23642112, 23642240, 67338880, 11076480, 42435200, 36176512, 59065344, 59080960, 40353792, 40353920,
  71369728, 15270400, 31998720, 29886080, 71434240, 71434368, 40354048, 71337088, 61145856, 63210368, 65290240, 65290368, 71434496, 54855808, 69402624, 69402752,
  65128704, 34064000, 65290496, 40354176, 69370880, 63225856, 63225984, 67339008, 71353472, 17367040, 17367168, 36112768, 54904192, 63226112, 23642624, 65290624,
  50774016, 50774144, 21530112, 69403008, 11076608, 40338688, 40354304, 31998848, 67354624, 48693248, 34095104, 34095232, 29917184, 29917312, 17367424, 67323008,
  67354880, 48693504, 34095360, 69354752, 29917440, 50774400, 606208, 2703360, 2703488, 15270656, 69387136, 27820928, 67339136, 67355008, 606464, 2703616,
  52839552, 54935552, 54935680, 46612480, 46612608, 71450624, 71450752, 42127488, 50774528, 61161472, 61161600, 46612736, 2703744, 71450880, 15223040, 73400320,
  73416704, 73416832, 34095616, 56757504, 38273024, 38273152, 54935936, 73400576, 73416960, 73433088, 25739264, 25739392, 38273280, 40209664, 61161856, 2703872,
  48662144, 73433344, 19464192, 19464320, 73400704, 73417088, 27821056, 67339264, 71369984, 38273408, 73449472, 57016320, 57016448, 71451136, 44531712, 69419008,
  8994816, 8994944, 73449728, 57016576, 42403712, 63226624, 44531968, 69419264, 8995072, 17367808, 59081600, 23643008, 38273536, 23627264, 34080128, 73449856,
  57016704, 73433600, 25739776, 73465856, 73465984, 8995200, 71451264, 23400704, 67355392, 48694016, 19464704, 73466112, 29917952, 38145152, 71467008, 71467136,
  73400960, 73417344, 73449984, 65306624, 65306752, 11091968, 11092096, 69419520, 73466240, 56985088, 73433728, 65306880, 63210752, 11092224, 17367936, 6866816,
  69306112, 67371008, 67371136, 71467392, 73482240, 73482368, 59097088, 59097216, 65307008, 67371264, 42450944, 32014336, 32014464, 67355520, 63242240, 63242368,
  69419648, 8995456, 42451200, 32014592, 21561344, 21561472, 63242496, 46597504, 4785664, 73482624, 25740032, 36192256, 36192384, 11092480, 69403648, 42451328,
  32014720, 34080256, 19464960, 13189120, 13189248, 63226880, 54936448, 27836416, 27836544, 21561728, 73450240, 13189376, 73482752, 73498624, 73498752, 27836672,
  36192640, 42435840, 42451456, 32014848, 65307264, 73498880, 63242752, 23643264, 69435392, 69435520, 34096128, 59049728, 27836800, 27805440, 73433984, 71483392,
  71483520, 25724416, 73499008, 36192768, 59065856, 73482880, 607232, 71483648, 71370240, 31967360, 31967361
]

private lemma hc6f4_5 : check4Var781011 5007 c6f4_5 = true := by decide +kernel

private lemma hlc6f4_5 : c6f4_5.length = 539 := by decide +kernel

private def c6f3_0 : List ℕ := [
  103044, 250117, 542467, 558342, 217476, 445447, 429192, 477952, 477953, 558467, 574212, 493961, 315392, 315393, 413056, 119424,
  119425, 282757, 477707, 574336, 574337, 542468, 413058, 119426, 477455, 103045, 444565, 574338, 477955, 217477, 573704, 429312,
  429313, 315395, 233737, 413059, 184832, 184833, 282385, 429314, 574339, 168454, 184590, 315274, 184834, 510215, 542469, 477956,
  282758, 558090, 347788, 347912, 429315, 558469, 413060, 526464, 526465, 510336, 510337, 574340, 217478, 525202, 574087, 526466,
  461703, 445568, 445569, 119307, 331655, 250119, 573577, 429316, 266496, 266497, 299017, 477329, 574464, 558592, 558593, 135808,
  135809, 298893, 233856, 233857, 574466, 558594, 445571, 135810, 510216, 233738, 233858, 21006, 200597, 266499, 542592, 542593,
  429317, 574467, 558595, 4746, 494208, 494209, 542594, 233859, 315275, 445572, 299136, 299137, 494210, 314899, 413062, 119430,
  266500, 396053, 299138, 542595, 461824, 21248, 21249, 135812, 526469, 494211, 233860, 347789, 461826, 21250, 363920, 37632,
  37633, 299018, 445573, 135691, 184838, 102549, 542596, 37634, 201216, 201217, 21251, 86665, 494212, 574592, 574593, 152074,
  201218, 315399, 54016, 54017, 37635, 574594, 233739, 526470, 152192, 152193, 54018, 347914, 461828, 201219, 477709, 542597,
  589824, 589952, 589953, 184716, 429319, 494213, 509331, 54019, 589826, 589954, 590080, 590081, 574470, 152195, 558720, 558721,
  201220, 282761, 590082, 477835, 395546, 589827, 558722, 477960, 478080, 478081, 54020, 590208, 590209, 217481, 542598, 590083,
  526592, 526593, 86666, 590210, 494214, 429070, 445575, 346779, 526594, 589956, 299142, 345761, 152075, 478083, 574597, 429320,
  590211, 250240, 510464, 86784, 590336, 590337, 574720, 542720, 542721, 282880, 282881, 86786, 590338, 508183, 574722, 542722,
  478084, 282882, 589957, 590212, 21132, 86040, 250243, 413184, 413185, 590339, 168576, 168577, 542723, 574598, 282883, 396928,
  429440, 429441, 168578, 509586, 574345, 590464, 590465, 396930, 429442, 250244, 510468, 86788, 413187, 590466, 574724, 168579,
  589830, 103168, 103169, 217233, 396931, 429443, 573708, 201100, 380672, 380673, 445696, 445697, 558474, 494336, 494337, 413188,
  380674, 557072, 445698, 510469, 86789, 494338, 103171, 558848, 558849, 331283, 282885, 590214, 542348, 380675, 590592, 590593,
  526598, 330904, 494339, 509967, 461832, 589831, 590594, 574848, 574849, 103172, 19872, 168581, 558851, 574473, 558601, 574850,
  380676, 429445, 364416, 364417, 590342, 461952, 461953, 542726, 119552, 119553, 364418, 558348, 574851, 461954, 200976, 558852,
  119554, 461456, 103173, 315278, 396560, 184960, 184961, 364419, 152200, 380677, 461955, 445701, 445327, 184962, 494341, 590720,
  590721, 526720, 526721, 461708, 282639, 590470, 250247, 590722, 542848, 266624, 266625, 574727, 542727, 461956, 282887, 590597,
  542850, 266626, 151827, 413067, 590723, 558602, 526723, 135818, 574853, 201225, 445702, 233984, 233985, 348160, 348161, 168583,
  526600, 478208, 478209, 510592, 510593, 348162, 461957, 590724, 135936, 135937, 590471, 510594, 494218, 119186, 590598, 266257,
  574976, 574977, 348163, 86792, 590344, 542476, 478211, 574854, 590848, 590849, 558222, 590089, 461834, 135939, 510347, 445703,
  590850, 460823, 526725, 233988, 573454, 574979, 445579, 413192, 119558, 478212, 266629, 510596, 558855, 590851, 573710, 396936,
  135940, 526601, 558603, 590599, 135819, 4992, 21376, 21377, 574980, 201344, 201345, 574348, 233989, 4994, 21378, 590726,
  37760, 37761, 478213, 510473, 510597, 590345, 101792, 364423, 37762, 331904, 331905, 21379, 184844, 119559, 494464, 494465,
  557968, 152320, 152321, 54144, 54145, 37763, 494466, 558856, 413312, 590976, 590977, 54146, 477586, 4996, 331907, 526476,
  413314, 590978, 4626, 494467, 590727, 558477, 152323, 574856, 397056, 397057, 86670, 445824, 445825, 413315, 590979, 70528,
  70529, 575104, 575105, 445826, 574476, 606208, 606336, 606337, 590854, 575106, 526848, 526849, 590346, 606210, 606338, 606464,
  606465, 590980, 526850, 494094, 70531, 184968, 575107, 606466, 510599, 380800, 380801, 606339, 494220, 135943, 462080, 462081,
  606592, 559104, 559105, 445828, 86912, 86913, 462082, 70532, 606594, 559106, 590981, 542097, 86914, 606212, 380803, 331537,
  37766, 509334, 591104, 168704, 168705, 606595, 315648, 315649, 526477, 606720, 606721, 168706, 510720, 510721, 315650, 266384,
  70533, 606722, 575109, 54150, 510722, 494346, 462084, 591107, 168707, 559108, 4999, 364544, 364545, 574477, 606723, 558858,
  606469, 510723, 478336, 478337, 460697, 37767, 590602, 477966, 397062, 542857, 606848, 606849, 413195, 429074, 315652, 462085,
  364547, 606724, 606850, 494471, 510724, 86917, 606342, 478339, 54151, 299024, 575232, 575233, 233993, 413319, 590983, 606851,
  119562, 151324, 575234, 364548, 168709, 5000, 21384, 315653, 526604, 380806, 478340, 184091, 249624, 510725, 462086, 575235,
  606598, 559110, 606852, 606976, 606977, 70288, 575111, 590730, 216351, 119680, 119681, 606978, 364549, 331412, 348288, 348289,
  542858, 119682, 543104, 543105, 606471, 475549, 348290, 494592, 494593, 606726, 543106, 606853, 510726, 558606, 119683, 494594,
  266385, 589837, 559232, 559233, 299392, 299393, 559111, 543107, 397064, 86919, 559234, 526976, 234112, 234113, 542606, 70536,
  135946, 119684, 478342, 526978, 607104, 607105, 348292, 559235, 168711, 299395, 543108, 315655, 607106, 135572, 606727, 494596,
  526979, 234115, 152329, 494096, 606981, 494348, 526731, 461206, 249118, 136064, 429696, 429697, 299396, 542859, 462088, 348293,
  364551, 413440, 413441, 526980, 445952, 445953, 590604, 478343, 494597, 413442, 282893, 575360, 591360, 591361, 136067, 429699,
  70537, 201354, 332032, 332033, 591362, 299397, 413443, 606345, 37770, 397184, 397185, 526857, 526981, 607232, 607233, 462208,
  462209, 397186, 201472, 201473, 135823, 607234, 494474, 462210, 525590, 413444, 201474, 364552, 445956, 590859, 5120, 21504,
  21505, 606601, 607235, 575364, 462211, 86921, 5122, 21506, 606983, 37888, 37889, 429701, 234118, 557588, 119687, 299151,
  397066, 37890, 380928, 380929, 21507, 607236, 184471, 462212, 558861, 575114, 380930, 478464, 54272, 54273, 37891, 590605,
  331665, 250254, 526858, 283136, 283137, 37771, 5124, 380931, 574861, 136070, 397189, 559360, 559361, 201231, 607360, 607361,
  478467, 54275, 574607, 559362, 445958, 297506, 607362, 413198, 70656, 70657, 380932, 575366, 591366, 591488, 591489, 5125,
  70658, 445584, 332038, 607363, 54276, 591490, 184973, 315776, 315777, 397190, 37893, 283140, 364672, 364673, 136071, 315778,
  445835, 606730, 591491, 622592, 622720, 622721, 607364, 557844, 494720, 494721, 606219, 622594, 622722, 622848, 622849, 217856,
  217857, 364675, 217238, 364554, 168832, 168833, 427041, 217858, 622595, 622723, 119689, 558354, 168834, 494723, 622976, 622977,
  119441, 331916, 622851, 543113, 217859, 606603, 622978, 607488, 607489, 168835, 429704, 622596, 622724, 525591, 591493, 607490,
  494724, 413448, 575242, 622979, 21511, 622852, 557589, 623104, 623105, 590861, 396312, 103424, 103425, 364677, 607366, 623106,
  397068, 510731, 332040, 103426, 622597, 622725, 622980, 348416, 348417, 494725, 590479, 606986, 623107, 591494, 622853, 348418,
  103427, 54279, 201480, 573715, 217490, 168837, 591616, 591617, 623232, 623233, 136073, 429705, 348419, 380687, 591618, 623108,
  623234, 380812, 413449, 429824, 429825, 446080, 446081, 540696, 607493, 37896, 559242, 429826, 559488, 299520, 299521, 185216,
  185217, 478222, 413568, 413569, 559490, 299522, 493464, 185218, 607616, 607617, 413570, 478472, 543360, 543361, 591620, 477970,
  607618, 623360, 623361, 283144, 543362, 575616, 575617, 413571, 348421, 623362, 461967, 429828, 445837, 575618, 607368, 5129,
  21513, 543363, 397312, 397313, 559492, 299524, 623363, 185220, 70664, 623237, 397314, 103430, 478592, 478593, 574609, 396944,
  607620, 69661, 606860, 332160, 332161, 5006, 446085, 397315, 494099, 623364, 332042, 332162, 607495, 575620, 299525, 462093,
  185221, 478595, 623488, 623489, 622728, 527232, 527233, 462218
]

private lemma hc6f3_0 : check3Var81011 5546 c6f3_0 = true := by decide +kernel

private lemma hlc6f3_0 : c6f3_0.length = 1000 := by decide +kernel

private def c6f3_1 : List ℕ := [
  332163, 607621, 623490, 590097, 623111, 527234, 494478, 217864, 103431, 152334, 623365, 381056, 381057, 446086, 575621, 591744,
  591745, 70665, 527235, 381058, 559494, 299526, 622984, 591746, 86424, 607744, 607745, 201600, 201601, 574991, 413451, 607496,
  381059, 607746, 623492, 201602, 591747, 527236, 262571, 494604, 575371, 623366, 364432, 478474, 332165, 575622, 607747, 623112,
  201603, 494729, 446087, 623616, 623617, 21266, 622857, 5248, 21632, 21633, 397318, 623618, 283264, 283265, 527237, 5250,
  21634, 607748, 38016, 152576, 152577, 607623, 462094, 622985, 623619, 543367, 38018, 152578, 250624, 559616, 559617, 250006,
  591749, 283267, 575623, 524315, 250626, 54400, 575744, 575745, 315904, 315905, 607749, 623620, 201605, 54402, 575746, 511104,
  511105, 250627, 559619, 622602, 283268, 299528, 590991, 511106, 494730, 478599, 54403, 575747, 591372, 543488, 543489, 591750,
  332167, 70784, 70785, 364558, 623744, 623745, 151327, 590609, 5253, 70786, 607872, 607873, 623746, 54404, 575748, 623495,
  315908, 623241, 607874, 38021, 152581, 70667, 70787, 511108, 591872, 591873, 397320, 364433, 429833, 250629, 559621, 607875,
  591874, 119569, 575246, 623622, 591751, 168960, 446208, 446209, 21638, 70788, 167584, 332168, 429952, 429953, 446210, 231847,
  348544, 462464, 638976, 639104, 639105, 543369, 86551, 348426, 348546, 462466, 638978, 639106, 639232, 639233, 543493, 591119,
  591876, 429955, 70789, 413696, 413697, 348547, 527360, 527361, 639107, 510735, 543118, 413698, 5255, 639360, 639361, 511110,
  413328, 639235, 397197, 429834, 103552, 103553, 607245, 38023, 413699, 462468, 638980, 527363, 103554, 543494, 589971, 185226,
  397072, 70790, 639363, 526990, 267008, 267009, 639488, 639489, 607626, 103555, 607878, 397440, 397441, 429957, 639490, 525466,
  233624, 348549, 462469, 608000, 608001, 639364, 266264, 575872, 575873, 267011, 494976, 494977, 103556, 639237, 559744, 559745,
  185344, 185345, 494978, 152584, 413701, 168966, 559746, 639616, 639617, 623751, 607753, 119936, 119937, 559624, 234368, 234369,
  348550, 462470, 638982, 119938, 332288, 332289, 234370, 607500, 315912, 592000, 592001, 608004, 332290, 591879, 624000, 624001,
  119939, 592002, 494980, 234371, 381184, 381185, 624002, 639493, 185348, 332291, 168967, 446215, 381186, 639366, 543616, 543617,
  639744, 639745, 575627, 624003, 608005, 348551, 543618, 638983, 511232, 511233, 607880, 494981, 332292, 250633, 559625, 559749,
  511234, 592004, 606864, 543619, 267014, 639747, 624004, 575753, 639621, 315913, 380942, 136320, 136321, 511235, 606225, 234373,
  511113, 589972, 639367, 136322, 54286, 332293, 543620, 575878, 639748, 103559, 592005, 623626, 429960, 299532, 559750, 624005,
  136323, 639872, 639873, 639112, 608128, 608129, 607374, 639622, 607628, 639874, 38026, 119942, 608130, 86929, 364928, 364929,
  397447, 639749, 461971, 136324, 332294, 283392, 283393, 624128, 624129, 608131, 607247, 591121, 575879, 283394, 624006, 624130,
  315914, 250260, 397324, 364931, 381190, 185351, 168969, 527488, 527489, 316032, 316033, 622606, 624131, 250752, 250753, 527490,
  576000, 21760, 21761, 234375, 152704, 152705, 364932, 446336, 446337, 21762, 640000, 38144, 38145, 283396, 316035, 446338,
  429460, 283275, 592128, 592129, 413705, 430080, 430081, 559872, 559873, 152707, 592130, 136326, 446339, 430082, 478848, 478849,
  38147, 316036, 559627, 543623, 315414, 250756, 478850, 592131, 576004, 21764, 430083, 119944, 559875, 511239, 234376, 446340,
  364057, 639878, 640004, 478851, 413824, 413825, 183969, 639497, 527493, 348672, 70912, 70913, 413826, 430084, 250757, 559876,
  136327, 218112, 218113, 495104, 495105, 152709, 478852
]

private lemma hc6f3_1 : check3Var81011 6546 c6f3_1 = true := by decide +kernel

private lemma hlc6f3_1 : c6f3_1.length = 455 := by decide +kernel

private def c7f4_0 : List ℕ := [
  258, 32770, 33024, 4194560, 4227072, 4227200, 4227201, 384, 2097536, 2113920, 49152, 2146304, 2146432, 6291456, 6307840, 6307968,
  6307969, 33152, 4194688, 49408, 2146560, 4243456, 4243584, 6324224, 6324352, 6324353, 4194690, 49410, 4227456, 512, 4243712, 2114048,
  6324480, 6324481, 49536, 65536, 2162688, 2162816, 6308224, 33280, 6340608, 8388608, 8404992, 8405120, 65792, 2162944, 4259840, 4259968,
  4259969, 6340864, 8388864, 8421376, 8421504, 8421505, 4259842, 4260096, 49664, 2146816, 640, 65920, 8421632, 8421633, 8388611, 4260098,
  6340992, 6356992, 6357120, 4243968, 8437760, 2179072, 2179200, 2179201, 6340994, 6356994, 6357248, 8421760, 8421761, 8438016, 10485760, 10502144,
  10502272, 66048, 2163200, 2163201, 65796, 49792, 6341120, 10486016, 10518528, 10518656, 10518657, 2179203, 8438144, 8454144, 8454272, 2097920,
  4244096, 10518784, 6373376, 6373504, 6373505, 8454146, 8454400, 10502528, 33536, 10534912, 10535040, 6373632, 6373633, 98304, 2195456, 2195584,
  10518912, 10518913, 10535168, 2179584, 8389248, 8454528, 98560, 2195712, 4292608, 4292736, 6373760, 6373761, 12582912, 12599296, 8470528, 8470656,
  8470657, 4292864, 10551296, 10551424, 4244224, 12583168, 12615680, 12615808, 12615809, 896, 2098048, 6389760, 6389888, 6389889, 12615682, 12615936,
  4292992, 4292993, 66304, 2163456, 6390016, 12599680, 8470912, 12632064, 12632192, 10486400, 10551680, 98816, 2195968, 4260608, 114688, 2211840,
  2211968, 2211969, 8422144, 10567680, 10567808, 2147200, 4293120, 8486912, 8487040, 4308992, 4309120, 12599808, 10567936, 6374016, 6374017, 12632448,
  12648448, 12648576, 4309248, 14680064, 14696448, 14696576, 115072, 2212224, 98944, 12648704, 12648705, 10568064, 6406144, 14712832, 14712960, 8487296,
  8487297, 4309376, 6341504, 4293248, 8405888, 6406400, 14713088, 12583552, 12648832, 8471168, 8471169, 14680448, 10584064, 10584192, 14729216, 14729344,
  4228096, 12664832, 12664960, 12664961, 6406528, 10584320, 6390400, 131072, 8503296, 8503424, 12665088, 6357888, 99072, 2196224, 12648960, 2179968,
  131328, 8503552, 4325376, 4325504, 10584448, 10584449, 14729600, 14745600, 14745728, 12665216, 6406656, 4325632, 12600064, 8471296, 10568320, 131456,
  14745856, 10552064, 8487552, 16777216, 16793600, 6422528, 6422656, 8455040, 8455041, 10552066, 12681216, 12681344, 16777472, 16809984, 16810112, 14745984,
  4211840, 4211841, 12681218, 12681472, 12681473, 131584, 16810240, 6406784, 14761984, 14762112, 14762113, 16777600, 16793984, 6422912, 16826368, 16826496,
  4325888, 8519680, 8519808, 6308992, 6308993, 16810368, 8487680, 16826624, 147456, 2244608, 2244736, 10503168, 12665472, 12665473, 8487682, 12649216,
  14762368, 147712, 2244864, 4341760, 4341888, 6390656, 16826752, 16842752, 16842880, 8520064, 8520065, 12697600, 12697728, 4326016, 6374400, 8406144,
  16843008, 14778368, 14778496, 4260992, 12697856, 10535936, 10616832, 10616960, 115584, 2212736, 14778624, 4342144, 18874368, 18890752, 18890880, 10617088,
  6423168, 8487808, 8487809, 12697984, 4293632, 18874624, 18907136, 18907264, 16859136, 16859264, 12649344, 12649345, 4293634, 14680960, 10617216, 18907392,
  2147584, 16859392, 8536064, 8536192, 18874752, 18891136, 14746368, 18923520, 18923648, 12698112, 4244736, 8536320, 8520320, 10519680, 18907520, 14778880,
  18923776, 163840, 14794752, 14794880, 12713984, 12714112, 10584960, 6374528, 14730112, 12681984, 164096, 14795008, 4358144, 4358272, 4342400, 18923904,
  18939904, 16875520, 16875648, 8487936, 18907648, 4358400, 16859648, 10633216, 10633344, 18940160, 16875776, 1408, 12714368, 16827136, 16827137, 6455296,
  6455424, 10617472, 12600448, 8471680, 4358528, 18924032, 6358272, 18875008, 6455552, 16875904, 2180352, 12616832, 12616833, 16778112, 20971520, 20987904,
  20988032, 18956288, 18956416, 16859776, 12682112, 12682113, 16843520, 20971776, 21004288, 21004416, 18956544, 14811136, 14811264, 8536704, 18940416, 16876032,
  14779136, 21004544, 16891904, 16892032, 14811392, 12730368, 12730496, 20988288, 16827264, 21020672, 21020800, 16892160, 164480, 6455808, 12730624, 12714624,
  21004672, 21004673, 180224, 2277376, 2277504, 18907904, 8406400, 4358784, 14681216, 14697600, 18972672, 18972800, 2277632, 4374528, 4374656, 18956800,
  10649600, 10649728, 21037056, 21037184, 21037185, 12698496, 4374784, 10552576, 10552577, 10649856, 180608, 21037312, 21037313, 6358400, 6358401, 10552578,
  6471680, 6471808, 18973056, 12730880, 14763008, 4374912, 18875264, 21021184, 10649984, 6471936, 21037440, 16908288, 14827520, 14827648, 4228608, 18940672,
  180736, 2277888, 16860032, 21053440, 21053568, 14827776, 14811776, 4326528, 6472064, 23068672, 23085056, 18989056, 8568832, 8568960, 12746752, 12746880,
  21037568, 18924416, 23068928, 23101440, 23101568, 8569088, 8569089, 12747008, 16778368, 16794752, 6423680, 21053824, 23101696, 180864, 6472192, 12682368,
  18957056, 23069056, 23085440, 18989440, 23117824, 23117952, 12747136, 21005056, 4375168, 16908800, 14828032, 196608, 21069824, 21069952, 10552704, 10552705,
  4375170, 10665984, 10666112, 16827520, 196864, 21070080, 4390912, 4391040, 23085568, 18989568, 10666240, 6472320, 16924672, 23134208, 23134336, 4391168,
  2115200, 23101952, 2278144, 196992, 19005440, 14843904, 14844032, 14828160, 20972416, 6488064, 6488192, 18957184, 4375296, 19005696, 14844160, 10650368,
  12715008, 21037824, 6488320, 8488320, 16925056, 23134592, 18989696, 8569472, 4359168, 197120, 21070336, 10617984, 19005824, 21086208, 23150592, 12763136,
  12763264, 6488448, 18891904, 21021568, 4391424, 8585216, 8585344, 23150848, 12763392, 14714240, 16925184, 23134720, 181120, 25165824, 25182208, 25182336,
  25182337, 14714242, 19005952, 14844416, 18973568, 21086592, 25166080, 25198592, 25198720, 23085824, 18989824, 8569600, 10666624, 8585600, 2245888, 2245889,
  25198848, 4391552, 23102208, 132480, 21005312, 19021824, 19021952, 23166976, 25214976, 25215104, 10682368, 10682496, 212992, 2310144, 2310272, 25198976,
  23167232, 25215232, 25215233, 10682624, 6488704, 213248, 21102592, 4407296, 4407424, 2213376, 197376, 25166336, 25182720, 19022208, 181248, 21102848,
  4407552, 25231360, 25231488, 23069568, 213376, 2310528, 8569728, 10520192, 21086848, 23151232, 6504448, 6504576, 23134976, 23102336, 21102976, 4407680,
  8585856, 6375040, 6375041, 6504704, 14844672, 23167488, 25215488, 8537344, 23183360, 23183488, 213504, 2310656, 6472704, 21005440, 23118720, 23118721,
  14812288, 23183616, 25247744, 25247872, 21103104, 4407808, 8601600, 8601728, 14828544, 12715264, 12731520, 25248000, 21086976, 23151360, 19038208, 19038336,
  23183744, 4359424, 23167616, 25215616, 8585984, 10683008, 16957440, 21118976, 21119104, 4261632, 27262976, 27279360, 27279488, 25182976, 8601984, 16957696,
  21119232, 21103232, 4407936, 27263232, 27295744, 27295872, 19038592, 21038208, 18875776, 18892160, 18892161, 25264128, 25264256, 27296000, 16957824, 14876672,
  14876800, 23199744, 23199872, 27279744, 25264384, 27312128, 2326528, 2326656, 14876928, 10683136, 23200000, 213760, 27296128, 10667008, 27312384, 2326784,
  4423680, 4423808, 4391936, 25264512, 16957952, 21119488, 4408064, 14877056, 27263488, 4423936, 12731648, 8521216, 14714496, 27312512, 27328512, 27328640,
  25232128, 8602240, 27296256, 6520832, 6520960, 6489088, 6489089, 27328768, 4424064, 12795904, 12796032, 10585728, 25280512, 25280640, 25280641, 19054592,
  21135360, 21135488, 12796160, 27312640, 2327040, 25280768, 27328896, 23184128, 19054848, 21135616, 23151616, 6521216, 6521217, 10553088, 4424192, 27344896,
  27345024, 12796288, 23216128, 23216256, 25280896, 8602368, 25264768, 19054976, 27345152, 25166848, 14877312, 23216384, 27329024, 19038976, 19038977, 19054978,
  27312768, 6521344, 23135360, 25199616, 6505344, 16958208, 21119744, 27345280, 21054720, 27263744, 23216512, 4424320, 8537600, 19055104, 21135872, 23086336,
  29360128, 29376512, 29376640, 27296512, 10715136, 25296896, 25297024, 14763648, 27361280, 27361408, 29392896, 29393024, 25248640, 10715392, 25297152, 2278784,
  23216640, 27361536, 21103616, 29393152, 12796544, 2327296, 245760, 2342912, 2343040, 29376896, 19055232, 29409280, 29409408, 25297280, 21038464, 246016,
  2343168, 21151744, 21151872, 25183360, 29409536, 27280256, 6505472, 10585856, 19070976, 19071104, 21152000, 23232512, 23232640, 23216768, 246144, 2343296,
  14780032, 19071232, 12812288, 12812416, 29425664, 29425792, 27361792, 16909696, 29393408, 27377664, 27377792, 12812544, 23168128, 29425920, 19055360, 21136128,
  16990208, 16990336, 27377920, 23232896, 246272, 2343424, 25313280, 25313408, 8570240, 16990464, 12812672, 29360768, 29426048, 29426049, 27345664, 25313536,
  8634368, 8634496, 16958464, 27361920, 12764416, 29442048, 29442176, 27280384, 16990592, 8634624, 8586496, 8423424, 181760, 6521728, 29442304, 6505600,
  12812800, 246400, 29426176, 12796800, 18974208, 8488832, 29409920, 27378176, 8634752, 14909440, 14909568, 14877696, 21152384, 29442432, 16990720, 29360896,
  29377280, 27313152, 27394048, 27394176, 25313792, 10731520, 10731648, 27362048, 16926080, 29393664, 21168128, 21168256, 23248896, 23249024, 29458432, 31457280,
  31473664, 31473792, 2311424, 21168384, 27378304, 23249152, 2343680, 29458688, 31457536, 31490048, 31490176, 16990848, 21120128, 10731904, 20989568, 25329664,
  2359296, 2359424, 31490304, 23070208, 23249280, 12796928, 29458816, 31457664, 25329920, 2359552, 31506432, 31506560, 21136384, 23102976, 10716032, 25297792,
  27394560, 31490432, 27362176, 12828672, 12828800, 14747520, 23200896, 25330048, 2359680, 17006592, 17006720, 27345920, 12828928, 6553600, 6553728, 29474816,
  29474944, 2343808, 17006848, 31522816, 31522944, 25314048, 6553856, 31490560
]

private lemma hc7f4_0 : check4Var891011 17 c7f4_0 = true := by decide +kernel

private lemma hlc7f4_0 : c7f4_0.length = 1000 := by decide +kernel

private def c7f4_1 : List ℕ := [
  29475072, 18974336, 18974337, 12829056, 31523072, 25330176, 2359808, 8635136, 10732160, 17006976, 19071872, 27329664, 29442816, 6553984, 10683776, 29475200,
  31506944, 8650752, 8650880, 31523200, 12813184, 29377536, 29426560, 27264256, 10716160, 12829184, 8651008, 27378560, 31539200, 23265280, 23265408, 17007104,
  14910208, 27297024, 14925824, 21184512, 21184640, 31539456, 23265536, 23265537, 25346048, 25346176, 246784, 14926080, 21184768, 31507072, 23201024, 29410304,
  29491200, 29491328, 8635264, 23249664, 31539584, 23265664, 10747904, 10748032, 10748033, 29491456, 19103744, 19103872, 17007232, 4424960, 14812928, 10748160,
  25346432, 12666880, 29475456, 19104000, 27426816, 31555584, 31555712, 2360064, 29491584, 25200128, 31539712, 23265792, 21022464, 27427072, 31555840, 33554432,
  33570816, 33570944, 19104128, 21071488, 27394944, 27362432, 25346560, 10732416, 278528, 33587200, 33587328, 21120384, 27427200, 31555968, 29491712, 27280768,
  17007360, 278784, 17022976, 4472832, 12845056, 12845184, 29475584, 33554816, 33571200, 29443072, 33603584, 33603712, 4473088, 12845312, 21185152, 23217408,
  278912, 29507584, 29507712, 33603840, 33603841, 19072128, 31571968, 31572096, 23233664, 27313536, 29507840, 4473216, 12845440, 33554944, 23281664, 23281792,
  8651520, 25362432, 25362560, 33619968, 33620096, 19104384, 279040, 23281920, 149504, 29507968, 25362688, 31539968, 21200896, 21201024, 31572352, 27427456,
  17023488, 4473344, 8667136, 8667264, 31474688, 27443200, 27443328, 25346816, 33604096, 25362816, 33555072, 14942208, 14942336, 31491072, 27443456, 29508096,
  25281920, 14813056, 29443200, 279168, 33636352, 33636480, 10618880, 23119616, 29410560, 19104512, 8667520, 19120128, 19120256, 33636608, 4473472, 31588352,
  31588480, 33620480, 12667008, 14942592, 19120384, 33604224, 31540096, 10764288, 10764416, 4392704, 29523968, 29524096, 33636736, 21185408, 33555200, 33571584,
  10764544, 31572608, 25346944, 29524224, 29524225, 21185410, 27378944, 31588736, 33587968, 14942720, 29492096, 29459584, 25363072, 33652736, 33652864, 10764672,
  10748800, 17023744, 29524352, 12845824, 19104640, 29377920, 33652992, 21201536, 10716544, 19120640, 19120641, 17039360, 17039488, 31588864, 27427712, 31556480,
  35651584, 35667968, 25378816, 25378944, 17039616, 12861440, 12861568, 23298048, 23298176, 35651840, 35684352, 35684480, 4489216, 4489344, 27459584, 27459712,
  31604736, 31604864, 33620736, 35684608, 25347072, 4489472, 19120768, 27459840, 35651968, 31604992, 25379200, 35700736, 35700864, 21217280, 33669120, 6586368,
  6586496, 8667904, 35684736, 35684737, 35700992, 29524608, 21217536, 33669376, 6586624, 17039872, 14942976, 29540352, 29540480, 31474944, 35652096, 35668480,
  25379328, 31556608, 25265792, 35701120, 35717120, 35717248, 33669504, 6586752, 35684864, 21104384, 4489728, 8683520, 14958592, 14958720, 31605248, 31605249,
  35684866, 31540352, 23266432, 29540736, 19136512, 19136640, 17040000, 14926976, 21185664, 35701248, 27362816, 21217792, 35717504, 19136768, 17024000, 27444096,
  12862080, 8505600, 23298688, 8683904, 14958976, 35733504, 35733632, 33685504, 33685632, 31621120, 31621248, 31605376, 19136896, 29508608, 35733760, 19104896,
  10780672, 10780800, 31621376, 21153280, 23152512, 19121024, 35701376, 21137024, 21217920, 10780928, 14959104, 25395200, 25395328, 35733888, 21169536, 27475968,
  27476096, 31621504, 19137024, 31458688, 25395456, 33571968, 29540992, 35328, 23314432, 23314560, 21120768, 4489984, 17055744, 17055872, 35749888, 35750016,
  6457472, 23314688, 23266560, 25395584, 29556736, 29556864, 8684160, 35750144, 4473984, 12846208, 35701504, 19023744, 21218048, 29556992, 12877824, 12877952,
  23314816, 149760, 311296, 2408448, 2408576, 17040256, 21233664, 21233792, 33701888, 33702016, 37748736, 37765120, 37765248, 4505600, 4505728, 21233920,
  35734144, 33702144, 33686144, 37748992, 37781504, 37781632, 4505856, 31524224, 27460480, 27428096, 31637504, 31637632, 35750400, 37781760, 21234048, 35766272,
  6602752, 6602880, 37749120, 31637760, 33555712, 37797888, 37798016, 21218176, 35766528, 6603008, 27476608, 18974848, 37781888, 279808, 37798144, 19072640,
  311808, 2408960, 31637888, 23315072, 21234176, 19152896, 19153024, 35766656, 6603136, 37765632, 37765633, 4506112, 8699904, 8700032, 37814272, 37814400,
  19121280, 12862464, 37782016, 23299072, 31589504, 8700160, 14959488, 37814528, 27492352, 27492480, 25395968, 31573248, 25411584, 25411712, 6603264, 29525120,
  27264896, 33718272, 33718400, 37798400, 8700288, 29573120, 29573248, 23315200, 35782656, 35782784, 33718528, 17056512, 29443712, 35750656, 29573376, 37830656,
  37830784, 23330816, 23330944, 19153408, 25411968, 31638144, 4295168, 29541376, 37830912, 33718656, 23331072, 6603392, 37814784, 29573504, 29573505, 29541378,
  35783040, 312064, 2409216, 31653888, 31654016, 17072128, 17072256, 37831040, 14959616, 23331200, 25412096, 8652288, 31654144, 21072000, 17072384, 33718784,
  19153536, 4490368, 23315328, 29573632, 31589632, 31605888, 35783168, 21250048, 37847040, 37847168, 6506496, 31654272, 10765568, 17072512, 35767040, 12894208,
  12894336, 37847296, 21218432, 27492992, 37798656, 31622144, 25331328, 25412224, 12894464, 35799040, 35799168, 327680, 2424832, 2424960, 10619264, 21250432,
  37847424, 31654400, 33734656, 33734784, 327936, 2425088, 4521984, 4522112, 21202304, 35718272, 37831296, 33734912, 23331456, 39845888, 39862272, 39862400,
  8684672, 35799424, 35799425, 328064, 2425216, 21250560, 39846144, 39878656, 39878784, 37863424, 37863552, 25412352, 23299328, 12894720, 29589504, 29589632,
  39878912, 4490496, 37863680, 27460864, 29573888, 25427968, 14991360, 14991488, 39895040, 39895168, 2425344, 31589760, 33686656, 4474368, 25428224, 14991616,
  33735168, 39895296, 21250688, 37847680, 31670272, 8716288, 8716416, 37766144, 37815168, 4506624, 12894848, 39846400, 39862784, 31670528, 8716544, 23250688,
  39895424, 39911424, 35815424, 35815552, 35799680, 39879168, 328320, 37863936, 23283200, 35718400, 39911680, 35815680, 31670656, 8716672, 19072896, 29574016,
  8684800, 4522624, 37879808, 37879936, 14991872, 10749568, 39895552, 37847808, 39846528, 39911808, 10813440, 33751040, 33751168, 35669376, 12894976, 27444736,
  21137408, 19153920, 39927808, 39927936, 33751296, 14943744, 17088512, 17088640, 35799808, 29590144, 37880192, 39928064, 33686784, 31654784, 31622400, 17088768,
  21266432, 21266560, 10813824, 33751424, 27493376, 4522752, 31524608, 35702144, 25412608, 21266688, 39928192, 6587776, 39846656, 39863040, 17088896, 31670912,
  37880320, 21250944, 37847936, 12846720, 35783680, 6603904, 39879424, 29541760, 12910592, 12910720, 37799040, 39944192, 39944320, 35816064, 8587520, 29605888,
  29606016, 12910848, 27525120, 37896192, 37896320, 14992128, 2425728, 39895808, 29606144, 29558016, 19154048, 27525376, 344064, 31686656, 31686784, 31654912,
  12910976, 17073152, 33621632, 39944576, 8717056, 344320, 25444352, 4538368, 4538496, 14731904, 27525504, 37896576, 25380352, 39928448, 19024128, 19185664,
  19185792, 17089152, 4506880, 37864320, 344448, 31687040, 12911104, 12911105, 19185920, 41943040, 41959424, 41959552, 39960576, 39960704, 25444736, 15007744,
  15007872, 37896704, 41943296, 41975808, 41975936, 39960832, 23331968, 19186048, 15008000, 10814208, 344576, 23363584, 23363712, 25282688, 31671168, 8717184,
  16992256, 41943424, 41959808, 12911232, 41992192, 41992320, 8732672, 8732800, 31655040, 39846912, 29606528, 41976192, 37912576, 37912704, 37896832, 8732928,
  29558144, 8701184, 8701185, 23363968, 16927104, 37912832, 14960128, 41943552, 41959936, 14813696, 39961088, 25250048, 35848192, 42008576, 42008704, 2409856,
  16894464, 41976320, 4539008, 12732928, 37912960, 39976960, 39977088, 12911360, 12911361, 23364096, 19186304, 10829824, 10829952, 35783936, 39977216, 17104896,
  17105024, 21282816, 21282944, 31622656, 10830080, 42008960, 23332096, 39961216, 29622272, 29622400, 21283072, 344832, 31687424, 39977344, 42024960, 42025088,
  27444992, 29622528, 39847040, 27541504, 27541632, 25445120, 23364224, 42025216, 31655168, 21283200, 35848704, 42009088, 27541760, 33670784, 19186432, 41992832,
  29622656, 8733312, 12911488, 39977472, 39977473, 33783808, 33783936, 37913216, 41943808, 12926976, 12927104, 27541888, 27526016, 37928960, 37929088, 25460736,
  25460864, 21056000, 12927232, 35718784, 12895488, 29525760, 39993344, 42041344, 42041472, 31671424, 23364352, 14960256, 42025472, 33784192, 35800320, 39993600,
  42041600, 12927360, 33703424, 41992960, 35784064, 360448, 2457600, 2457728, 19202048, 19202176, 17105536, 37913344, 21283456, 35864576, 35864704, 2457856,
  4554752, 4554880, 39847168, 33784320, 41960320, 41960321, 35864832, 12927488, 31622784, 4555008, 6604288, 37929472, 23379968, 23380096, 2457984, 37897216,
  15024128, 15024256, 23299840, 6651904, 6652032, 23380224, 23380225, 39928960, 42057728, 42057856, 10830592, 17089664, 6652160, 39896320, 44040192, 44056576,
  44056704, 42057984, 25445376, 360960, 23380352, 21267584, 19202560, 44040448, 44072960, 44073088, 25461376, 6652288, 6652289, 42025728, 4555264, 40009728,
  40009856, 44073216, 42041984, 29558400, 21023360, 41944064, 37945344, 31719424, 31719552, 44089344, 44089472, 15008768, 27428864, 12911744, 15024640, 37945600,
  31719680, 6652416, 44089600, 19202688, 33784576, 10830720, 33800192, 33800320, 35865216, 17105792, 21299200, 21299328, 27557888, 27558016, 37945728, 33800448,
  17121280, 42074112, 44105728, 44105856, 10846208, 10846336, 44073472, 23380608, 42025856, 17121536, 42074368, 44105984, 4539520, 10846464, 33800576, 17073664,
  35735296, 25429376, 21299584, 42058368, 27558272, 31719936, 35880960, 35881088, 17121664, 42074496, 44106112, 10782464, 10846592, 14683008, 41944192, 35881216,
  25477120, 25477248, 37848576, 44122112, 44122240, 23299968, 25396992, 37929856, 21299712, 25477376, 27558400, 23380736, 44122368, 21283840, 35881344, 42074624,
  40026112, 40026240, 12943360, 12943488, 44089984, 329216, 2426368, 42058496
]

private lemma hc7f4_1 : check4Var891011 1017 c7f4_1 = true := by decide +kernel

private lemma hlc7f4_1 : c7f4_1.length = 1000 := by decide +kernel

private def c7f4_2 : List ℕ := [
  25477504, 40026368, 42025984, 12943616, 33736192, 44040960, 44057344, 361344, 2458496, 33800832, 42090496, 42090624, 35881472, 21299840, 10814848, 37961728,
  37961856, 19218432, 19218560, 42090752, 44138496, 44138624, 25477632, 10846848, 37961984, 44122624, 19218688, 37864960, 19186944, 23396352, 376832, 2473984,
  2474112, 37929984, 42090880, 25461760, 21267840, 6652800, 23396608, 377088, 2474240, 4571136, 4571264, 42042368, 44138880, 33800960, 21283968, 21007104,
  31735808, 15040512, 15040640, 25477760, 25477761, 23396736, 377216, 33816576, 33816704, 31736064, 29655040, 29655168, 6668288, 6668416, 21251712, 19218944,
  33816832, 4571520, 44139008, 29655296, 4555776, 44154880, 44155008, 37897600, 31736192, 15040896, 17008896, 23396864, 377344, 2474496, 44155136, 35897344,
  35897472, 40042496, 40042624, 42106880, 46137344, 46153728, 46153856, 4571648, 8765440, 8765568, 40042752, 4539776, 42107136, 46137600, 46170112, 46170240,
  31606784, 8765696, 17122176, 21315584, 21315712, 33817088, 10847104, 46170368, 29655552, 40042880, 6668800, 42107264, 21315840, 46154112, 21284096, 46186496,
  46186624, 17137664, 17137792, 44155392, 4571776, 19203200, 46170496, 41977216, 37978112, 37978240, 17137920, 21315968, 15041152, 10862592, 44171264, 44171392,
  19219200, 25493504, 25493632, 46154240, 35719168, 29655680, 10862848, 44171520, 46202880, 46203008, 25493760, 31671936, 46170624, 377600, 2474752, 10750208,
  37978496, 46203136, 40027008, 19106048, 12944256, 10862976, 44171648, 44171649, 4571904, 25493888, 35897984, 44041344, 40043136, 46187008, 42107520, 17138176,
  46203264, 42009984, 12896000, 8766080, 42123264, 42123392, 37978624, 33687552, 25445888, 46219264, 46219392, 12959744, 12959872, 42123520, 21316224, 25494016,
  10782720, 19187200, 40058880, 40059008, 12960000, 19203328, 46203392, 23397248, 33832960, 31752192, 19234816, 19234944, 42123648, 4556032, 23412736, 44187648,
  44187776, 33833216, 31752448, 19235072, 46154496, 41977344, 12944384, 23412992, 35913728, 35913856, 40059264, 29671424, 29671552, 46170880, 42075264, 44106880,
  33833344, 35913984, 46235648, 46235776, 29671680, 42059008, 23413120, 393216, 2490368, 2490496, 25364736, 46235904, 44057856, 19219456, 46187264, 44155776,
  393472, 2490624, 15056896, 15057024, 25168640, 44074240, 33833472, 31752704, 19235328, 37994496, 37994624, 15057152, 23413248, 44188160, 27590656, 27590784,
  2490752, 27331200, 37994752, 37946624, 46219904, 6684672, 6684800, 27590912, 46171008, 29671936, 15057280, 21186944, 31736832, 42139648, 42139776, 12944512,
  46236160, 37994880, 19057280, 46252032, 46252160, 393728, 42139904, 21300480, 44204032, 44204160, 44188288, 17138560, 21331968, 21332096, 42075392, 42091648,
  15057408, 8781824, 8781952, 35914368, 37962880, 21332224, 29672064, 37995008, 46220032, 44139648, 8782080, 48234496, 48250880, 48251008, 37816320, 42107904,
  44204416, 40059648, 25509888, 25510016, 48234752, 48267264, 48267392, 33833728, 31752960, 8782208, 46171136, 25510144, 44074368, 15057536, 48267520, 21316608,
  44123392, 46252544, 46252545, 48234880, 48251264, 31736960, 48283648, 48283776, 39994880, 27591296, 25510272, 46187520, 46268416, 46268544, 42124160, 48283904,
  6685312, 33849344, 33849472, 46220160, 37979136, 46268672, 393984, 2491136, 42140288, 35930112, 31768576, 31768704, 40059776, 25494528, 48284032, 48300032,
  48300160, 15057664, 35930368, 31768832, 46268800, 42075520, 40043648, 21332608, 48300288, 44220416, 44220544, 37750912, 8782464, 27591424, 42156032, 42156160,
  8424704, 35930496, 38010880, 38011008, 29687808, 29687936, 48235136, 23429120, 23429248, 23429249, 46268928, 19251200, 19251328, 29688064, 4572416, 33849856,
  48316416, 48316544, 46252800, 14944640, 19251456, 46220288, 42156416, 35930624, 31769088, 48316672, 38011264, 21332736, 29688192, 46284800, 46284928, 23429504,
  8782592, 48284288, 10863744, 19251584, 33833984, 31753216, 46285056, 44220928, 48316800, 31720960, 48235264, 48251648, 40091648, 40091776, 42043008, 27607040,
  27607168, 25510656, 29688320, 25283328, 35930752, 40091904, 40043776, 42140544, 409600, 48332800, 48332928, 15073280, 15073408, 46252928, 48316928, 19203712,
  44139904, 409856, 48333056, 4603904, 4604032, 48284416, 21332864, 27607424, 21316864, 42156672, 378240, 46285312, 4604160, 38011520, 15057920, 29688448,
  409984, 48333184, 44236800, 44236928, 46187776, 48235392, 6701056, 6701184, 35930880, 31769344, 40092160, 44237056, 25510784, 21348352, 21348480, 6701312,
  17025536, 6685696, 10863872, 23413888, 44188800, 44123648, 46301184, 42172416, 42172544, 15073792, 48349184, 25526272, 25526400, 42156800, 6701440, 46301440,
  42172672, 4604416, 35946496, 35946624, 25526528, 21348736, 23429888, 40092288, 21332992, 41977728, 27607680, 17170432, 17170560, 8782848, 46301568, 42172800,
  44237312, 46155136, 48349568, 38027264
]

private lemma hc7f4_2 : check4Var891011 2017 c7f4_2 = true := by decide +kernel

private lemma hlc7f4_2 : c7f4_2.length = 484 := by decide +kernel


private lemma m6_4var_7_5545 (n : ℕ) (h1 : 7 ≤ n) (h2 : n ≤ 5545) : FourVar781011 n := by
  by_cases h_0 : n ≤ 1006
  · exact fourVar781011_of_check c6f4_0 7 n hc6f4_0 (by omega) (by rw [hlc6f4_0]; omega)
  ·
    by_cases h_1 : n ≤ 2006
    · exact fourVar781011_of_check c6f4_1 1007 n hc6f4_1 (by omega) (by rw [hlc6f4_1]; omega)
    ·
      by_cases h_2 : n ≤ 3006
      · exact fourVar781011_of_check c6f4_2 2007 n hc6f4_2 (by omega) (by rw [hlc6f4_2]; omega)
      ·
        by_cases h_3 : n ≤ 4006
        · exact fourVar781011_of_check c6f4_3 3007 n hc6f4_3 (by omega) (by rw [hlc6f4_3]; omega)
        ·
          by_cases h_4 : n ≤ 5006
          · exact fourVar781011_of_check c6f4_4 4007 n hc6f4_4 (by omega) (by rw [hlc6f4_4]; omega)
          ·
            exact fourVar781011_of_check c6f4_5 5007 n hc6f4_5 (by omega) (by rw [hlc6f4_5]; omega)


private lemma m6_3var_5546_7000 (n : ℕ) (h1 : 5546 ≤ n) (h2 : n ≤ 7000) : ThreeVar81011 n := by
  by_cases h_0 : n ≤ 6545
  · exact threeVar81011_of_check c6f3_0 5546 n hc6f3_0 (by omega) (by rw [hlc6f3_0]; omega)
  ·
    exact threeVar81011_of_check c6f3_1 6546 n hc6f3_1 (by omega) (by rw [hlc6f3_1]; omega)


private lemma m7_4var_17_2500 (n : ℕ) (h1 : 17 ≤ n) (h2 : n ≤ 2500) : FourVar891011 n := by
  by_cases h_0 : n ≤ 1016
  · exact fourVar891011_of_check c7f4_0 17 n hc7f4_0 (by omega) (by rw [hlc7f4_0]; omega)
  ·
    by_cases h_1 : n ≤ 2016
    · exact fourVar891011_of_check c7f4_1 1017 n hc7f4_1 (by omega) (by rw [hlc7f4_1]; omega)
    ·
      exact fourVar891011_of_check c7f4_2 2017 n hc7f4_2 (by omega) (by rw [hlc7f4_2]; omega)


/-- **Complete Resolution of Sun's Conjecture 2 at `m = 6`**:
Every natural number `n : ℕ` is representable as `p₇ + p₈ + p₉ + p₁₀ + p₁₁ + p₁₂`. -/
theorem conjecture2_m6_all_nat (n : ℕ) : Conjecture2At 6 n := by
  by_cases hs : n ≤ 6
  · have : ∃ x0 x1 x2 x3 x4 x5 : ℕ,
        polygonalNumber 7 x0 + polygonalNumber 8 x1 + polygonalNumber 9 x2 +
        polygonalNumber 10 x3 + polygonalNumber 11 x4 + polygonalNumber 12 x5 = n := by
      interval_cases n
      · exact ⟨0, 0, 0, 0, 0, 0, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 0, 0, 1, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 0, 1, 1, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 1, 1, 1, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 1, 1, 1, 1, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 1, 1, 1, 1, 1, by norm_num [polygonalNumber]⟩
      · exact ⟨1, 1, 1, 1, 1, 1, by norm_num [polygonalNumber]⟩
    obtain ⟨x0, x1, x2, x3, x4, x5, h⟩ := this
    exact conjecture2At6_of_six x0 x1 x2 x3 x4 x5 n h
  · by_cases hbig : 173400000000000000 ≤ n
    · obtain ⟨x8, x9, x10, x11, x12, h⟩ := fiveVar_8_9_10_11_12_ge_N0 n hbig
      exact conjecture2At6_of_six 0 x8 x9 x10 x11 x12 n (by have h0 : polygonalNumber 7 0 = 0 := rfl; rw [h0, zero_add]; exact h)
    · have h4_all : ∀ k, 7 ≤ k → k ≤ 218266 → FourVar781011 k := by
        intro k hk1 hk2
        by_cases hlow : k ≤ 5545
        · exact m6_4var_7_5545 k hk1 hlow
        · obtain ⟨x7, _, hle, h3⟩ := poly_step_cover_9b ThreeVar81011 7 5546 7000 291
            (by norm_num) (by norm_num) m6_3var_5546_7000 k (by omega)
            (by have ht : polygonalNumber 7 291 + 7000 = 218266 := (by norm_num [polygonalNumber]); omega)
          obtain ⟨x8, x10, x11, hx⟩ := h3
          exact ⟨x7, x8, x10, x11, by omega⟩
      let FiveVar6 := fun k => ∃ x7 x8 x9 x10 x11 : ℕ,
        polygonalNumber 7 x7 + polygonalNumber 8 x8 + polygonalNumber 9 x9 +
        polygonalNumber 10 x10 + polygonalNumber 11 x11 = k
      have h5_all : ∀ k, 7 ≤ k → k ≤ 3402813716 → FiveVar6 k := by
        intro k hk1 hk2
        obtain ⟨x9, _, hle, h4⟩ := poly_step_cover_9b FourVar781011 9 7 218266 31180
          (by norm_num) (by norm_num) h4_all k hk1
          (by have ht : polygonalNumber 9 31180 + 218266 = 3402813716 := (by norm_num [polygonalNumber]); omega)
        obtain ⟨x7, x8, x10, x11, hx⟩ := h4
        exact ⟨x7, x8, x9, x10, x11, by omega⟩
      obtain ⟨x12, _, hle, h5⟩ := poly_step_cover_9b FiveVar6 12 7 3402813716 340281371
        (by norm_num) (by norm_num) h5_all n (by omega)
        (by have ht : polygonalNumber 12 340281371 + 3402813716 = 578957059289886437 := (by norm_num [polygonalNumber]); omega)
      obtain ⟨x7, x8, x9, x10, x11, hx⟩ := h5
      exact conjecture2At6_of_six x7 x8 x9 x10 x11 x12 n (by omega)

/-- **Complete Resolution of Sun's Conjecture 2 at `m = 7`**:
Every natural number `n : ℕ` is representable as `p₈ + p₉ + p₁₀ + p₁₁ + p₁₂ + p₁₃ + p₁₄`. -/
theorem conjecture2_m7_all_nat (n : ℕ) : Conjecture2At 7 n := by
  by_cases hs : n ≤ 16
  · have : ∃ x0 x1 x2 x3 x4 x5 x6 : ℕ,
        polygonalNumber 8 x0 + polygonalNumber 9 x1 + polygonalNumber 10 x2 +
        polygonalNumber 11 x3 + polygonalNumber 12 x4 + polygonalNumber 13 x5 +
        polygonalNumber 14 x6 = n := by
      interval_cases n
      · exact ⟨0, 0, 0, 0, 0, 0, 0, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 0, 0, 0, 1, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 0, 0, 1, 1, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 0, 1, 1, 1, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 1, 1, 1, 1, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 1, 1, 1, 1, 1, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 1, 1, 1, 1, 1, 1, by norm_num [polygonalNumber]⟩
      · exact ⟨1, 1, 1, 1, 1, 1, 1, by norm_num [polygonalNumber]⟩
      · exact ⟨2, 0, 0, 0, 0, 0, 0, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 2, 0, 0, 0, 0, 0, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 2, 0, 0, 0, 0, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 2, 0, 0, 0, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 0, 2, 0, 0, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 0, 0, 2, 0, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 0, 0, 0, 2, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 0, 0, 1, 2, by norm_num [polygonalNumber]⟩
      · exact ⟨0, 0, 0, 0, 1, 1, 2, by norm_num [polygonalNumber]⟩
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, h⟩ := this
    exact conjecture2At7_of_seven x0 x1 x2 x3 x4 x5 x6 n h
  · by_cases hbig : 173400000000000000 ≤ n
    · obtain ⟨x8, x9, x10, x11, x12, h⟩ := fiveVar_8_9_10_11_12_ge_N0 n hbig
      exact conjecture2At7_of_seven x8 x9 x10 x11 x12 0 0 n (by have h13 : polygonalNumber 13 0 = 0 := rfl; have h14 : polygonalNumber 14 0 = 0 := rfl; rw [h13, h14, add_zero, add_zero]; exact h)
    · let FiveVar7 := fun k => ∃ x8 x9 x10 x11 x12 : ℕ,
        polygonalNumber 8 x8 + polygonalNumber 9 x9 + polygonalNumber 10 x10 +
        polygonalNumber 11 x11 + polygonalNumber 12 x12 = k
      have h5_all : ∀ k, 17 ≤ k → k ≤ 311509 → FiveVar7 k := by
        intro k hk1 hk2
        obtain ⟨x12, _, hle, h4⟩ := poly_step_cover_9b FourVar891011 12 17 2500 249
          (by norm_num) (by norm_num) m7_4var_17_2500 k hk1
          (by have ht : polygonalNumber 12 249 + 2500 = 311509 := (by norm_num [polygonalNumber]); omega)
        obtain ⟨x8, x9, x10, x11, hx⟩ := h4
        exact ⟨x8, x9, x10, x11, x12, by omega⟩
      let SixVar7 := fun k => ∃ x8 x9 x10 x11 x12 x13 : ℕ,
        polygonalNumber 8 x8 + polygonalNumber 9 x9 + polygonalNumber 10 x10 +
        polygonalNumber 11 x11 + polygonalNumber 12 x12 + polygonalNumber 13 x13 = k
      have h6_all : ∀ k, 17 ≤ k → k ≤ 4410684260 → SixVar7 k := by
        intro k hk1 hk2
        obtain ⟨x13, _, hle, h5⟩ := poly_step_cover_9b FiveVar7 13 17 311509 28318
          (by norm_num) (by norm_num) h5_all k hk1
          (by have ht : polygonalNumber 13 28318 + 311509 = 4410684260 := (by norm_num [polygonalNumber]); omega)
        obtain ⟨x8, x9, x10, x11, x12, hx⟩ := h5
        exact ⟨x8, x9, x10, x11, x12, x13, by omega⟩
      obtain ⟨x14, _, hle, h6⟩ := poly_step_cover_9b SixVar7 14 17 4410684260 367557021
        (by norm_num) (by norm_num) h6_all n (by omega)
        (by have ht : polygonalNumber 14 367557021 + 4410684260 = 810588984691265801 := (by norm_num [polygonalNumber]); omega)
      obtain ⟨x8, x9, x10, x11, x12, x13, hx⟩ := h6
      exact conjecture2At7_of_seven x8 x9 x10 x11 x12 x13 x14 n (by omega)

/-- **Phase 9B Headline Theorem — Sun's Conjecture 2 for ALL `m ≥ 5` and ALL `n : ℕ`**:
Zero exceptions across every `m ≥ 5` and every `n : ℕ`, reducing the unrestricted
Conjecture 2 (`∀ m > 2, ∀ n : ℕ`) to just the two orders `m ∈ {3, 4}`. -/
theorem conjecture2_all_m_ge_5 (m n : ℕ) (hm : 5 ≤ m) : Conjecture2At m n := by
  by_cases h5 : m = 5
  · subst h5; exact conjecture2_m5_all_nat n
  · by_cases h6 : m = 6
    · subst h6; exact conjecture2_m6_all_nat n
    · by_cases h7 : m = 7
      · subst h7; exact conjecture2_m7_all_nat n
      · exact conjecture2_all_m_ge_8 m n (by omega)

end OeisA160324
