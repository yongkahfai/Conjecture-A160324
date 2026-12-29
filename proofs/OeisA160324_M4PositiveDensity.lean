module

public import DicksonRegular2510
public import OeisA160324_M5PositiveDensity

/-!
# Phase 7c (`v6.0`) — Unconditional Positive Density for Sun's Conjecture 5 at `m = 4` (`r = 0`)

Completes the unconditional zero-remainder (`r = 0`) positive asymptotic density trilogy
for **all three consecutive orders `m = 3, 4, 5`** of Zhi-Wei Sun's OEIS A160324 Conjecture 5:
- `conjecture5_m4_pos_density_1309 (k : ℕ) : Conjecture5At 4 (1713481 * k + 671113)`
  (density `1 / 1309² = 1 / 1,713,481 ≈ 0.000058%`),
- plus corollaries `conjecture4_m4_pos_density_1309` and `conjecture2_m4_pos_density_1309`.

Uses the exact `m = 4` regular-ellipsoid bijection `2X² + 5Y² + 10Z² = 120(p₅ + p₆ + p₇) + 47`
seeded by `DicksonRegular2510.dickson_2_5_10_of_mod_40`, an `8tri` positive-octant partition
(`[20, 17, 18, 18, 17, 16, 18, 16]` = `140` non-Cayley `O(2, 5, 10)` automorphs with
`Rᵀ diag(2, 5, 10) R = 1309² diag(2, 5, 10)`), and pure-kernel `decide +kernel` checks over
the `384 = 16 × 12 × 2` effective `(mod 4 × mod 3 × mod 5)` congruence classes (zero `sorry`,
zero `native_decide`, zero `set_option`, default `maxHeartbeats`, standard axioms only).
-/

@[expose] public section

namespace OeisA160324

/-! ### Part 1: Exact `m = 4` Regular-Ellipsoid Bijection & Cone Soundness -/

private lemma two_mul_poly_int (k x : ℕ) (hk : 2 ≤ k) :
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

/-- **Exact `m = 4` Regular-Ellipsoid Bijection**:
`2(10x₂ + 5x₃ - 4)² + 5(6x₁ - 1)² + 10(2x₂ - 5x₃ + 1)² = 120(p₅(x₁) + p₆(x₂) + p₇(x₃)) + 47`. -/
theorem m4_regular_ellipsoid_int (x1 x2 x3 : ℕ) :
    2 * (10 * (x2 : ℤ) + 5 * (x3 : ℤ) - 4) ^ 2 +
    5 * (6 * (x1 : ℤ) - 1) ^ 2 +
    10 * (2 * (x2 : ℤ) - 5 * (x3 : ℤ) + 1) ^ 2 =
    120 * ((polygonalNumber 5 x1 + polygonalNumber 6 x2 + polygonalNumber 7 x3 : ℕ) : ℤ) + 47 := by
  have h5 := two_mul_poly_int 5 x1 (by norm_num)
  have h6 := two_mul_poly_int 6 x2 (by norm_num)
  have h7 := two_mul_poly_int 7 x3 (by norm_num)
  norm_num at h5 h6 h7
  push_cast
  linarith [h5, h6, h7]

/-- Inverse cone lemma: any integer point on `2X² + 5Y² + 10Z² = 120n + 47` in the target
congruence cone yields a zero-remainder representation `Conjecture5At 4 n`. -/
theorem m4_of_regular_cone {n : ℕ} {X Y Z : ℤ}
    (hell : 2 * X ^ 2 + 5 * Y ^ 2 + 10 * Z ^ 2 = 120 * (n : ℤ) + 47)
    (hY : 0 ≤ Y + 1) (hXZ : 0 ≤ X + Z + 3) (hX5Z : 0 ≤ X - 5 * Z + 9)
    (hdY : (6 : ℤ) ∣ Y + 1) (hdXZ : (12 : ℤ) ∣ X + Z + 3) (hdX5Z : (30 : ℤ) ∣ X - 5 * Z + 9) :
    Conjecture5At 4 n := by
  obtain ⟨y1, hy1⟩ := hdY
  obtain ⟨y2, hy2⟩ := hdXZ
  obtain ⟨y3, hy3⟩ := hdX5Z
  let x1 := y1.toNat
  let x2 := y2.toNat
  let x3 := y3.toNat
  have hx1 : (x1 : ℤ) = y1 := Int.toNat_of_nonneg (by omega)
  have hx2 : (x2 : ℤ) = y2 := Int.toNat_of_nonneg (by omega)
  have hx3 : (x3 : ℤ) = y3 := Int.toNat_of_nonneg (by omega)
  have hX : X = 10 * (x2 : ℤ) + 5 * (x3 : ℤ) - 4 := by omega
  have hY' : Y = 6 * (x1 : ℤ) - 1 := by omega
  have hZ : Z = 2 * (x2 : ℤ) - 5 * (x3 : ℤ) + 1 := by omega
  have hbij := m4_regular_ellipsoid_int x1 x2 x3
  rw [← hX, ← hY', ← hZ, hell] at hbij
  have heq_z : (n : ℤ) = ((polygonalNumber 5 x1 + polygonalNumber 6 x2 + polygonalNumber 7 x3 : ℕ) : ℤ) := by
    omega
  exact ⟨x1, x2, x3, by exact_mod_cast heq_z⟩

private lemma exists_octant_m4_ellipsoid (k : ℕ) :
    ∃ X0 Y0 Z0 : ℤ, 0 ≤ X0 ∧ 0 ≤ Y0 ∧ 0 ≤ Z0 ∧
      2 * X0 ^ 2 + 5 * Y0 ^ 2 + 10 * Z0 ^ 2 = 120 * (k : ℤ) + 47 := by
  obtain ⟨X, Y, Z, hXYZ⟩ := DicksonRegular2510.dickson_2_5_10_of_mod_40 (120 * k + 47) (by omega) (by omega)
  refine ⟨|X|, |Y|, |Z|, abs_nonneg X, abs_nonneg Y, abs_nonneg Z, ?_⟩
  simp only [sq_abs]
  push_cast at hXYZ ⊢
  exact hXYZ

private def isEllipsoid2510SimB (R : IntMat3) (d : ℤ) : Bool :=
  decide (2 * R.a11 ^ 2 + 5 * R.a21 ^ 2 + 10 * R.a31 ^ 2 = 2 * d ^ 2) &&
  decide (2 * R.a12 ^ 2 + 5 * R.a22 ^ 2 + 10 * R.a32 ^ 2 = 5 * d ^ 2) &&
  decide (2 * R.a13 ^ 2 + 5 * R.a23 ^ 2 + 10 * R.a33 ^ 2 = 10 * d ^ 2) &&
  decide (2 * R.a11 * R.a12 + 5 * R.a21 * R.a22 + 10 * R.a31 * R.a32 = 0) &&
  decide (2 * R.a11 * R.a13 + 5 * R.a21 * R.a23 + 10 * R.a31 * R.a33 = 0) &&
  decide (2 * R.a12 * R.a13 + 5 * R.a22 * R.a23 + 10 * R.a32 * R.a33 = 0) &&
  decide (R.a12 % 5 = 0) &&
  decide (R.a13 % 5 = 0)

private lemma isEllipsoid2510Sim_norm {R : IntMat3} {d : ℤ} (h : isEllipsoid2510SimB R d = true)
    (X0 Y0 Z0 : ℤ) :
    2 * (R.s X0 Y0 Z0) ^ 2 + 5 * (R.t X0 Y0 Z0) ^ 2 + 10 * (R.u X0 Y0 Z0) ^ 2 =
      d ^ 2 * (2 * X0 ^ 2 + 5 * Y0 ^ 2 + 10 * Z0 ^ 2) := by
  simp only [isEllipsoid2510SimB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h11, h22⟩, h33⟩, h12⟩, h13⟩, h23⟩, _⟩, _⟩ := h
  unfold IntMat3.s IntMat3.t IntMat3.u
  linear_combination
    X0 ^ 2 * h11 + Y0 ^ 2 * h22 + Z0 ^ 2 * h33 +
    2 * X0 * Y0 * h12 + 2 * X0 * Z0 * h13 + 2 * Y0 * Z0 * h23

private lemma isEllipsoid2510Sim_mod5 {R : IntMat3} {d : ℤ} (h : isEllipsoid2510SimB R d = true) :
    R.a12 % 5 = 0 ∧ R.a13 % 5 = 0 := by
  simp only [isEllipsoid2510SimB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2⟩

private def m4RayOk (R : IntMat3) (r : ℤ × ℤ × ℤ) : Bool :=
  let X := R.s r.1 r.2.1 r.2.2
  let Y := R.t r.1 r.2.1 r.2.2
  let Z := R.u r.1 r.2.1 r.2.2
  decide (0 ≤ Y) && decide (0 ≤ X + Z) && decide (0 ≤ X - 5 * Z)

private def checkValidM4Mats (d : ℤ) (r1 r2 r3 : ℤ × ℤ × ℤ) (L : List IntMat3) : Bool :=
  L.all fun R => isEllipsoid2510SimB R d && m4RayOk R r1 && m4RayOk R r2 && m4RayOk R r3

private lemma m4RayOk_sound {R : IntMat3} {r : ℤ × ℤ × ℤ} (h : m4RayOk R r = true) :
    0 ≤ R.t r.1 r.2.1 r.2.2 ∧
    0 ≤ R.s r.1 r.2.1 r.2.2 + R.u r.1 r.2.1 r.2.2 ∧
    0 ≤ R.s r.1 r.2.1 r.2.2 - 5 * R.u r.1 r.2.1 r.2.2 := by
  simp only [m4RayOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma m4_cone_nonneg_of_scaled_combo {R : IntMat3} {sc c1 c2 c3 : ℤ}
    {r1 r2 r3 : ℤ × ℤ × ℤ} {X0 Y0 Z0 : ℤ}
    (hsc : 0 < sc) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hX0 : sc * X0 = c1 * r1.1 + c2 * r2.1 + c3 * r3.1)
    (hY0 : sc * Y0 = c1 * r1.2.1 + c2 * r2.2.1 + c3 * r3.2.1)
    (hZ0 : sc * Z0 = c1 * r1.2.2 + c2 * r2.2.2 + c3 * r3.2.2)
    (hr1 : m4RayOk R r1 = true) (hr2 : m4RayOk R r2 = true) (hr3 : m4RayOk R r3 = true) :
    0 ≤ R.t X0 Y0 Z0 + 1 ∧
    0 ≤ R.s X0 Y0 Z0 + R.u X0 Y0 Z0 + 3 ∧
    0 ≤ R.s X0 Y0 Z0 - 5 * R.u X0 Y0 Z0 + 9 := by
  obtain ⟨h1a, h1b, h1c⟩ := m4RayOk_sound hr1
  obtain ⟨h2a, h2b, h2c⟩ := m4RayOk_sound hr2
  obtain ⟨h3a, h3b, h3c⟩ := m4RayOk_sound hr3
  have hs_eq : sc * R.s X0 Y0 Z0 =
      c1 * R.s r1.1 r1.2.1 r1.2.2 + c2 * R.s r2.1 r2.2.1 r2.2.2 + c3 * R.s r3.1 r3.2.1 r3.2.2 := by
    simp only [IntMat3.s]
    calc sc * (R.a11 * X0 + R.a12 * Y0 + R.a13 * Z0)
        = R.a11 * (sc * X0) + R.a12 * (sc * Y0) + R.a13 * (sc * Z0) := by ring
      _ = R.a11 * (c1 * r1.1 + c2 * r2.1 + c3 * r3.1) +
          R.a12 * (c1 * r1.2.1 + c2 * r2.2.1 + c3 * r3.2.1) +
          R.a13 * (c1 * r1.2.2 + c2 * r2.2.2 + c3 * r3.2.2) := by rw [hX0, hY0, hZ0]
      _ = _ := by ring
  have ht_eq : sc * R.t X0 Y0 Z0 =
      c1 * R.t r1.1 r1.2.1 r1.2.2 + c2 * R.t r2.1 r2.2.1 r2.2.2 + c3 * R.t r3.1 r3.2.1 r3.2.2 := by
    simp only [IntMat3.t]
    calc sc * (R.a21 * X0 + R.a22 * Y0 + R.a23 * Z0)
        = R.a21 * (sc * X0) + R.a22 * (sc * Y0) + R.a23 * (sc * Z0) := by ring
      _ = R.a21 * (c1 * r1.1 + c2 * r2.1 + c3 * r3.1) +
          R.a22 * (c1 * r1.2.1 + c2 * r2.2.1 + c3 * r3.2.1) +
          R.a23 * (c1 * r1.2.2 + c2 * r2.2.2 + c3 * r3.2.2) := by rw [hX0, hY0, hZ0]
      _ = _ := by ring
  have hu_eq : sc * R.u X0 Y0 Z0 =
      c1 * R.u r1.1 r1.2.1 r1.2.2 + c2 * R.u r2.1 r2.2.1 r2.2.2 + c3 * R.u r3.1 r3.2.1 r3.2.2 := by
    simp only [IntMat3.u]
    calc sc * (R.a31 * X0 + R.a32 * Y0 + R.a33 * Z0)
        = R.a31 * (sc * X0) + R.a32 * (sc * Y0) + R.a33 * (sc * Z0) := by ring
      _ = R.a31 * (c1 * r1.1 + c2 * r2.1 + c3 * r3.1) +
          R.a32 * (c1 * r1.2.1 + c2 * r2.2.1 + c3 * r3.2.1) +
          R.a33 * (c1 * r1.2.2 + c2 * r2.2.2 + c3 * r3.2.2) := by rw [hX0, hY0, hZ0]
      _ = _ := by ring
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Pre-multiplied `(mod 4, mod 3, mod 5)` linear congruence record for `m = 4`. -/
private structure ModM4Mat where
  y1_2 : ℕ
  y2_2 : ℕ
  y3_2 : ℕ
  xz1_4 : ℕ
  xz2_4 : ℕ
  xz3_4 : ℕ
  y1_3 : ℕ
  y2_3 : ℕ
  y3_3 : ℕ
  xz1_3 : ℕ
  xz2_3 : ℕ
  xz3_3 : ℕ
  x1_5 : ℕ
  deriving DecidableEq, Repr

private def IntMat3.toModM4 (R : IntMat3) : ModM4Mat :=
  ⟨(R.a21 % 2).toNat, (R.a22 % 2).toNat, (R.a23 % 2).toNat,
   ((R.a11 + R.a31) % 4).toNat, ((R.a12 + R.a32) % 4).toNat, ((R.a13 + R.a33) % 4).toNat,
   (R.a21 % 3).toNat, (R.a22 % 3).toNat, (R.a23 % 3).toNat,
   ((R.a11 + R.a31) % 3).toNat, ((R.a12 + R.a32) % 3).toNat, ((R.a13 + R.a33) % 3).toNat,
   (R.a11 % 5).toNat⟩

private def ModM4Mat.hitsNat4 (M : ModM4Mat) (a b c : ℕ) : Bool :=
  Nat.beq ((M.y1_2 * a + M.y2_2 * b + M.y3_2 * c) % 2) 1 &&
  Nat.beq ((M.xz1_4 * a + M.xz2_4 * b + M.xz3_4 * c + 3) % 4) 0

private def ModM4Mat.hitsNat3 (M : ModM4Mat) (a b c : ℕ) : Bool :=
  Nat.beq ((M.y1_3 * a + M.y2_3 * b + M.y3_3 * c + 1) % 3) 0 &&
  Nat.beq ((M.xz1_3 * a + M.xz2_3 * b + M.xz3_3 * c) % 3) 0

private def ModM4Mat.hitsNat5 (M : ModM4Mat) (x5 : ℕ) : Bool :=
  Nat.beq ((M.x1_5 * x5) % 5) 1

private def ModM4Mat.hitsAll (M : ModM4Mat) (a4 b4 c4 a3 b3 c3 x5 : ℕ) : Bool :=
  M.hitsNat4 a4 b4 c4 && M.hitsNat3 a3 b3 c3 && M.hitsNat5 x5

private def checkM4Cover384 (Lm : List ModM4Mat) : Bool :=
  (List.range 4).all fun a4 =>
    (List.range 4).all fun b4 =>
      (List.range 4).all fun c4 =>
        !(Nat.beq ((2 * a4 * a4 + 5 * b4 * b4 + 10 * c4 * c4) % 4) 3) ||
        (List.range 3).all fun a3 =>
          (List.range 3).all fun b3 =>
            (List.range 3).all fun c3 =>
              !(Nat.beq ((2 * a3 * a3 + 5 * b3 * b3 + 10 * c3 * c3) % 3) 2) ||
              [1, 4].all fun x5 =>
                Lm.any fun M => M.hitsAll a4 b4 c4 a3 b3 c3 x5

private lemma mod_nat_eq_m4 (m : ℤ) (hm : 0 < m) (x : ℤ) :
    ((x % m).toNat : ℤ) = x % m :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private lemma mod_lin3_eq_m4 (m : ℤ) (hm : 0 < m) (c1 c2 c3 x y z : ℤ) :
    (((c1 % m).toNat : ℤ) * ((x % m).toNat : ℤ) +
     ((c2 % m).toNat : ℤ) * ((y % m).toNat : ℤ) +
     ((c3 % m).toNat : ℤ) * ((z % m).toNat : ℤ)) % m =
    (c1 * x + c2 * y + c3 * z) % m := by
  rw [mod_nat_eq_m4 m hm c1, mod_nat_eq_m4 m hm c2, mod_nat_eq_m4 m hm c3,
      mod_nat_eq_m4 m hm x, mod_nat_eq_m4 m hm y, mod_nat_eq_m4 m hm z]
  have hmul : ∀ u v : ℤ, ((u % m) * (v % m)) % m = (u * v) % m := fun u v => by
    rw [Int.mul_emod (u % m) (v % m), Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
  have hadd : ∀ p q r : ℤ, (p % m + q % m + r % m) % m = (p + q + r) % m :=
    fun p q r => by
      simp only [Int.add_emod, Int.emod_emod]
  calc ((c1 % m) * (x % m) + (c2 % m) * (y % m) + (c3 % m) * (z % m)) % m
      = (((c1 % m) * (x % m)) % m + ((c2 % m) * (y % m)) % m + ((c3 % m) * (z % m)) % m) % m :=
          (hadd _ _ _).symm
    _ = ((c1 * x) % m + (c2 * y) % m + (c3 * z) % m) % m := by rw [hmul, hmul, hmul]
    _ = (c1 * x + c2 * y + c3 * z) % m := hadd _ _ _

private lemma hitsM4_sound (R : IntMat3) (X0 Y0 Z0 : ℤ)
    (hm5 : R.a12 % 5 = 0 ∧ R.a13 % 5 = 0)
    (h : R.toModM4.hitsAll (X0 % 4).toNat (Y0 % 4).toNat (Z0 % 4).toNat
      (X0 % 3).toNat (Y0 % 3).toNat (Z0 % 3).toNat (X0 % 5).toNat = true) :
    (6 : ℤ) ∣ R.t X0 Y0 Z0 + 1 ∧
    (12 : ℤ) ∣ R.s X0 Y0 Z0 + R.u X0 Y0 Z0 + 3 ∧
    (30 : ℤ) ∣ R.s X0 Y0 Z0 - 5 * R.u X0 Y0 Z0 + 9 := by
  simp only [ModM4Mat.hitsAll, ModM4Mat.hitsNat4, ModM4Mat.hitsNat3, ModM4Mat.hitsNat5,
    Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨hy2, hxz4⟩, ⟨hy3, hxz3⟩⟩, hx5⟩ := h
  set a4 := (X0 % 4).toNat; set b4 := (Y0 % 4).toNat; set c4 := (Z0 % 4).toNat
  set a3 := (X0 % 3).toNat; set b3 := (Y0 % 3).toNat; set c3 := (Z0 % 3).toNat
  set x5 := (X0 % 5).toNat
  have hY2_lin : ((R.toModM4.y1_2 * a4 + R.toModM4.y2_2 * b4 + R.toModM4.y3_2 * c4 : ℕ) : ℤ) % 2 =
      (R.t X0 Y0 Z0) % 2 := by
    have ea : (a4 : ℤ) % 2 = X0 % 2 := by
      rw [show (a4 : ℤ) = X0 % 4 from mod_nat_eq_m4 4 (by norm_num) X0]
      exact Int.emod_emod_of_dvd X0 (by norm_num : (2 : ℤ) ∣ 4)
    have eb : (b4 : ℤ) % 2 = Y0 % 2 := by
      rw [show (b4 : ℤ) = Y0 % 4 from mod_nat_eq_m4 4 (by norm_num) Y0]
      exact Int.emod_emod_of_dvd Y0 (by norm_num : (2 : ℤ) ∣ 4)
    have ec : (c4 : ℤ) % 2 = Z0 % 2 := by
      rw [show (c4 : ℤ) = Z0 % 4 from mod_nat_eq_m4 4 (by norm_num) Z0]
      exact Int.emod_emod_of_dvd Z0 (by norm_num : (2 : ℤ) ∣ 4)
    have hm : ∀ u v : ℤ, (u * v) % 2 = ((u % 2) * (v % 2)) % 2 := fun u v => Int.mul_emod u v 2
    simp only [IntMat3.toModM4, IntMat3.t]
    push_cast
    rw [mod_nat_eq_m4 2 (by norm_num) R.a21, mod_nat_eq_m4 2 (by norm_num) R.a22,
        mod_nat_eq_m4 2 (by norm_num) R.a23]
    have e1 : ((R.a21 % 2) * (a4 : ℤ)) % 2 = (R.a21 * X0) % 2 := by
      rw [hm (R.a21 % 2) (a4 : ℤ), Int.emod_emod, ea, ← hm]
    have e2 : ((R.a22 % 2) * (b4 : ℤ)) % 2 = (R.a22 * Y0) % 2 := by
      rw [hm (R.a22 % 2) (b4 : ℤ), Int.emod_emod, eb, ← hm]
    have e3 : ((R.a23 % 2) * (c4 : ℤ)) % 2 = (R.a23 * Z0) % 2 := by
      rw [hm (R.a23 % 2) (c4 : ℤ), Int.emod_emod, ec, ← hm]
    omega
  have hXZ4_lin : ((R.toModM4.xz1_4 * a4 + R.toModM4.xz2_4 * b4 + R.toModM4.xz3_4 * c4 : ℕ) : ℤ) % 4 =
      (R.s X0 Y0 Z0 + R.u X0 Y0 Z0) % 4 := by
    have hrhs : R.s X0 Y0 Z0 + R.u X0 Y0 Z0 =
        (R.a11 + R.a31) * X0 + (R.a12 + R.a32) * Y0 + (R.a13 + R.a33) * Z0 := by
      simp only [IntMat3.s, IntMat3.u]; ring
    rw [hrhs]
    simpa [IntMat3.toModM4, a4, b4, c4] using
      mod_lin3_eq_m4 4 (by norm_num) (R.a11 + R.a31) (R.a12 + R.a32) (R.a13 + R.a33) X0 Y0 Z0
  have hY3_lin : ((R.toModM4.y1_3 * a3 + R.toModM4.y2_3 * b3 + R.toModM4.y3_3 * c3 : ℕ) : ℤ) % 3 =
      (R.t X0 Y0 Z0) % 3 := by
    simpa [IntMat3.toModM4, IntMat3.t, a3, b3, c3] using
      mod_lin3_eq_m4 3 (by norm_num) R.a21 R.a22 R.a23 X0 Y0 Z0
  have hXZ3_lin : ((R.toModM4.xz1_3 * a3 + R.toModM4.xz2_3 * b3 + R.toModM4.xz3_3 * c3 : ℕ) : ℤ) % 3 =
      (R.s X0 Y0 Z0 + R.u X0 Y0 Z0) % 3 := by
    have hrhs : R.s X0 Y0 Z0 + R.u X0 Y0 Z0 =
        (R.a11 + R.a31) * X0 + (R.a12 + R.a32) * Y0 + (R.a13 + R.a33) * Z0 := by
      simp only [IntMat3.s, IntMat3.u]; ring
    rw [hrhs]
    simpa [IntMat3.toModM4, a3, b3, c3] using
      mod_lin3_eq_m4 3 (by norm_num) (R.a11 + R.a31) (R.a12 + R.a32) (R.a13 + R.a33) X0 Y0 Z0
  have hX5_lin : ((R.toModM4.x1_5 * x5 : ℕ) : ℤ) % 5 = (R.s X0 Y0 Z0) % 5 := by
    have hmul : ∀ u v : ℤ, ((u % 5) * (v % 5)) % 5 = (u * v) % 5 := fun u v => by
      rw [Int.mul_emod (u % 5) (v % 5), Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
    simp only [IntMat3.toModM4, IntMat3.s]
    push_cast
    rw [mod_nat_eq_m4 5 (by norm_num) R.a11, mod_nat_eq_m4 5 (by norm_num) X0, hmul]
    rw [show R.a12 = 5 * (R.a12 / 5) by omega, show R.a13 = 5 * (R.a13 / 5) by omega]
    rw [show R.a11 * X0 + 5 * (R.a12 / 5) * Y0 + 5 * (R.a13 / 5) * Z0 =
        R.a11 * X0 + 5 * ((R.a12 / 5) * Y0 + (R.a13 / 5) * Z0) by ring,
        Int.add_mul_emod_self_left]
  have hy2z : (((R.toModM4.y1_2 * a4 + R.toModM4.y2_2 * b4 + R.toModM4.y3_2 * c4 : ℕ) : ℤ) % 2) = 1 := by
    have : (((R.toModM4.y1_2 * a4 + R.toModM4.y2_2 * b4 + R.toModM4.y3_2 * c4) % 2 : ℕ) : ℤ) = 1 := by
      exact_mod_cast hy2
    simpa using this
  have hxz4z : (((R.toModM4.xz1_4 * a4 + R.toModM4.xz2_4 * b4 + R.toModM4.xz3_4 * c4 + 3 : ℕ) : ℤ) % 4) = 0 := by
    have : (((R.toModM4.xz1_4 * a4 + R.toModM4.xz2_4 * b4 + R.toModM4.xz3_4 * c4 + 3) % 4 : ℕ) : ℤ) = 0 := by
      exact_mod_cast hxz4
    simpa using this
  have hy3z : (((R.toModM4.y1_3 * a3 + R.toModM4.y2_3 * b3 + R.toModM4.y3_3 * c3 + 1 : ℕ) : ℤ) % 3) = 0 := by
    have : (((R.toModM4.y1_3 * a3 + R.toModM4.y2_3 * b3 + R.toModM4.y3_3 * c3 + 1) % 3 : ℕ) : ℤ) = 0 := by
      exact_mod_cast hy3
    simpa using this
  have hxz3z : (((R.toModM4.xz1_3 * a3 + R.toModM4.xz2_3 * b3 + R.toModM4.xz3_3 * c3 : ℕ) : ℤ) % 3) = 0 := by
    have : (((R.toModM4.xz1_3 * a3 + R.toModM4.xz2_3 * b3 + R.toModM4.xz3_3 * c3) % 3 : ℕ) : ℤ) = 0 := by
      exact_mod_cast hxz3
    simpa using this
  have hx5z : (((R.toModM4.x1_5 * x5 : ℕ) : ℤ) % 5) = 1 := by
    have : (((R.toModM4.x1_5 * x5) % 5 : ℕ) : ℤ) = 1 := by exact_mod_cast hx5
    simpa using this
  push_cast at hxz4z hy3z
  exact ⟨by omega, by omega, by omega⟩

private lemma exists_mat_of_m4_cover {L : List IntMat3} {Lm : List ModM4Mat}
    (hmap : L.map IntMat3.toModM4 = Lm)
    (hcov : checkM4Cover384 Lm = true)
    {X0 Y0 Z0 : ℤ} (hell : (2 * X0 ^ 2 + 5 * Y0 ^ 2 + 10 * Z0 ^ 2) % 120 = 47) :
    ∃ R ∈ L, R.toModM4.hitsAll
      (X0 % 4).toNat (Y0 % 4).toNat (Z0 % 4).toNat
      (X0 % 3).toNat (Y0 % 3).toNat (Z0 % 3).toNat
      (X0 % 5).toNat = true := by
  set a4 := (X0 % 4).toNat; set b4 := (Y0 % 4).toNat; set c4 := (Z0 % 4).toNat
  set a3 := (X0 % 3).toNat; set b3 := (Y0 % 3).toNat; set c3 := (Z0 % 3).toNat
  set x5 := (X0 % 5).toNat
  have ha4 : a4 < 4 := by
    have := Int.emod_lt_of_pos X0 (by norm_num : (0 : ℤ) < 4)
    have := Int.emod_nonneg X0 (by norm_num : (4 : ℤ) ≠ 0); omega
  have hb4 : b4 < 4 := by
    have := Int.emod_lt_of_pos Y0 (by norm_num : (0 : ℤ) < 4)
    have := Int.emod_nonneg Y0 (by norm_num : (4 : ℤ) ≠ 0); omega
  have hc4 : c4 < 4 := by
    have := Int.emod_lt_of_pos Z0 (by norm_num : (0 : ℤ) < 4)
    have := Int.emod_nonneg Z0 (by norm_num : (4 : ℤ) ≠ 0); omega
  have ha3 : a3 < 3 := by
    have := Int.emod_lt_of_pos X0 (by norm_num : (0 : ℤ) < 3)
    have := Int.emod_nonneg X0 (by norm_num : (3 : ℤ) ≠ 0); omega
  have hb3 : b3 < 3 := by
    have := Int.emod_lt_of_pos Y0 (by norm_num : (0 : ℤ) < 3)
    have := Int.emod_nonneg Y0 (by norm_num : (3 : ℤ) ≠ 0); omega
  have hc3 : c3 < 3 := by
    have := Int.emod_lt_of_pos Z0 (by norm_num : (0 : ℤ) < 3)
    have := Int.emod_nonneg Z0 (by norm_num : (3 : ℤ) ≠ 0); omega
  have hmod_quad : ∀ (m : ℤ), 0 < m →
      (2 * ((X0 % m).toNat : ℤ) * ((X0 % m).toNat : ℤ) +
       5 * ((Y0 % m).toNat : ℤ) * ((Y0 % m).toNat : ℤ) +
       10 * ((Z0 % m).toNat : ℤ) * ((Z0 % m).toNat : ℤ)) % m =
      (2 * X0 ^ 2 + 5 * Y0 ^ 2 + 10 * Z0 ^ 2) % m := by
    intro m hm
    have hmul : ∀ u v : ℤ, ((u % m) * (v % m)) % m = (u * v) % m := fun u v => by
      rw [Int.mul_emod (u % m) (v % m), Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
    have hsq : ∀ w : ℤ, (w % m) * (w % m) % m = (w * w) % m := fun w => hmul w w
    rw [mod_nat_eq_m4 m hm X0, mod_nat_eq_m4 m hm Y0, mod_nat_eq_m4 m hm Z0, sq, sq, sq]
    have e1 : (2 * (X0 % m) * (X0 % m)) % m = (2 * X0 * X0) % m := by
      rw [mul_assoc 2, Int.mul_emod 2, hsq X0, ← Int.mul_emod 2, ← mul_assoc 2]
    have e2 : (5 * (Y0 % m) * (Y0 % m)) % m = (5 * Y0 * Y0) % m := by
      rw [mul_assoc 5, Int.mul_emod 5, hsq Y0, ← Int.mul_emod 5, ← mul_assoc 5]
    have e3 : (10 * (Z0 % m) * (Z0 % m)) % m = (10 * Z0 * Z0) % m := by
      rw [mul_assoc 10, Int.mul_emod 10, hsq Z0, ← Int.mul_emod 10, ← mul_assoc 10]
    have hadd : ∀ p q r : ℤ, (p % m + q % m + r % m) % m = (p + q + r) % m :=
      fun p q r => by simp only [Int.add_emod, Int.emod_emod]
    rw [← hadd, e1, e2, e3, hadd]; congr 1; ring
  have hmod4 : (2 * a4 * a4 + 5 * b4 * b4 + 10 * c4 * c4) % 4 = 3 := by
    have hz : (((2 * a4 * a4 + 5 * b4 * b4 + 10 * c4 * c4) % 4 : ℕ) : ℤ) =
        (2 * X0 ^ 2 + 5 * Y0 ^ 2 + 10 * Z0 ^ 2) % 4 := by
      push_cast; exact hmod_quad 4 (by norm_num)
    have hr : (2 * X0 ^ 2 + 5 * Y0 ^ 2 + 10 * Z0 ^ 2) % 4 = 3 := by omega
    rw [hr] at hz; exact_mod_cast hz
  have hmod3 : (2 * a3 * a3 + 5 * b3 * b3 + 10 * c3 * c3) % 3 = 2 := by
    have hz : (((2 * a3 * a3 + 5 * b3 * b3 + 10 * c3 * c3) % 3 : ℕ) : ℤ) =
        (2 * X0 ^ 2 + 5 * Y0 ^ 2 + 10 * Z0 ^ 2) % 3 := by
      push_cast; exact hmod_quad 3 (by norm_num)
    have hr : (2 * X0 ^ 2 + 5 * Y0 ^ 2 + 10 * Z0 ^ 2) % 3 = 2 := by omega
    rw [hr] at hz; exact_mod_cast hz
  have hx5_mem : x5 ∈ ([1, 4] : List ℕ) := by
    have h5 : (2 * X0 ^ 2) % 5 = 2 := by omega
    have hsq : X0 % 5 = 0 ∨ X0 % 5 = 1 ∨ X0 % 5 = 2 ∨ X0 % 5 = 3 ∨ X0 % 5 = 4 := by omega
    have h14 : X0 % 5 = 1 ∨ X0 % 5 = 4 := by
      rcases hsq with h | h | h | h | h
      · rw [sq, Int.mul_emod, Int.mul_emod X0 X0, h] at h5; norm_num at h5
      · exact Or.inl h
      · rw [sq, Int.mul_emod, Int.mul_emod X0 X0, h] at h5; norm_num at h5
      · rw [sq, Int.mul_emod, Int.mul_emod X0 X0, h] at h5; norm_num at h5
      · exact Or.inr h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  unfold checkM4Cover384 at hcov
  rw [List.all_eq_true] at hcov
  have h1 := hcov a4 (List.mem_range.mpr ha4); rw [List.all_eq_true] at h1
  have h2 := h1 b4 (List.mem_range.mpr hb4); rw [List.all_eq_true] at h2
  have h3 := h2 c4 (List.mem_range.mpr hc4)
  have hbeq3 : Nat.beq 3 3 = true := rfl
  simp only [hmod4, hbeq3, Bool.not_true, Bool.false_or, List.all_eq_true] at h3
  have h6 := h3 a3 (List.mem_range.mpr ha3) b3 (List.mem_range.mpr hb3) c3 (List.mem_range.mpr hc3)
  have hbeq2 : Nat.beq 2 2 = true := rfl
  simp only [hmod3, hbeq2, Bool.not_true, Bool.false_or, List.all_eq_true] at h6
  have h7 := h6 x5 hx5_mem
  rw [List.any_eq_true] at h7
  rw [← hmap] at h7
  obtain ⟨_, hmem, hhits⟩ := h7
  obtain ⟨R, hRmem, rfl⟩ := List.mem_map.mp hmem
  exact ⟨R, hRmem, hhits⟩

private lemma conjecture5_m4_of_subcone (d r k : ℕ) (sc : ℤ)
    (r1 r2 r3 : ℤ × ℤ × ℤ) (mats : List IntMat3) (matsM : List ModM4Mat) (c1 c2 c3 : ℤ)
    (hsc : 0 < sc) (hd : 47 * d ^ 2 = 120 * r + 47)
    (X0 Y0 Z0 : ℤ) (hell : 2 * X0 ^ 2 + 5 * Y0 ^ 2 + 10 * Z0 ^ 2 = 120 * (k : ℤ) + 47)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hX0 : sc * X0 = c1 * r1.1 + c2 * r2.1 + c3 * r3.1)
    (hY0 : sc * Y0 = c1 * r1.2.1 + c2 * r2.2.1 + c3 * r3.2.1)
    (hZ0 : sc * Z0 = c1 * r1.2.2 + c2 * r2.2.2 + c3 * r3.2.2)
    (hval : checkValidM4Mats (d : ℤ) r1 r2 r3 mats = true)
    (hmap : mats.map IntMat3.toModM4 = matsM)
    (hcov : checkM4Cover384 matsM = true) :
    Conjecture5At 4 (d ^ 2 * k + r) := by
  have hmod : (2 * X0 ^ 2 + 5 * Y0 ^ 2 + 10 * Z0 ^ 2) % 120 = 47 := by rw [hell]; omega
  obtain ⟨R, hRmem, hhits⟩ := exists_mat_of_m4_cover hmap hcov hmod
  have hRval : (isEllipsoid2510SimB R (d : ℤ) && m4RayOk R r1 && m4RayOk R r2 && m4RayOk R r3) = true := by
    unfold checkValidM4Mats at hval; rw [List.all_eq_true] at hval; exact hval R hRmem
  simp only [Bool.and_eq_true] at hRval
  have hnorm := isEllipsoid2510Sim_norm hRval.1.1.1 X0 Y0 Z0
  have hmod5 := isEllipsoid2510Sim_mod5 hRval.1.1.1
  have hcone := m4_cone_nonneg_of_scaled_combo hsc hc1 hc2 hc3 hX0 hY0 hZ0 hRval.1.1.2 hRval.1.2 hRval.2
  have hcong := hitsM4_sound R X0 Y0 Z0 hmod5 hhits
  have hdz : 47 * ((d ^ 2 : ℕ) : ℤ) = 120 * (r : ℤ) + 47 := by exact_mod_cast hd
  have hell_target :
      2 * (R.s X0 Y0 Z0) ^ 2 + 5 * (R.t X0 Y0 Z0) ^ 2 + 10 * (R.u X0 Y0 Z0) ^ 2 =
      120 * ((d ^ 2 * k + r : ℕ) : ℤ) + 47 := by
    rw [hnorm, hell]; push_cast at hdz ⊢; nlinarith
  exact m4_of_regular_cone hell_target hcone.1 hcone.2.1 hcone.2.2 hcong.1 hcong.2.1 hcong.2.2


/-! ### Part 2: Verified `D = 1309` Non-Cayley `O(2, 5, 10)` `8tri` Cover (`140` Matrices) -/

/-! #### Sub-cone `c0`: rays `[1, 0, 0], [1, 1, 0], [2, 1, 1]` (`20` matrices) -/
private def mats_m4_d1309_c0 : List IntMat3 := [
  ⟨1246, (-140), 875, 112, 1267, (-392), 161, (-224), (-1218)⟩, ⟨579, 520, 2520, 368, 1011, (-840), (-456), 540, 301⟩, ⟨1066, 200, 1675, 140, 1183, (-728), (-325), 386, 942⟩, ⟨974, 1330, (-535), 112, 161, 1820, (-383), 700, (-6)⟩,
  ⟨1254, 520, (-405), 44, 417, 1752, 165, (-846), 382⟩, ⟨781, 1540, (-880), 104, 371, 1760, (-464), 560, (-99)⟩, ⟨561, 1870, 0, 476, (-357), 1428, (-408), 306, 833⟩, ⟨1026, 1280, (-165), 28, 63, 1848, (-363), 726, (-22)⟩,
  ⟨374, 1870, 935, 760, (-463), 332, (-161), (-224), 1218⟩, ⟨1111, 110, 1540, 308, 847, (-1232), 220, (-704), (-693)⟩, ⟨374, 1900, 805, 748, (-463), 448, (-187), (-166), 1218⟩, ⟨559, 350, 2600, 740, 91, (-820), 80, (-910), 159⟩,
  ⟨506, (-110), 2695, 424, 1103, (-308), (-449), 496, 462⟩, ⟨374, 1700, 1445, 748, (-527), 272, (-187), (-374), 1122⟩, ⟨1294, (-260), (-245), 100, 1297, (-112), (-53), (-46), (-1302)⟩, ⟨1254, 110, (-825), 44, 1221, 660, (-165), 330, (-1166)⟩,
  ⟨719, 910, 2080, 676, (-133), (-1052), 104, (-826), 543⟩, ⟨986, (-140), 1915, 476, 721, (-1120), 187, (-770), (-594)⟩, ⟨1051, 580, (-1540), 152, 947, 1232, (-332), 584, (-693)⟩, ⟨406, 1960, 245, 784, (-413), 112, 49, 56, (-1302)⟩
]
private def matsM4_d1309_c0 : List ModM4Mat := [
  ⟨0, 1, 0, 3, 0, 1, 1, 1, 1, 0, 2, 2, 1⟩, ⟨0, 1, 0, 3, 0, 1, 2, 0, 0, 0, 1, 1, 4⟩, ⟨0, 1, 0, 1, 2, 1, 2, 1, 1, 0, 1, 1, 1⟩, ⟨0, 1, 0, 3, 2, 3, 1, 2, 2, 0, 2, 2, 4⟩,
  ⟨0, 1, 0, 3, 2, 1, 2, 0, 0, 0, 1, 1, 4⟩, ⟨0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 0, 2, 1⟩, ⟨0, 1, 0, 1, 0, 1, 2, 0, 0, 0, 1, 2, 1⟩, ⟨0, 1, 0, 3, 2, 1, 1, 0, 0, 0, 2, 2, 1⟩,
  ⟨0, 1, 0, 1, 2, 1, 1, 2, 2, 0, 2, 2, 4⟩, ⟨0, 1, 0, 3, 2, 3, 2, 1, 1, 2, 0, 1, 1⟩, ⟨0, 1, 0, 3, 2, 3, 1, 2, 1, 1, 0, 1, 4⟩, ⟨0, 1, 0, 3, 0, 3, 2, 1, 2, 0, 1, 2, 4⟩,
  ⟨0, 1, 0, 1, 2, 1, 1, 2, 1, 0, 2, 1, 1⟩, ⟨0, 1, 0, 3, 2, 3, 1, 1, 2, 1, 0, 2, 4⟩, ⟨0, 1, 0, 1, 2, 1, 1, 1, 2, 2, 0, 1, 4⟩, ⟨0, 1, 0, 1, 0, 1, 2, 0, 0, 0, 2, 1, 4⟩,
  ⟨0, 1, 0, 3, 0, 3, 1, 2, 1, 1, 0, 1, 4⟩, ⟨0, 1, 0, 1, 2, 1, 2, 1, 2, 0, 2, 1, 1⟩, ⟨0, 1, 0, 3, 0, 3, 2, 2, 2, 2, 0, 2, 1⟩, ⟨0, 1, 0, 3, 0, 3, 1, 1, 1, 2, 0, 2, 1⟩
]
private lemma hval_m4_c0 : checkValidM4Mats 1309 (1, 0, 0) (1, 1, 0) (2, 1, 1) mats_m4_d1309_c0 = true := by decide +kernel
private lemma hmap_m4_c0 : mats_m4_d1309_c0.map IntMat3.toModM4 = matsM4_d1309_c0 := by decide +kernel
private lemma hcov_m4_c0 : checkM4Cover384 matsM4_d1309_c0 = true := by decide +kernel

/-! #### Sub-cone `c1`: rays `[1, 0, 0], [2, 1, 1], [1, 0, 1]` (`17` matrices) -/
private def mats_m4_d1309_c1 : List IntMat3 := [
  ⟨1199, (-550), 880, 52, 1093, 1012, 232, 446, (-1023)⟩, ⟨1254, 520, (-405), 44, 417, 1752, (-165), 846, (-382)⟩, ⟨374, 0, 2805, 792, 77, (-528), 33, (-924), (-22)⟩, ⟨371, 140, 2800, 728, 497, (-532), (-224), 854, 63⟩,
  ⟨1254, (-380), 645, 44, 1137, 912, 165, 426, (-1102)⟩, ⟨506, (-110), 2695, 424, 1103, (-308), (-449), 496, 462⟩, ⟨1094, 1090, 455, 56, (-497), 1708, (-319), 704, 462⟩, ⟨629, 680, 2380, 656, (-733), (-448), (-220), (-704), 693⟩,
  ⟨1289, (-310), (-260), 124, 613, 1612, 52, 806, (-633)⟩, ⟨506, (-110), 2695, 704, (-479), (-700), (-209), (-860), 126⟩, ⟨931, 1400, 560, 560, (-959), 140, 112, 70, (-1281)⟩, ⟨781, 1540, 880, 664, (-707), (-472), (-16), 364, (-1203)⟩,
  ⟨614, 1220, 1925, 4, (-977), 1232, (-517), 286, 462⟩, ⟨506, (-550), 2585, 560, 959, (-140), (-367), 580, 606⟩, ⟨1111, (-990), 660, 396, 1147, 108, 132, (-54), (-1273)⟩, ⟨331, (-1040), 2420, 800, 227, (-352), 28, (-784), (-693)⟩,
  ⟨306, (-1190), 2295, 784, (-63), (-588), (-129), (-756), (-698)⟩
]
private def matsM4_d1309_c1 : List ModM4Mat := [
  ⟨0, 1, 0, 3, 0, 1, 1, 1, 1, 0, 1, 1, 4⟩, ⟨0, 1, 0, 1, 2, 1, 2, 0, 0, 0, 1, 2, 4⟩, ⟨0, 1, 0, 3, 0, 3, 0, 2, 0, 2, 0, 2, 4⟩, ⟨0, 1, 0, 3, 2, 3, 2, 2, 2, 0, 1, 1, 1⟩,
  ⟨0, 1, 0, 3, 2, 3, 2, 0, 0, 0, 1, 2, 4⟩, ⟨0, 1, 0, 1, 2, 1, 1, 2, 1, 0, 2, 1, 1⟩, ⟨0, 1, 0, 3, 2, 1, 2, 1, 1, 1, 0, 2, 4⟩, ⟨0, 1, 0, 1, 0, 1, 2, 2, 2, 1, 0, 1, 4⟩,
  ⟨0, 1, 0, 1, 0, 3, 1, 1, 1, 0, 1, 1, 4⟩, ⟨0, 1, 0, 1, 2, 1, 2, 1, 2, 0, 2, 1, 1⟩, ⟨0, 1, 0, 3, 2, 3, 2, 1, 2, 2, 0, 2, 1⟩, ⟨0, 1, 0, 1, 0, 1, 1, 1, 2, 0, 2, 1, 1⟩,
  ⟨0, 1, 0, 1, 2, 3, 1, 1, 2, 1, 0, 2, 4⟩, ⟨0, 1, 0, 3, 2, 3, 2, 2, 1, 1, 0, 2, 1⟩, ⟨0, 1, 0, 3, 0, 3, 0, 1, 0, 1, 0, 2, 1⟩, ⟨0, 1, 0, 3, 0, 3, 2, 2, 2, 2, 0, 2, 1⟩,
  ⟨0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 1, 1⟩
]
private lemma hval_m4_c1 : checkValidM4Mats 1309 (1, 0, 0) (2, 1, 1) (1, 0, 1) mats_m4_d1309_c1 = true := by decide +kernel
private lemma hmap_m4_c1 : mats_m4_d1309_c1.map IntMat3.toModM4 = matsM4_d1309_c1 := by decide +kernel
private lemma hcov_m4_c1 : checkM4Cover384 matsM4_d1309_c1 = true := by decide +kernel

/-! #### Sub-cone `c2`: rays `[1, 1, 0], [0, 1, 0], [1, 2, 1]` (`18` matrices) -/
private def mats_m4_d1309_c2 : List IntMat3 := [
  ⟨(-119), 1190, 2380, 700, 623, (-448), 308, (-616), 693⟩, ⟨374, 1120, 2315, 748, 161, (-760), 187, (-770), 594⟩, ⟨(-649), 1670, 940, 572, 773, (-772), (-308), 14, (-1113)⟩, ⟨154, 2030, (-455), 308, 133, 1708, (-539), 154, 462⟩,
  ⟨454, 910, 2425, 208, 1057, (-988), 529, (-364), (-222)⟩, ⟨629, 1720, (-820), (-272), 611, 1520, (-476), 280, (-651)⟩, ⟨169, 1790, (-1420), 236, 571, 1580, (-556), 230, 249⟩, ⟨(-454), 1920, 405, 636, 257, 1128, (-315), (-294), 1022⟩,
  ⟨1199, 770, (-440), (-292), 1211, 260, (-112), 70, (-1281)⟩, ⟨(-226), 1880, 1115, 812, 161, 280, (-53), (-370), 1194⟩, ⟨986, 510, 1785, (-336), 1183, 252, (-303), (-324), 1022⟩, ⟨(-226), 1330, 2185, 760, 497, (-212), 209, (-616), 858⟩,
  ⟨81, 2050, (-360), 676, 27, 1068, 336, (-126), (-1057)⟩, ⟨731, 1700, (-340), (-136), 323, 1768, 476, (-476), 357⟩, ⟨986, 1190, (-935), 8, 623, 1628, 385, (-616), 462⟩, ⟨66, 1100, 2475, (-440), 957, (-792), (-495), (-396), 418⟩,
  ⟨986, 1020, 1275, (-516), 977, 432, (-123), (-414), 1138⟩, ⟨(-629), 1360, 1700, 448, 973, (-728), (-404), 116, (-933)⟩
]
private def matsM4_d1309_c2 : List ModM4Mat := [
  ⟨0, 1, 0, 1, 2, 1, 1, 2, 2, 0, 1, 1, 1⟩, ⟨0, 1, 0, 1, 2, 1, 1, 2, 2, 0, 2, 2, 4⟩, ⟨0, 1, 0, 3, 0, 3, 2, 2, 2, 0, 1, 1, 1⟩, ⟨0, 1, 0, 3, 0, 3, 2, 1, 1, 2, 0, 1, 4⟩,
  ⟨0, 1, 0, 3, 2, 3, 1, 1, 2, 2, 0, 1, 4⟩, ⟨0, 1, 0, 1, 0, 1, 1, 2, 2, 0, 2, 2, 4⟩, ⟨0, 1, 0, 1, 0, 1, 2, 1, 2, 0, 1, 2, 4⟩, ⟨0, 1, 0, 3, 2, 3, 0, 2, 0, 2, 0, 2, 1⟩,
  ⟨0, 1, 0, 3, 0, 3, 2, 2, 2, 1, 0, 1, 4⟩, ⟨0, 1, 0, 1, 2, 1, 2, 2, 1, 0, 1, 2, 4⟩, ⟨0, 1, 0, 3, 2, 3, 0, 1, 0, 2, 0, 2, 1⟩, ⟨0, 1, 0, 3, 2, 3, 1, 2, 1, 1, 0, 1, 4⟩,
  ⟨0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 1, 2, 1⟩, ⟨0, 1, 0, 3, 0, 1, 2, 2, 1, 1, 0, 2, 1⟩, ⟨0, 1, 0, 3, 2, 3, 2, 2, 2, 0, 1, 1, 1⟩, ⟨0, 1, 0, 3, 0, 1, 1, 0, 0, 0, 2, 1, 1⟩,
  ⟨0, 1, 0, 3, 2, 1, 0, 2, 0, 2, 0, 1, 1⟩, ⟨0, 1, 0, 3, 0, 3, 1, 1, 1, 2, 0, 2, 1⟩
]
private lemma hval_m4_c2 : checkValidM4Mats 1309 (1, 1, 0) (0, 1, 0) (1, 2, 1) mats_m4_d1309_c2 = true := by decide +kernel
private lemma hmap_m4_c2 : mats_m4_d1309_c2.map IntMat3.toModM4 = matsM4_d1309_c2 := by decide +kernel
private lemma hcov_m4_c2 : checkM4Cover384 matsM4_d1309_c2 = true := by decide +kernel

/-! #### Sub-cone `c3`: rays `[1, 2, 1], [0, 1, 0], [0, 1, 1]` (`18` matrices) -/
private def mats_m4_d1309_c3 : List IntMat3 := [
  ⟨(-119), 1190, 2380, 700, 623, (-448), 308, (-616), 693⟩, ⟨(-649), 1670, 940, 572, 773, (-772), (-308), 14, (-1113)⟩, ⟨(-931), 840, 1680, 336, 1183, (-252), (-336), 126, (-1057)⟩, ⟨154, 2030, (-455), 308, 133, 1708, 539, (-154), (-462)⟩,
  ⟨969, 1190, 1020, (-476), 357, 1428, 204, (-714), 697⟩, ⟨974, 1330, (-535), 112, 161, 1820, 383, (-700), 6⟩, ⟨986, 1190, (-935), 8, 623, 1628, 385, (-616), 462⟩, ⟨(-226), 1880, 1115, 812, 161, 280, 53, 370, (-1194)⟩,
  ⟨506, 1760, 1045, (-740), 577, (-152), 133, 266, (-1218)⟩, ⟨1054, 1060, 875, (-476), 721, 1120, 85, (-610), 966⟩, ⟨(-561), 1870, 0, 604, 453, 1092, 312, 234, (-1057)⟩, ⟨(-506), 1760, 1045, 740, 577, (-152), (-133), 266, (-1218)⟩,
  ⟨81, 2050, (-360), 676, 27, 1068, 336, (-126), (-1057)⟩, ⟨731, 1700, (-340), (-136), 323, 1768, 476, (-476), 357⟩, ⟨(-374), 0, 2805, 0, 1309, 0, (-561), 0, (-374)⟩, ⟨66, 1100, 2475, (-440), 957, (-792), (-495), (-396), 418⟩,
  ⟨(-419), 1960, (-80), 656, 371, 1000, 304, 140, (-1101)⟩, ⟨986, 1190, (-935), (-56), 721, 1540, 383, (-560), 594⟩
]
private def matsM4_d1309_c3 : List ModM4Mat := [
  ⟨0, 1, 0, 1, 2, 1, 1, 2, 2, 0, 1, 1, 1⟩, ⟨0, 1, 0, 3, 0, 3, 2, 2, 2, 0, 1, 1, 1⟩, ⟨0, 1, 0, 1, 2, 3, 0, 1, 0, 2, 0, 2, 4⟩, ⟨0, 1, 0, 1, 0, 3, 2, 1, 1, 0, 1, 1, 4⟩,
  ⟨0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 2, 1, 4⟩, ⟨0, 1, 0, 1, 2, 3, 1, 2, 2, 1, 0, 2, 4⟩, ⟨0, 1, 0, 3, 2, 3, 2, 2, 2, 0, 1, 1, 1⟩, ⟨0, 1, 0, 3, 2, 1, 2, 2, 1, 1, 0, 2, 4⟩,
  ⟨0, 1, 0, 3, 2, 3, 1, 1, 1, 0, 1, 1, 1⟩, ⟨0, 1, 0, 3, 2, 1, 1, 1, 1, 2, 0, 2, 4⟩, ⟨0, 1, 0, 3, 0, 3, 1, 0, 0, 0, 1, 2, 4⟩, ⟨0, 1, 0, 1, 2, 3, 2, 1, 1, 0, 1, 1, 4⟩,
  ⟨0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 1, 2, 1⟩, ⟨0, 1, 0, 3, 0, 1, 2, 2, 1, 1, 0, 2, 1⟩, ⟨0, 1, 0, 1, 0, 3, 0, 1, 0, 1, 0, 1, 1⟩, ⟨0, 1, 0, 3, 0, 1, 1, 0, 0, 0, 2, 1, 1⟩,
  ⟨0, 1, 0, 1, 0, 3, 2, 2, 1, 2, 0, 1, 1⟩, ⟨0, 1, 0, 1, 2, 3, 1, 1, 1, 1, 0, 1, 1⟩
]
private lemma hval_m4_c3 : checkValidM4Mats 1309 (1, 2, 1) (0, 1, 0) (0, 1, 1) mats_m4_d1309_c3 = true := by decide +kernel
private lemma hmap_m4_c3 : mats_m4_d1309_c3.map IntMat3.toModM4 = matsM4_d1309_c3 := by decide +kernel
private lemma hcov_m4_c3 : checkM4Cover384 matsM4_d1309_c3 = true := by decide +kernel

/-! #### Sub-cone `c4`: rays `[1, 0, 1], [1, 1, 2], [0, 0, 1]` (`17` matrices) -/
private def mats_m4_d1309_c4 : List IntMat3 := [
  ⟨374, 1120, 2315, (-748), (-161), 760, (-187), 770, (-594)⟩, ⟨(-154), 770, 2695, 812, (-133), 308, (-91), (-854), 462⟩, ⟨579, 520, 2520, (-368), (-1011), 840, (-456), 540, 301⟩, ⟨969, 1190, 1020, (-476), 357, 1428, (-204), 714, (-697)⟩,
  ⟨454, 910, 2425, (-208), (-1057), 988, (-529), 364, 222⟩, ⟨(-974), 280, 1915, 532, (-161), 1400, (-107), (-910), (-6)⟩, ⟨686, 910, 2135, (-644), (-133), 1148, (-203), 826, (-378)⟩, ⟨1066, 200, 1675, (-140), (-1183), 728, 325, (-386), (-942)⟩,
  ⟨629, (-1720), 820, 272, 611, 1520, 476, 280, (-651)⟩, ⟨(-506), (-110), 2695, 704, 479, 700, 209, (-860), 126⟩, ⟨374, (-550), 2695, 272, 1217, 308, 527, (-236), (-462)⟩, ⟨66, 1100, 2475, 440, (-957), 792, (-495), (-396), 418⟩,
  ⟨946, 940, 1525, (-308), (-497), 1568, (-341), 746, 138⟩, ⟨(-781), (-1100), 1760, 584, 13, 1312, 224, (-784), (-483)⟩, ⟨(-19), (-140), 2920, 200, 1267, 128, (-568), 224, 3⟩, ⟨(-19), (-500), 2840, 56, 1267, 448, (-584), 64, 3⟩,
  ⟨621, (-380), 2520, (-728), (-189), 840, 24, (-900), (-301)⟩
]
private def matsM4_d1309_c4 : List ModM4Mat := [
  ⟨0, 1, 0, 3, 2, 1, 2, 1, 1, 1, 0, 2, 4⟩, ⟨0, 1, 0, 3, 0, 1, 2, 2, 2, 1, 0, 1, 1⟩, ⟨0, 1, 0, 3, 0, 1, 1, 0, 0, 0, 1, 1, 4⟩, ⟨0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 2, 2, 4⟩,
  ⟨0, 1, 0, 1, 2, 3, 2, 2, 1, 0, 2, 1, 4⟩, ⟨0, 1, 0, 3, 2, 1, 1, 1, 2, 2, 0, 1, 1⟩, ⟨0, 1, 0, 3, 0, 1, 1, 2, 2, 0, 2, 2, 1⟩, ⟨0, 1, 0, 3, 2, 1, 1, 2, 2, 2, 0, 1, 1⟩,
  ⟨0, 1, 0, 1, 0, 1, 2, 2, 2, 1, 0, 1, 4⟩, ⟨0, 1, 0, 3, 2, 1, 2, 2, 1, 0, 2, 1, 4⟩, ⟨0, 1, 0, 1, 2, 1, 2, 2, 2, 1, 0, 1, 4⟩, ⟨0, 1, 0, 3, 0, 1, 2, 0, 0, 0, 2, 1, 1⟩,
  ⟨0, 1, 0, 1, 2, 3, 1, 1, 2, 2, 0, 1, 1⟩, ⟨0, 1, 0, 3, 0, 1, 2, 1, 1, 1, 0, 2, 4⟩, ⟨0, 1, 0, 1, 0, 3, 2, 1, 2, 1, 0, 1, 1⟩, ⟨0, 1, 0, 1, 0, 3, 2, 1, 1, 0, 2, 2, 1⟩,
  ⟨0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 1, 2, 1⟩
]
private lemma hval_m4_c4 : checkValidM4Mats 1309 (1, 0, 1) (1, 1, 2) (0, 0, 1) mats_m4_d1309_c4 = true := by decide +kernel
private lemma hmap_m4_c4 : mats_m4_d1309_c4.map IntMat3.toModM4 = matsM4_d1309_c4 := by decide +kernel
private lemma hcov_m4_c4 : checkM4Cover384 matsM4_d1309_c4 = true := by decide +kernel

/-! #### Sub-cone `c5`: rays `[1, 1, 2], [0, 1, 1], [0, 0, 1]` (`16` matrices) -/
private def mats_m4_d1309_c5 : List IntMat3 := [
  ⟨374, 1120, 2315, (-748), (-161), 760, (-187), 770, (-594)⟩, ⟨(-154), 770, 2695, 812, (-133), 308, (-91), (-854), 462⟩, ⟨969, 1190, 1020, (-476), 357, 1428, (-204), 714, (-697)⟩, ⟨(-974), 280, 1915, 532, (-161), 1400, (-107), (-910), (-6)⟩,
  ⟨686, 910, 2135, (-644), (-133), 1148, (-203), 826, (-378)⟩, ⟨(-986), 1190, 935, 8, (-623), 1628, (-385), (-616), (-462)⟩, ⟨374, 1700, 1445, (-220), (-559), 1600, (-539), 350, (-126)⟩, ⟨1139, (-340), 1360, (-136), 1037, 1088, 272, 544, (-867)⟩,
  ⟨(-626), 1770, 585, 48, (-257), 1812, (-513), (-444), (-58)⟩, ⟨(-539), 1540, 1540, 56, (-721), 1540, (-532), (-350), (-231)⟩, ⟨(-19), (-140), 2920, 200, 1267, 128, 568, (-224), (-3)⟩, ⟨(-781), 260, 2320, 616, (-371), 1120, (-176), (-880), (-99)⟩,
  ⟨(-626), (-200), 2555, 668, (-577), 728, (-203), (-826), (-378)⟩, ⟨(-1094), (-140), 1595, 436, (-497), 1408, (-91), (-854), (-462)⟩, ⟨986, 510, 1785, (-336), 1183, 252, 303, 324, (-1022)⟩, ⟨1066, 450, 1575, (-360), 1103, 588, 225, 456, (-1022)⟩
]
private def matsM4_d1309_c5 : List ModM4Mat := [
  ⟨0, 1, 0, 3, 2, 1, 2, 1, 1, 1, 0, 2, 4⟩, ⟨0, 1, 0, 3, 0, 1, 2, 2, 2, 1, 0, 1, 1⟩, ⟨0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 2, 2, 4⟩, ⟨0, 1, 0, 3, 2, 1, 1, 1, 2, 2, 0, 1, 1⟩,
  ⟨0, 1, 0, 3, 0, 1, 1, 2, 2, 0, 2, 2, 1⟩, ⟨0, 1, 0, 1, 2, 1, 2, 1, 2, 0, 1, 2, 4⟩, ⟨0, 1, 0, 3, 2, 3, 2, 2, 1, 0, 1, 2, 4⟩, ⟨0, 1, 0, 3, 0, 1, 2, 2, 2, 1, 0, 1, 4⟩,
  ⟨0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 2, 4⟩, ⟨0, 1, 0, 1, 2, 1, 2, 2, 1, 0, 2, 1, 1⟩, ⟨0, 1, 0, 1, 0, 1, 2, 1, 2, 0, 2, 1, 1⟩, ⟨0, 1, 0, 3, 0, 1, 1, 1, 1, 0, 1, 1, 4⟩,
  ⟨0, 1, 0, 3, 2, 1, 2, 2, 2, 2, 0, 2, 4⟩, ⟨0, 1, 0, 3, 2, 1, 1, 1, 1, 0, 2, 2, 1⟩, ⟨0, 1, 0, 1, 2, 3, 0, 1, 0, 2, 0, 1, 1⟩, ⟨0, 1, 0, 3, 2, 1, 0, 2, 0, 1, 0, 1, 1⟩
]
private lemma hval_m4_c5 : checkValidM4Mats 1309 (1, 1, 2) (0, 1, 1) (0, 0, 1) mats_m4_d1309_c5 = true := by decide +kernel
private lemma hmap_m4_c5 : mats_m4_d1309_c5.map IntMat3.toModM4 = matsM4_d1309_c5 := by decide +kernel
private lemma hcov_m4_c5 : checkM4Cover384 matsM4_d1309_c5 = true := by decide +kernel

/-! #### Sub-cone `c6`: rays `[1, 1, 0], [1, 2, 1], [1, 0, 1]` (`18` matrices) -/
private def mats_m4_d1309_c6 : List IntMat3 := [
  ⟨169, 590, 2780, 716, 571, (-460), 284, (-790), 249⟩, ⟨374, 1900, 805, 748, (-463), 448, 187, 166, (-1218)⟩, ⟨506, (-110), 2695, 424, 1103, (-308), 449, (-496), (-462)⟩, ⟨1146, 970, 345, (-368), 897, 1068, (-111), 516, (-1058)⟩,
  ⟨1271, 470, 220, (-196), 1253, 308, 20, 166, (-1287)⟩, ⟨11, 1280, 2300, 704, (-547), 592, (-308), (-616), 693⟩, ⟨254, 2030, 55, 448, (-161), 1540, 479, (-140), (-726)⟩, ⟨154, 70, 2905, 308, 1211, (-140), (-539), 350, 126⟩,
  ⟨986, (-510), 1785, 336, 1183, (-252), 303, (-324), (-1022)⟩, ⟨374, 1870, 935, 728, (-497), 532, 223, 184, (-1182)⟩, ⟨1186, 860, 235, (-316), 943, 1072, (-107), 514, (-1062)⟩, ⟨(-146), 1510, 1975, 688, 577, (-628), (-319), 484, (-858)⟩,
  ⟨946, 1430, 55, (-176), 257, 1772, (-385), 644, (-378)⟩, ⟨561, (-110), 2640, 476, 1029, (-420), 408, (-570), (-481)⟩, ⟨869, 1500, (-540), 264, (-67), 1752, 396, (-636), (-347)⟩, ⟨374, 0, 2805, 468, 1057, (-312), 453, (-546), (-302)⟩,
  ⟨869, 1540, 220, (-344), 371, 1600, (-364), 560, (-651)⟩, ⟨(-26), 970, 2585, 808, (-239), 220, (-127), (-800), 594⟩
]
private def matsM4_d1309_c6 : List ModM4Mat := [
  ⟨0, 1, 0, 1, 0, 1, 2, 1, 2, 0, 1, 2, 4⟩, ⟨0, 1, 0, 1, 2, 3, 1, 2, 1, 0, 2, 1, 4⟩, ⟨0, 1, 0, 3, 2, 1, 1, 2, 1, 1, 0, 1, 1⟩, ⟨0, 1, 0, 3, 2, 3, 1, 0, 0, 0, 1, 1, 1⟩,
  ⟨0, 1, 0, 3, 0, 1, 2, 2, 2, 1, 0, 1, 1⟩, ⟨0, 1, 0, 3, 0, 1, 2, 2, 1, 0, 1, 2, 1⟩, ⟨0, 1, 0, 1, 2, 1, 1, 1, 1, 1, 0, 1, 4⟩, ⟨0, 1, 0, 3, 0, 3, 2, 2, 1, 2, 0, 1, 4⟩,
  ⟨0, 1, 0, 1, 2, 3, 0, 1, 0, 2, 0, 1, 1⟩, ⟨0, 1, 0, 1, 2, 1, 2, 1, 1, 0, 2, 2, 4⟩, ⟨0, 1, 0, 3, 2, 1, 2, 1, 1, 2, 0, 1, 1⟩, ⟨0, 1, 0, 3, 2, 1, 1, 1, 2, 0, 2, 1, 4⟩,
  ⟨0, 1, 0, 1, 2, 1, 1, 2, 2, 0, 1, 1, 1⟩, ⟨0, 1, 0, 1, 0, 3, 2, 0, 0, 0, 1, 2, 1⟩, ⟨0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 4⟩, ⟨0, 1, 0, 3, 2, 3, 0, 1, 0, 2, 0, 1, 4⟩,
  ⟨0, 1, 0, 1, 0, 1, 1, 2, 1, 1, 0, 1, 4⟩, ⟨0, 1, 0, 3, 2, 3, 1, 1, 1, 0, 2, 2, 4⟩
]
private lemma hval_m4_c6 : checkValidM4Mats 1309 (1, 1, 0) (1, 2, 1) (1, 0, 1) mats_m4_d1309_c6 = true := by decide +kernel
private lemma hmap_m4_c6 : mats_m4_d1309_c6.map IntMat3.toModM4 = matsM4_d1309_c6 := by decide +kernel
private lemma hcov_m4_c6 : checkM4Cover384 matsM4_d1309_c6 = true := by decide +kernel

/-! #### Sub-cone `c7`: rays `[1, 2, 1], [0, 1, 1], [1, 0, 1]` (`16` matrices) -/
private def mats_m4_d1309_c7 : List IntMat3 := [
  ⟨(-119), 1190, 2380, 700, 623, (-448), (-308), 616, (-693)⟩, ⟨(-494), (-350), 2665, 256, 1183, 548, (-511), 364, (-378)⟩, ⟨(-11), 1960, 940, (-176), (-413), 1712, (-572), 56, (-267)⟩, ⟨969, 1190, 1020, (-476), 357, 1428, (-204), 714, (-697)⟩,
  ⟨169, 590, 2780, 716, 571, (-460), 284, (-790), 249⟩, ⟨(-19), (-140), 2920, 200, 1267, 128, (-568), 224, 3⟩, ⟨(-781), 260, 2320, 616, (-371), 1120, (-176), (-880), (-99)⟩, ⟨426, (-380), 2715, (-100), 1263, 432, (-549), (-174), 382⟩,
  ⟨374, (-550), 2695, 272, 1217, 308, 527, (-236), (-462)⟩, ⟨(-66), (-650), 2775, 440, 1041, 540, 495, (-480), (-166)⟩, ⟨(-374), 1530, 1785, 792, 337, 252, (-33), 576, (-1022)⟩, ⟨(-626), (-120), 2565, 708, 257, 888, 117, (-906), 58⟩,
  ⟨401, (-270), 2760, (-252), 1211, 420, (-528), (-330), 319⟩, ⟨(-434), 1750, 1225, 700, 91, 980, 245, 490, (-966)⟩, ⟨(-881), 650, 1960, 524, (-293), 1372, (-224), (-854), 63⟩, ⟨221, 1880, 1120, 272, (-547), 1568, 544, (-16), (-483)⟩
]
private def matsM4_d1309_c7 : List ModM4Mat := [
  ⟨0, 1, 0, 1, 2, 3, 1, 2, 2, 2, 0, 1, 1⟩, ⟨0, 1, 0, 3, 2, 3, 1, 1, 2, 0, 2, 1, 1⟩, ⟨0, 1, 0, 1, 0, 1, 1, 1, 2, 2, 0, 1, 4⟩, ⟨0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 2, 2, 4⟩,
  ⟨0, 1, 0, 1, 0, 1, 2, 1, 2, 0, 1, 2, 4⟩, ⟨0, 1, 0, 1, 0, 3, 2, 1, 2, 1, 0, 1, 1⟩, ⟨0, 1, 0, 3, 0, 1, 1, 1, 1, 0, 1, 1, 4⟩, ⟨0, 1, 0, 1, 2, 1, 2, 0, 0, 0, 1, 1, 1⟩,
  ⟨0, 1, 0, 1, 2, 1, 2, 2, 2, 1, 0, 1, 4⟩, ⟨0, 1, 0, 1, 2, 1, 2, 0, 0, 0, 1, 2, 4⟩, ⟨0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 1⟩, ⟨0, 1, 0, 3, 2, 3, 0, 2, 0, 1, 0, 1, 4⟩,
  ⟨0, 1, 0, 1, 0, 3, 0, 2, 0, 2, 0, 1, 1⟩, ⟨0, 1, 0, 3, 0, 3, 1, 1, 2, 0, 2, 1, 1⟩, ⟨0, 1, 0, 3, 0, 3, 2, 1, 1, 2, 0, 1, 4⟩, ⟨0, 1, 0, 1, 0, 1, 2, 2, 2, 0, 1, 1, 1⟩
]
private lemma hval_m4_c7 : checkValidM4Mats 1309 (1, 2, 1) (0, 1, 1) (1, 0, 1) mats_m4_d1309_c7 = true := by decide +kernel
private lemma hmap_m4_c7 : mats_m4_d1309_c7.map IntMat3.toModM4 = matsM4_d1309_c7 := by decide +kernel
private lemma hcov_m4_c7 : checkM4Cover384 matsM4_d1309_c7 = true := by decide +kernel

/-! ### Part 3: Headline `m = 4` Unconditional Positive-Density Theorems -/

/-- **Phase 7c Headline Theorem — Unconditional Positive Density for Sun's Conjecture 5 at `m = 4` (`r = 0`)**:
Every `n = 1713481 * k + 671113` (`k : ℕ`, asymptotic density `1 / 1309² = 1 / 1,713,481 ≈ 0.000058%`)
is unconditionally representable as `p₅(x₁) + p₆(x₂) + p₇(x₃)` (`r = 0`). -/
theorem conjecture5_m4_pos_density_1309 (k : ℕ) :
    Conjecture5At 4 (1713481 * k + 671113) := by
  have h_1309s : 47 * 1309 ^ 2 = 120 * 671113 + 47 := by norm_num
  obtain ⟨X0, Y0, Z0, hX0, hY0, hZ0, hell⟩ := exists_octant_m4_ellipsoid k
  have : 1713481 = 1309 ^ 2 := by norm_num
  rw [this]
  by_cases hA : Y0 + Z0 ≤ X0
  · by_cases hB : Z0 ≤ Y0
    · exact conjecture5_m4_of_subcone 1309 671113 k 1 (1, 0, 0) (1, 1, 0) (2, 1, 1) mats_m4_d1309_c0 matsM4_d1309_c0 (X0 - Y0 - Z0) (Y0 - Z0) Z0 (by omega) h_1309s X0 Y0 Z0 hell (by omega) (by omega) (by omega) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) hval_m4_c0 hmap_m4_c0 hcov_m4_c0
    · exact conjecture5_m4_of_subcone 1309 671113 k 1 (1, 0, 0) (2, 1, 1) (1, 0, 1) mats_m4_d1309_c1 matsM4_d1309_c1 (X0 - Y0 - Z0) Y0 (Z0 - Y0) (by omega) h_1309s X0 Y0 Z0 hell (by omega) (by omega) (by omega) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) hval_m4_c1 hmap_m4_c1 hcov_m4_c1
  · by_cases hC : X0 + Z0 ≤ Y0
    · by_cases hD : Z0 ≤ X0
      · exact conjecture5_m4_of_subcone 1309 671113 k 1 (1, 1, 0) (0, 1, 0) (1, 2, 1) mats_m4_d1309_c2 matsM4_d1309_c2 (X0 - Z0) (Y0 - X0 - Z0) Z0 (by omega) h_1309s X0 Y0 Z0 hell (by omega) (by omega) (by omega) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) hval_m4_c2 hmap_m4_c2 hcov_m4_c2
      · exact conjecture5_m4_of_subcone 1309 671113 k 1 (1, 2, 1) (0, 1, 0) (0, 1, 1) mats_m4_d1309_c3 matsM4_d1309_c3 X0 (Y0 - X0 - Z0) (Z0 - X0) (by omega) h_1309s X0 Y0 Z0 hell (by omega) (by omega) (by omega) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) hval_m4_c3 hmap_m4_c3 hcov_m4_c3
    · by_cases hE : X0 + Y0 ≤ Z0
      · by_cases hF : Y0 ≤ X0
        · exact conjecture5_m4_of_subcone 1309 671113 k 1 (1, 0, 1) (1, 1, 2) (0, 0, 1) mats_m4_d1309_c4 matsM4_d1309_c4 (X0 - Y0) Y0 (Z0 - X0 - Y0) (by omega) h_1309s X0 Y0 Z0 hell (by omega) (by omega) (by omega) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) hval_m4_c4 hmap_m4_c4 hcov_m4_c4
        · exact conjecture5_m4_of_subcone 1309 671113 k 1 (1, 1, 2) (0, 1, 1) (0, 0, 1) mats_m4_d1309_c5 matsM4_d1309_c5 X0 (Y0 - X0) (Z0 - X0 - Y0) (by omega) h_1309s X0 Y0 Z0 hell (by omega) (by omega) (by omega) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) hval_m4_c5 hmap_m4_c5 hcov_m4_c5
      · by_cases hG : Z0 ≤ X0
        · exact conjecture5_m4_of_subcone 1309 671113 k 2 (1, 1, 0) (1, 2, 1) (1, 0, 1) mats_m4_d1309_c6 matsM4_d1309_c6 (2 * X0 - 2 * Z0) (-X0 + Y0 + Z0) (X0 - Y0 + Z0) (by omega) h_1309s X0 Y0 Z0 hell (by omega) (by omega) (by omega) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) hval_m4_c6 hmap_m4_c6 hcov_m4_c6
        · exact conjecture5_m4_of_subcone 1309 671113 k 2 (1, 2, 1) (0, 1, 1) (1, 0, 1) mats_m4_d1309_c7 matsM4_d1309_c7 (X0 + Y0 - Z0) (-2 * X0 + 2 * Z0) (X0 - Y0 + Z0) (by omega) h_1309s X0 Y0 Z0 hell (by omega) (by omega) (by omega) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) hval_m4_c7 hmap_m4_c7 hcov_m4_c7

/-- Corollary: unconditional positive density for `Conjecture4At 4` (`1713481 * k + 671113`). -/
theorem conjecture4_m4_pos_density_1309 (k : ℕ) :
    Conjecture4At 4 (1713481 * k + 671113) := by
  obtain ⟨x1, x2, x3, hx⟩ := conjecture5_m4_pos_density_1309 k
  exact ⟨x1, x2, x3, 0, by omega, by omega⟩

/-- Corollary: unconditional positive density for `Conjecture2At 4` (`1713481 * k + 671113`). -/
theorem conjecture2_m4_pos_density_1309 (k : ℕ) :
    Conjecture2At 4 (1713481 * k + 671113) :=
  conjecture2At_of_conjecture4At 4 (1713481 * k + 671113) (by omega) (conjecture4_m4_pos_density_1309 k)

end OeisA160324
