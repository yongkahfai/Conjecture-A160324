module

public import RegularForm123_ThreeMulOdd
public import OeisA160324_Conjecture2M6M7Complete
public import OeisA160324_Conjecture2M4Base_S1
public import OeisA160324_Conjecture2M4Base_S2
public import OeisA160324_Conjecture2M4Base_S3
public import OeisA160324_Conjecture2M4Base_S4

/-!
# Phase 10 (`v9.0`) — Complete Resolution of Sun's Conjecture 2 for All `m ≥ 4` and `conjecture2 ↔ conjecture1`

Proves unconditionally (zero `sorry`, zero `native_decide`, zero `set_option`,
zero `termination_by`, default `maxHeartbeats`, standard axioms only):

- `subtriple_5_6_8_ellipsoid_int` and `subtriple_5_6_8_of_cone`: exact signed bijection
  `U² + 2W² + 3V² = 6 * (p₅(x) + p₆(y) + p₈(w)) + 3` (`s ∈ {+1, -1}`).
- `subtriple_5_6_8_pos_density_125`:
  `∀ k : ℕ, ∃ x y w : ℕ, p₅(x) + p₆(y) + p₈(w) = 15625 * k + 7812`,
  using `RegularForm123.regular_1_2_3_of_three_mul_odd` and a `16tri` partition of `128`
  maximal-order reduced `O(1, 2, 3)` similarities at `D = 125` (`8` mats/cone, pure kernel
  `decide +kernel` over all `96` non-radical `(U mod 12, W mod 3, V mod 12)` CRT classes).
- `poly7_surj_mod_15625`: elementary 5-adic Hensel bijection for `p₇(z)` modulo `5⁶ = 15,625`.
- `conjecture2_m4_all_nat (n : ℕ) : Conjecture2At 4 n`
- `conjecture2_all_m_ge_4 (m n : ℕ) (hm : 4 ≤ m) : Conjecture2At m n`
- `conjecture2_iff_conjecture1 : (∀ m > 2, ∀ n : ℕ, Conjecture2At m n) ↔ (∀ n : ℕ, 0 < a n)`
-/

@[expose] public section

namespace OeisA160324

/-! ### Part 1: Signed `(p₅, p₆, p₈) ↔ U² + 2W² + 3V² = 6N + 3` Bijection -/

private lemma two_mul_poly_int_10 (k x : ℕ) (hk : 2 ≤ k) :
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

/-- Exact signed `(p₅, p₆, p₈)` regular-ellipsoid identity:
for `X = U + 3V`, `Y = s * (U - V)` (`s = ±1`), `W = 3w - 1`:
`U² + 2W² + 3V² = 6 * (p₅(x) + p₆(y) + p₈(w)) + 3`. -/
theorem subtriple_5_6_8_ellipsoid_int (x y w : ℕ) (U W V : ℤ) (signY : Bool)
    (hX : U + 3 * V = 6 * (x : ℤ) - 1)
    (hY : (if signY then (1 : ℤ) else -1) * (U - V) = 4 * (y : ℤ) - 1)
    (hW : W = 3 * (w : ℤ) - 1) :
    U ^ 2 + 2 * W ^ 2 + 3 * V ^ 2 =
      6 * ((polygonalNumber 5 x + polygonalNumber 6 y + polygonalNumber 8 w : ℕ) : ℤ) + 3 := by
  have h5 := two_mul_poly_int_10 5 x (by norm_num)
  have h6 := two_mul_poly_int_10 6 y (by norm_num)
  have h8 := two_mul_poly_int_10 8 w (by norm_num)
  norm_num at h5 h6 h8
  have hY2 : (U - V) ^ 2 = (4 * (y : ℤ) - 1) ^ 2 := by
    cases signY <;> simp at hY <;> nlinarith
  have h4 : 4 * (U ^ 2 + 2 * W ^ 2 + 3 * V ^ 2) =
      (U + 3 * V) ^ 2 + 3 * (U - V) ^ 2 + 8 * W ^ 2 := by ring
  rw [hX, hY2, hW] at h4
  push_cast
  rw [hW]
  ring_nf at h4 h5 h6 h8 ⊢
  linarith [h4, h5, h6, h8]

/-- Signed inverse cone lemma for `(p₅, p₆, p₈)`. -/
theorem subtriple_5_6_8_of_cone {n : ℕ} {U W V : ℤ} {signY : Bool}
    (hell : U ^ 2 + 2 * W ^ 2 + 3 * V ^ 2 = 6 * (n : ℤ) + 3)
    (hU3V : 0 ≤ U + 3 * V)
    (hUV : 0 ≤ (if signY then (1 : ℤ) else -1) * (U - V))
    (hW : 0 ≤ W)
    (hdX : (6 : ℤ) ∣ U + 3 * V + 1)
    (hdY : (4 : ℤ) ∣ (if signY then (1 : ℤ) else -1) * (U - V) + 1)
    (hdW : (3 : ℤ) ∣ W + 1) :
    ∃ x y w : ℕ, polygonalNumber 5 x + polygonalNumber 6 y + polygonalNumber 8 w = n := by
  obtain ⟨qx, hqx⟩ := hdX
  obtain ⟨qy, hqy⟩ := hdY
  obtain ⟨qw, hqw⟩ := hdW
  let x := qx.toNat
  let y := qy.toNat
  let w := qw.toNat
  have hx : (x : ℤ) = qx := Int.toNat_of_nonneg (by omega)
  have hy : (y : ℤ) = qy := Int.toNat_of_nonneg (by omega)
  have hw : (w : ℤ) = qw := Int.toNat_of_nonneg (by omega)
  have hbij := subtriple_5_6_8_ellipsoid_int x y w U W V signY
    (by omega) (by omega) (by omega)
  rw [hell] at hbij
  have heq : ((polygonalNumber 5 x + polygonalNumber 6 y + polygonalNumber 8 w : ℕ) : ℤ) = (n : ℤ) := by
    omega
  exact ⟨x, y, w, by exact_mod_cast heq⟩

/-! ### Part 2: `16tri` Barycentric Tree & `D = 125` `128`-Matrix `O(1, 2, 3)` Cover -/

private def InCone (r1 r2 r3 : ℤ × ℤ × ℤ) (v : ℤ × ℤ × ℤ) : Prop :=
  ∃ α β γ : ℤ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
    ∃ δ : ℤ, 0 < δ ∧
      δ * v.1 = α * r1.1 + β * r2.1 + γ * r3.1 ∧
      δ * v.2.1 = α * r1.2.1 + β * r2.2.1 + γ * r3.2.1 ∧
      δ * v.2.2 = α * r1.2.2 + β * r2.2.2 + γ * r3.2.2

private lemma inCone_subdiv4 {a b c v : ℤ × ℤ × ℤ} (h : InCone a b c v) :
    let ab : ℤ × ℤ × ℤ := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
    let bc : ℤ × ℤ × ℤ := (b.1 + c.1, b.2.1 + c.2.1, b.2.2 + c.2.2)
    let ca : ℤ × ℤ × ℤ := (c.1 + a.1, c.2.1 + a.2.1, c.2.2 + a.2.2)
    InCone a ab ca v ∨ InCone b bc ab v ∨ InCone c ca bc v ∨ InCone ab bc ca v := by
  dsimp only
  obtain ⟨α, β, γ, hα, hβ, hγ, δ, hδ, h1, h2, h3⟩ := h
  by_cases hA : β + γ ≤ α
  · left
    exact ⟨α - β - γ, β, γ, by omega, hβ, hγ, δ, hδ, by linarith, by linarith, by linarith⟩
  · by_cases hB : α + γ ≤ β
    · right; left
      exact ⟨β - α - γ, γ, α, by omega, hγ, hα, δ, hδ, by linarith, by linarith, by linarith⟩
    · by_cases hC : α + β ≤ γ
      · right; right; left
        exact ⟨γ - α - β, α, β, by omega, hα, hβ, δ, hδ, by linarith, by linarith, by linarith⟩
      · right; right; right
        exact ⟨α + β - γ, β + γ - α, γ + α - β, by omega, by omega, by omega,
          2 * δ, by omega, by linarith, by linarith, by linarith⟩

private def rayOk568B (R : IntMat3) (sy : Bool) (r : ℤ × ℤ × ℤ) : Bool :=
  let up := R.s r.1 r.2.1 r.2.2
  let wp := R.t r.1 r.2.1 r.2.2
  let vp := R.u r.1 r.2.1 r.2.2
  let uv := if sy then up - vp else vp - up
  decide (0 ≤ up + 3 * vp) && decide (0 ≤ uv) && decide (0 ≤ wp)

private def isSim125B (R : IntMat3) : Bool :=
  decide (R.a11 ^ 2 + 2 * R.a21 ^ 2 + 3 * R.a31 ^ 2 = 15625) &&
  decide (R.a12 ^ 2 + 2 * R.a22 ^ 2 + 3 * R.a32 ^ 2 = 31250) &&
  decide (R.a13 ^ 2 + 2 * R.a23 ^ 2 + 3 * R.a33 ^ 2 = 46875) &&
  decide (R.a11 * R.a12 + 2 * R.a21 * R.a22 + 3 * R.a31 * R.a32 = 0) &&
  decide (R.a11 * R.a13 + 2 * R.a21 * R.a23 + 3 * R.a31 * R.a33 = 0) &&
  decide (R.a12 * R.a13 + 2 * R.a22 * R.a23 + 3 * R.a32 * R.a33 = 0) &&
  decide (R.a12 % 2 = 0) && decide (R.a32 % 2 = 0) &&
  decide ((R.a12 - R.a32) % 4 = 0)

private lemma sim125_norm {R : IntMat3} (h : isSim125B R = true) (u w v : ℤ) :
    (R.s u w v) ^ 2 + 2 * (R.t u w v) ^ 2 + 3 * (R.u u w v) ^ 2 =
      15625 * (u ^ 2 + 2 * w ^ 2 + 3 * v ^ 2) := by
  simp only [isSim125B, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h11, h22⟩, h33⟩, h12⟩, h13⟩, h23⟩, _⟩, _⟩, _⟩ := h
  unfold IntMat3.s IntMat3.t IntMat3.u
  linear_combination
    u ^ 2 * h11 + w ^ 2 * h22 + v ^ 2 * h33 +
    2 * u * w * h12 + 2 * u * v * h13 + 2 * w * v * h23

private lemma sim125_even_mid {R : IntMat3} (h : isSim125B R = true) :
    R.a12 % 2 = 0 ∧ R.a32 % 2 = 0 ∧ (R.a12 - R.a32) % 4 = 0 := by
  simp only [isSim125B, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

private lemma nonneg_of_inCone_rays {R : IntMat3} {sy : Bool} {r1 r2 r3 : ℤ × ℤ × ℤ} {u w v : ℤ}
    (hr1 : rayOk568B R sy r1 = true)
    (hr2 : rayOk568B R sy r2 = true)
    (hr3 : rayOk568B R sy r3 = true)
    (hin : InCone r1 r2 r3 (u, w, v)) :
    0 ≤ R.s u w v + 3 * R.u u w v ∧
    0 ≤ (if sy then (1 : ℤ) else -1) * (R.s u w v - R.u u w v) ∧
    0 ≤ R.t u w v := by
  simp only [rayOk568B, Bool.and_eq_true, decide_eq_true_eq] at hr1 hr2 hr3
  obtain ⟨α, β, γ, hα, hβ, hγ, δ, hδ, h1, h2, h3⟩ := hin
  dsimp only at h1 h2 h3
  have hlin_s : δ * R.s u w v = α * R.s r1.1 r1.2.1 r1.2.2 +
      β * R.s r2.1 r2.2.1 r2.2.2 + γ * R.s r3.1 r3.2.1 r3.2.2 := by
    unfold IntMat3.s; linear_combination R.a11 * h1 + R.a12 * h2 + R.a13 * h3
  have hlin_t : δ * R.t u w v = α * R.t r1.1 r1.2.1 r1.2.2 +
      β * R.t r2.1 r2.2.1 r2.2.2 + γ * R.t r3.1 r3.2.1 r3.2.2 := by
    unfold IntMat3.t; linear_combination R.a21 * h1 + R.a22 * h2 + R.a23 * h3
  have hlin_u : δ * R.u u w v = α * R.u r1.1 r1.2.1 r1.2.2 +
      β * R.u r2.1 r2.2.1 r2.2.2 + γ * R.u r3.1 r3.2.1 r3.2.2 := by
    unfold IntMat3.u; linear_combination R.a31 * h1 + R.a32 * h2 + R.a33 * h3
  have hg1 : 0 ≤ δ * (R.s u w v + 3 * R.u u w v) := by
    have : δ * (R.s u w v + 3 * R.u u w v) =
        α * (R.s r1.1 r1.2.1 r1.2.2 + 3 * R.u r1.1 r1.2.1 r1.2.2) +
        β * (R.s r2.1 r2.2.1 r2.2.2 + 3 * R.u r2.1 r2.2.1 r2.2.2) +
        γ * (R.s r3.1 r3.2.1 r3.2.2 + 3 * R.u r3.1 r3.2.1 r3.2.2) := by
      linarith [hlin_s, hlin_u]
    rw [this]
    exact add_nonneg (add_nonneg (mul_nonneg hα hr1.1.1) (mul_nonneg hβ hr2.1.1))
      (mul_nonneg hγ hr3.1.1)
  have hg2 : 0 ≤ δ * ((if sy then (1 : ℤ) else -1) * (R.s u w v - R.u u w v)) := by
    cases sy
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hr1 hr2 hr3 ⊢
      have : δ * -(R.s u w v - R.u u w v) =
          α * (R.u r1.1 r1.2.1 r1.2.2 - R.s r1.1 r1.2.1 r1.2.2) +
          β * (R.u r2.1 r2.2.1 r2.2.2 - R.s r2.1 r2.2.1 r2.2.2) +
          γ * (R.u r3.1 r3.2.1 r3.2.2 - R.s r3.1 r3.2.1 r3.2.2) := by
        linarith [hlin_s, hlin_u]
      rw [this]
      exact add_nonneg (add_nonneg (mul_nonneg hα hr1.1.2) (mul_nonneg hβ hr2.1.2))
        (mul_nonneg hγ hr3.1.2)
    · simp only [↓reduceIte, one_mul] at hr1 hr2 hr3 ⊢
      have : δ * (R.s u w v - R.u u w v) =
          α * (R.s r1.1 r1.2.1 r1.2.2 - R.u r1.1 r1.2.1 r1.2.2) +
          β * (R.s r2.1 r2.2.1 r2.2.2 - R.u r2.1 r2.2.1 r2.2.2) +
          γ * (R.s r3.1 r3.2.1 r3.2.2 - R.u r3.1 r3.2.1 r3.2.2) := by
        linarith [hlin_s, hlin_u]
      rw [this]
      exact add_nonneg (add_nonneg (mul_nonneg hα hr1.1.2) (mul_nonneg hβ hr2.1.2))
        (mul_nonneg hγ hr3.1.2)
  have hg3 : 0 ≤ δ * R.t u w v := by
    rw [hlin_t]
    exact add_nonneg (add_nonneg (mul_nonneg hα hr1.2) (mul_nonneg hβ hr2.2))
      (mul_nonneg hγ hr3.2)
  exact ⟨nonneg_of_mul_nonneg_right hg1 hδ,
         nonneg_of_mul_nonneg_right hg2 hδ,
         nonneg_of_mul_nonneg_right hg3 hδ⟩

private def clsEff568 : List (ℕ × ℕ × ℕ) :=
  (List.range 12).flatMap fun u =>
    (List.range 3).flatMap fun w =>
      (List.range 12).filterMap fun v =>
        if ((u * u + 2 * w * w + 3 * v * v) % 6 == 3) && (u % 3 != 0 || w % 3 != 0)
        then some (u, w, v) else none

private lemma mem_clsEff568_of_seed {U W V : ℤ}
    (h6 : (U ^ 2 + 2 * W ^ 2 + 3 * V ^ 2) % 6 = 3)
    (hnr : ¬ ((3 : ℤ) ∣ U ∧ (3 : ℤ) ∣ W)) :
    ((U % 12).toNat, (W % 3).toNat, (V % 12).toNat) ∈ clsEff568 := by
  have hu_lt : (U % 12).toNat < 12 := by omega
  have hw_lt : (W % 3).toNat < 3 := by omega
  have hv_lt : (V % 12).toNat < 12 := by omega
  have hu' : ((U % 12).toNat : ℤ) = U % 12 := Int.toNat_of_nonneg (by omega)
  have hw' : ((W % 3).toNat : ℤ) = W % 3 := Int.toNat_of_nonneg (by omega)
  have hv' : ((V % 12).toNat : ℤ) = V % 12 := Int.toNat_of_nonneg (by omega)
  have hmod6 : ((U % 12).toNat * (U % 12).toNat + 2 * (W % 3).toNat * (W % 3).toNat +
      3 * (V % 12).toNat * (V % 12).toNat) % 6 = 3 := by
    have hdiv : U ^ 2 + 2 * W ^ 2 + 3 * V ^ 2 =
        (U % 12) ^ 2 + 2 * (W % 3) ^ 2 + 3 * (V % 12) ^ 2 +
        6 * (24 * (U / 12) ^ 2 + 4 * (U / 12) * (U % 12) +
             3 * (W / 3) ^ 2 + 2 * (W / 3) * (W % 3) +
             72 * (V / 12) ^ 2 + 12 * (V / 12) * (V % 12)) := by
      have hU : U = 12 * (U / 12) + U % 12 := by omega
      have hW : W = 3 * (W / 3) + W % 3 := by omega
      have hV : V = 12 * (V / 12) + V % 12 := by omega
      conv_lhs => rw [hU, hW, hV]
      ring
    have hz : ((U % 12) ^ 2 + 2 * (W % 3) ^ 2 + 3 * (V % 12) ^ 2) % 6 = 3 := by omega
    zify
    rw [hu', hw', hv']
    simpa [sq, mul_assoc] using hz
  have hnr_nat : (U % 12).toNat % 3 ≠ 0 ∨ (W % 3).toNat % 3 ≠ 0 := by omega
  simp only [clsEff568, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  exact ⟨(U % 12).toNat, hu_lt, (W % 3).toNat, hw_lt, (V % 12).toNat, hv_lt,
    by simp [hmod6, hnr_nat]⟩

private def hitTarget568B (R : IntMat3) (sy : Bool) (c : ℕ × ℕ × ℕ) : Bool :=
  let u : ℤ := c.1
  let w : ℤ := c.2.1
  let v : ℤ := c.2.2
  let up := R.s u w v
  let wp := R.t u w v
  let vp := R.u u w v
  let uv := if sy then up - vp else vp - up
  decide ((up + 3 * vp + 1) % 6 = 0) &&
  decide ((uv + 1) % 4 = 0) &&
  decide ((wp + 1) % 3 = 0)

private def coneCovered125B (mats : List (IntMat3 × Bool)) (r1 r2 r3 : ℤ × ℤ × ℤ) : Bool :=
  mats.all (fun e => isSim125B e.1 && rayOk568B e.1 e.2 r1 &&
    rayOk568B e.1 e.2 r2 && rayOk568B e.1 e.2 r3) &&
  clsEff568.all (fun c => mats.any (fun e => hitTarget568B e.1 e.2 c))

private lemma target_dvd_of_hit {R : IntMat3} {sy : Bool} {U W V : ℤ}
    (hsim : isSim125B R = true)
    (hhit : hitTarget568B R sy ((U % 12).toNat, (W % 3).toNat, (V % 12).toNat) = true) :
    (6 : ℤ) ∣ R.s U W V + 3 * R.u U W V + 1 ∧
    (4 : ℤ) ∣ (if sy then (1 : ℤ) else -1) * (R.s U W V - R.u U W V) + 1 ∧
    (3 : ℤ) ∣ R.t U W V + 1 := by
  have ⟨he1, he3, he13⟩ := sim125_even_mid hsim
  obtain ⟨k1, hk1⟩ : (2 : ℤ) ∣ R.a12 := Int.dvd_of_emod_eq_zero he1
  obtain ⟨k3, hk3⟩ : (2 : ℤ) ∣ R.a32 := Int.dvd_of_emod_eq_zero he3
  obtain ⟨k13, hk13⟩ : (4 : ℤ) ∣ R.a12 - R.a32 := Int.dvd_of_emod_eq_zero he13
  simp only [hitTarget568B, Bool.and_eq_true, decide_eq_true_eq] at hhit
  obtain ⟨⟨h6, h4⟩, h3⟩ := hhit
  have hu' : ((U % 12).toNat : ℤ) = U % 12 := Int.toNat_of_nonneg (by omega)
  have hw' : ((W % 3).toNat : ℤ) = W % 3 := Int.toNat_of_nonneg (by omega)
  have hv' : ((V % 12).toNat : ℤ) = V % 12 := Int.toNat_of_nonneg (by omega)
  rw [hu', hw', hv'] at h6 h4 h3
  have hU : U = 12 * (U / 12) + U % 12 := by omega
  have hW : W = 3 * (W / 3) + W % 3 := by omega
  have hV : V = 12 * (V / 12) + V % 12 := by omega
  have hs_diff : R.s U W V - R.s (U % 12) (W % 3) (V % 12) =
      6 * (2 * R.a11 * (U / 12) + k1 * (W / 3) + 2 * R.a13 * (V / 12)) := by
    unfold IntMat3.s; rw [hk1]
    linear_combination R.a11 * hU + 2 * k1 * hW + R.a13 * hV
  have hu_diff : R.u U W V - R.u (U % 12) (W % 3) (V % 12) =
      6 * (2 * R.a31 * (U / 12) + k3 * (W / 3) + 2 * R.a33 * (V / 12)) := by
    unfold IntMat3.u; rw [hk3]
    linear_combination R.a31 * hU + 2 * k3 * hW + R.a33 * hV
  have ht_diff : R.t U W V - R.t (U % 12) (W % 3) (V % 12) =
      3 * (4 * R.a21 * (U / 12) + R.a22 * (W / 3) + 4 * R.a23 * (V / 12)) := by
    unfold IntMat3.t
    linear_combination R.a21 * hU + R.a22 * hW + R.a23 * hV
  have hd6 : (6 : ℤ) ∣ R.s U W V + 3 * R.u U W V + 1 := by omega
  have hd3 : (3 : ℤ) ∣ R.t U W V + 1 := by omega
  have hd4 : (4 : ℤ) ∣ (if sy then (1 : ℤ) else -1) * (R.s U W V - R.u U W V) + 1 := by
    have hsd : R.s U W V - R.u U W V - (R.s (U % 12) (W % 3) (V % 12) - R.u (U % 12) (W % 3) (V % 12)) =
        4 * (3 * (R.a11 - R.a31) * (U / 12) + 3 * k13 * (W / 3) + 3 * (R.a13 - R.a33) * (V / 12)) := by
      unfold IntMat3.s IntMat3.u
      linear_combination (R.a11 - R.a31) * hU + (R.a12 - R.a32) * hW +
        (R.a13 - R.a33) * hV + 3 * (W / 3) * hk13
    cases sy <;> simp at h4 ⊢ <;> omega
  exact ⟨hd6, hd4, hd3⟩


private def m4Cover_0 : List (IntMat3 × Bool) := [
  (⟨-95, 84, 96, 30, 109, -54, 40, 12, 103⟩, false),
  (⟨-77, -24, 168, 12, 119, 42, 56, -28, 71⟩, false),
  (⟨-55, 132, 108, 30, -47, 132, 60, 56, -11⟩, false),
  (⟨-55, 156, 36, 30, -1, 144, 60, 48, -37⟩, false),
  (⟨-50, -30, 195, 15, 119, 39, 65, -26, 44⟩, false),
  (⟨-50, -30, 195, 45, 97, 57, 55, -62, 28⟩, false),
  (⟨-37, -144, 108, 72, -61, -48, 36, 32, 101⟩, false),
  (⟨26, -102, -171, 39, 97, -69, 63, -26, 52⟩, false)
]

private theorem hm4Cover_0 :
    coneCovered125B m4Cover_0 (1, 0, 0) (2, 1, 0) (2, 0, 1) = true := by
  decide +kernel

private def m4Cover_1 : List (IntMat3 × Bool) := [
  (⟨-107, 24, 108, -12, 109, -72, 36, 48, 91⟩, false),
  (⟨-98, 54, -117, -27, 71, 117, 39, 78, -44⟩, false),
  (⟨-94, 18, 141, 51, -47, 111, 23, 94, 28⟩, false),
  (⟨-94, 102, -69, -9, 47, 141, 47, 74, -28⟩, false),
  (⟨-55, -60, 180, 78, 1, 72, -12, 96, 37⟩, false),
  (⟨-55, 156, 36, 30, -1, 144, 60, 48, -37⟩, false),
  (⟨-50, 30, -195, -15, 119, 39, 65, 26, -44⟩, false),
  (⟨-41, -108, 156, -6, 97, 96, 68, -16, 37⟩, false)
]

private theorem hm4Cover_1 :
    coneCovered125B m4Cover_1 (1, 1, 0) (2, 1, 1) (2, 1, 0) = true := by
  decide +kernel

private def m4Cover_2 : List (IntMat3 × Bool) := [
  (⟨-118, 54, -27, 27, 119, 3, -9, 2, 124⟩, false),
  (⟨-118, 54, 27, 27, 119, -3, 9, -2, 124⟩, false),
  (⟨-107, -24, 108, 12, 109, 72, 36, -48, 91⟩, false),
  (⟨-95, -108, 48, -30, 83, 102, 40, -44, 89⟩, false),
  (⟨-94, 18, 141, 51, -47, 111, 23, 94, 28⟩, false),
  (⟨-77, -24, 168, 12, 119, 42, 56, -28, 71⟩, false),
  (⟨-67, -144, 48, 72, -71, -18, 16, 12, 121⟩, false),
  (⟨22, -174, 3, -3, 1, 153, 71, 18, 4⟩, false)
]

private theorem hm4Cover_2 :
    coneCovered125B m4Cover_2 (1, 0, 1) (2, 0, 1) (2, 1, 1) = true := by
  decide +kernel

private def m4Cover_3 : List (IntMat3 × Bool) := [
  (⟨-95, -60, 120, 54, -83, 66, 16, 68, 89⟩, false),
  (⟨-94, 18, 141, 51, -47, 111, 23, 94, 28⟩, false),
  (⟨-85, -24, 156, 60, -61, 84, 20, 88, 53⟩, false),
  (⟨-77, -24, 168, 12, 119, 42, 56, -28, 71⟩, false),
  (⟨-55, 132, 108, 30, -47, 132, 60, 56, -11⟩, false),
  (⟨-55, 156, 36, 30, -1, 144, 60, 48, -37⟩, false),
  (⟨-50, -30, 195, 15, 119, 39, 65, -26, 44⟩, false),
  (⟨-50, 90, 165, 45, -71, 99, 55, 66, -4⟩, false)
]

private theorem hm4Cover_3 :
    coneCovered125B m4Cover_3 (2, 1, 0) (2, 1, 1) (2, 0, 1) = true := by
  decide +kernel

private def m4Cover_4 : List (IntMat3 × Bool) := [
  (⟨-125, 0, 0, 0, 71, -126, 0, 84, 71⟩, false),
  (⟨-107, -24, -108, 12, 109, -72, -36, 48, 91⟩, false),
  (⟨-98, -54, -117, 27, 71, -117, -39, 78, 44⟩, false),
  (⟨-95, 84, 96, 30, 109, -54, 40, 12, 103⟩, true),
  (⟨-94, -102, 69, 9, 47, 141, -47, 74, -28⟩, false),
  (⟨-94, 18, -141, -51, 47, 111, 23, 94, -28⟩, false),
  (⟨-85, -24, -156, -60, 61, 84, 20, 88, -53⟩, false),
  (⟨-55, -60, 180, 78, 1, 72, -12, 96, 37⟩, false)
]

private theorem hm4Cover_4 :
    coneCovered125B m4Cover_4 (0, 1, 0) (0, 2, 1) (1, 2, 0) = true := by
  decide +kernel

private def m4Cover_5 : List (IntMat3 × Bool) := [
  (⟨-125, 0, 0, 0, 71, 126, 0, 84, -71⟩, false),
  (⟨-118, -54, -27, -27, 119, -3, -9, -2, 124⟩, false),
  (⟨-118, -54, 27, -27, 119, 3, 9, 2, 124⟩, false),
  (⟨-107, -24, -108, 12, 109, -72, -36, 48, 91⟩, false),
  (⟨-95, 60, 120, 42, 109, 18, 32, -36, 103⟩, true),
  (⟨-94, -102, -69, -9, -47, 141, -47, 74, 28⟩, false),
  (⟨-55, 132, 108, 30, -47, 132, 60, 56, -11⟩, true),
  (⟨-50, 150, 75, 57, -1, 117, 47, 54, -68⟩, true)
]

private theorem hm4Cover_5 :
    coneCovered125B m4Cover_5 (0, 1, 1) (1, 2, 1) (0, 2, 1) = true := by
  decide +kernel

private def m4Cover_6 : List (IntMat3 × Bool) := [
  (⟨-125, 0, 0, 0, 71, -126, 0, 84, 71⟩, false),
  (⟨-107, 24, 108, -12, 109, -72, 36, 48, 91⟩, false),
  (⟨-95, -60, 120, -54, 83, -66, 16, 68, 89⟩, false),
  (⟨-94, -18, -141, 51, 47, -111, -23, 94, 28⟩, false),
  (⟨-85, -72, 132, -60, 83, -48, 20, 64, 91⟩, false),
  (⟨-85, -24, -156, -60, 61, 84, 20, 88, -53⟩, false),
  (⟨-55, -60, 180, 78, 1, 72, -12, 96, 37⟩, false),
  (⟨-50, 30, 195, -45, 97, -57, 55, 62, 28⟩, false)
]

private theorem hm4Cover_6 :
    coneCovered125B m4Cover_6 (1, 1, 0) (1, 2, 0) (1, 2, 1) = true := by
  decide +kernel

private def m4Cover_7 : List (IntMat3 × Bool) := [
  (⟨-125, 0, 0, 0, 71, -126, 0, 84, 71⟩, false),
  (⟨-107, -24, -108, 12, 109, -72, -36, 48, 91⟩, false),
  (⟨-98, -54, -117, 27, 71, -117, -39, 78, 44⟩, false),
  (⟨-95, 84, 96, 30, 109, -54, 40, 12, 103⟩, true),
  (⟨-94, -18, 141, 51, 47, 111, -23, 94, -28⟩, false),
  (⟨-94, 18, -141, -51, 47, 111, 23, 94, -28⟩, false),
  (⟨-85, -24, -156, -60, 61, 84, 20, 88, -53⟩, false),
  (⟨-55, -60, 180, 78, 1, 72, -12, 96, 37⟩, false)
]

private theorem hm4Cover_7 :
    coneCovered125B m4Cover_7 (0, 2, 1) (1, 2, 1) (1, 2, 0) = true := by
  decide +kernel

private def m4Cover_8 : List (IntMat3 × Bool) := [
  (⟨-125, 0, 0, 0, -71, 126, 0, 84, 71⟩, false),
  (⟨-125, 0, 0, 0, 71, 126, 0, -84, 71⟩, false),
  (⟨-118, 54, -27, 27, 119, 3, -9, 2, 124⟩, false),
  (⟨-98, -54, 117, 27, 71, 117, 39, -78, 44⟩, true),
  (⟨-98, 54, 117, 27, -71, 117, 39, 78, 44⟩, true),
  (⟨-94, -18, 141, 51, 47, 111, 23, -94, 28⟩, true),
  (⟨-94, 18, 141, 51, -47, 111, 23, 94, 28⟩, true),
  (⟨-85, -120, -60, 36, -83, 96, -44, 32, 91⟩, false)
]

private theorem hm4Cover_8 :
    coneCovered125B m4Cover_8 (0, 0, 1) (1, 0, 2) (0, 1, 2) = true := by
  decide +kernel

private def m4Cover_9 : List (IntMat3 × Bool) := [
  (⟨-125, 0, 0, 0, -71, 126, 0, 84, 71⟩, false),
  (⟨-125, 0, 0, 0, 71, 126, 0, -84, 71⟩, false),
  (⟨-118, 54, -27, 27, 119, 3, -9, 2, 124⟩, false),
  (⟨-118, 54, 27, 27, 119, -3, 9, -2, 124⟩, false),
  (⟨-95, -108, -48, 30, -83, 102, -40, 44, 89⟩, false),
  (⟨-95, -108, 48, -30, 83, 102, 40, -44, 89⟩, false),
  (⟨-94, 102, 69, 9, -47, 141, 47, 74, 28⟩, false),
  (⟨-67, -144, -48, 72, -71, 18, -16, -12, 121⟩, false)
]

private theorem hm4Cover_9 :
    coneCovered125B m4Cover_9 (1, 0, 1) (1, 1, 2) (1, 0, 2) = true := by
  decide +kernel

private def m4Cover_10 : List (IntMat3 × Bool) := [
  (⟨-125, 0, 0, 0, -71, 126, 0, 84, 71⟩, false),
  (⟨-118, -54, -27, -27, 119, -3, -9, -2, 124⟩, false),
  (⟨-118, -54, 27, -27, 119, 3, 9, 2, 124⟩, false),
  (⟨-95, -108, -48, 30, -83, 102, -40, 44, 89⟩, false),
  (⟨-95, -108, 48, -30, 83, 102, 40, -44, 89⟩, false),
  (⟨-95, 60, 120, 54, 83, 66, 16, -68, 89⟩, true),
  (⟨-94, 18, 141, 51, -47, 111, 23, 94, 28⟩, true),
  (⟨-85, -120, -60, 36, -83, 96, -44, 32, 91⟩, false)
]

private theorem hm4Cover_10 :
    coneCovered125B m4Cover_10 (0, 1, 1) (0, 1, 2) (1, 1, 2) = true := by
  decide +kernel

private def m4Cover_11 : List (IntMat3 × Bool) := [
  (⟨-125, 0, 0, 0, -71, 126, 0, 84, 71⟩, false),
  (⟨-125, 0, 0, 0, 71, 126, 0, -84, 71⟩, false),
  (⟨-118, 54, -27, 27, 119, 3, -9, 2, 124⟩, false),
  (⟨-118, 54, 27, 27, 119, -3, 9, -2, 124⟩, false),
  (⟨-98, -54, 117, 27, 71, 117, 39, -78, 44⟩, true),
  (⟨-95, -108, -48, 30, -83, 102, -40, 44, 89⟩, false),
  (⟨-94, 18, 141, 51, -47, 111, 23, 94, 28⟩, true),
  (⟨-85, -120, -60, 36, -83, 96, -44, 32, 91⟩, false)
]

private theorem hm4Cover_11 :
    coneCovered125B m4Cover_11 (1, 0, 2) (1, 1, 2) (0, 1, 2) = true := by
  decide +kernel

private def m4Cover_12 : List (IntMat3 × Bool) := [
  (⟨-107, 24, 108, -12, 109, -72, 36, 48, 91⟩, false),
  (⟨-98, 54, -117, -27, 71, 117, 39, 78, -44⟩, false),
  (⟨-94, 18, 141, 51, -47, 111, 23, 94, 28⟩, false),
  (⟨-94, 102, -69, -9, 47, 141, 47, 74, -28⟩, false),
  (⟨-55, -60, 180, 66, 47, 84, -36, 88, 11⟩, false),
  (⟨-55, -60, 180, 78, 1, 72, -12, 96, 37⟩, false),
  (⟨-50, 30, -195, -15, 119, 39, 65, 26, -44⟩, false),
  (⟨-41, -108, 156, -6, 97, 96, 68, -16, 37⟩, false)
]

private theorem hm4Cover_12 :
    coneCovered125B m4Cover_12 (1, 1, 0) (1, 2, 1) (2, 1, 1) = true := by
  decide +kernel

private def m4Cover_13 : List (IntMat3 × Bool) := [
  (⟨-118, -54, -27, -27, 119, -3, -9, -2, 124⟩, false),
  (⟨-118, -54, 27, -27, 119, 3, 9, 2, 124⟩, false),
  (⟨-95, -84, 96, -30, 109, 54, 40, -12, 103⟩, false),
  (⟨-95, 60, -120, 54, 83, -66, -16, 68, 89⟩, false),
  (⟨-95, 60, 120, 42, 109, 18, 32, -36, 103⟩, true),
  (⟨-95, 60, 120, 54, 83, 66, 16, -68, 89⟩, true),
  (⟨-85, 24, 156, 60, 61, 84, -20, 88, -53⟩, true),
  (⟨-55, 60, 180, 66, -47, 84, 36, 88, -11⟩, true)
]

private theorem hm4Cover_13 :
    coneCovered125B m4Cover_13 (0, 1, 1) (1, 1, 2) (1, 2, 1) = true := by
  decide +kernel

private def m4Cover_14 : List (IntMat3 × Bool) := [
  (⟨-125, 0, 0, 0, -71, 126, 0, 84, 71⟩, false),
  (⟨-118, 54, -27, 27, 119, 3, -9, 2, 124⟩, false),
  (⟨-118, 54, 27, 27, 119, -3, 9, -2, 124⟩, false),
  (⟨-95, -108, 48, -30, 83, 102, 40, -44, 89⟩, false),
  (⟨-95, -60, 120, 54, -83, 66, 16, 68, 89⟩, false),
  (⟨-94, 102, 69, 9, -47, 141, 47, 74, 28⟩, false),
  (⟨-55, 156, -36, -30, 1, 144, 60, 48, 37⟩, false),
  (⟨-50, 150, -75, 81, 47, -21, -1, 38, 116⟩, false)
]

private theorem hm4Cover_14 :
    coneCovered125B m4Cover_14 (1, 0, 1) (2, 1, 1) (1, 1, 2) = true := by
  decide +kernel

private def m4Cover_15 : List (IntMat3 × Bool) := [
  (⟨-118, -54, 27, -27, 119, 3, 9, 2, 124⟩, false),
  (⟨-118, 54, -27, 27, 119, 3, -9, 2, 124⟩, false),
  (⟨-107, -24, 108, 12, 109, 72, 36, -48, 91⟩, false),
  (⟨-95, 60, -120, 54, 83, -66, -16, 68, 89⟩, false),
  (⟨-94, 102, 69, 9, -47, 141, 47, 74, 28⟩, false),
  (⟨-50, 150, -75, 81, 47, -21, -1, 38, 116⟩, false),
  (⟨-26, 78, 189, 51, 97, -39, 57, -46, 52⟩, true),
  (⟨26, 78, -189, -51, 97, 39, 57, 46, 52⟩, false)
]

private theorem hm4Cover_15 :
    coneCovered125B m4Cover_15 (1, 2, 1) (1, 1, 2) (2, 1, 1) = true := by
  decide +kernel


private lemma exists_of_cone_covered125 {k : ℕ} {mats : List (IntMat3 × Bool)}
    {r1 r2 r3 : ℤ × ℤ × ℤ} {U W V : ℤ}
    (hcov : coneCovered125B mats r1 r2 r3 = true)
    (hin : InCone r1 r2 r3 (U, W, V))
    (hM0 : U ^ 2 + 2 * W ^ 2 + 3 * V ^ 2 = 6 * (k : ℤ) + 3)
    (hnr : ¬ ((3 : ℤ) ∣ U ∧ (3 : ℤ) ∣ W)) :
    ∃ x y w : ℕ, polygonalNumber 5 x + polygonalNumber 6 y + polygonalNumber 8 w =
      15625 * k + 7812 := by
  simp only [coneCovered125B, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hcov
  have hmem := mem_clsEff568_of_seed (by omega : (U ^ 2 + 2 * W ^ 2 + 3 * V ^ 2) % 6 = 3) hnr
  obtain ⟨⟨R, sy⟩, hRmem, hhit⟩ := hcov.2 _ hmem
  have hprops := hcov.1 (R, sy) hRmem
  obtain ⟨⟨⟨hsim, hr1⟩, hr2⟩, hr3⟩ := hprops
  have ⟨hU3V, hUV, hWp⟩ := nonneg_of_inCone_rays hr1 hr2 hr3 hin
  have ⟨hdX, hdY, hdW⟩ := target_dvd_of_hit hsim hhit
  have hnorm : (R.s U W V) ^ 2 + 2 * (R.t U W V) ^ 2 + 3 * (R.u U W V) ^ 2 =
      6 * ((15625 * k + 7812 : ℕ) : ℤ) + 3 := by
    rw [sim125_norm hsim U W V, hM0]
    push_cast; ring
  exact subtriple_5_6_8_of_cone hnorm hU3V hUV hWp hdX hdY hdW

/-- **Phase 10 Positive-Density Progression for `(p₅, p₆, p₈)`**:
`∀ k : ℕ, ∃ x y w : ℕ, p₅(x) + p₆(y) + p₈(w) = 15625 * k + 7812`. -/
theorem subtriple_5_6_8_pos_density_125 (k : ℕ) :
    ∃ x y w : ℕ, polygonalNumber 5 x + polygonalNumber 6 y + polygonalNumber 8 w =
      15625 * k + 7812 := by
  obtain ⟨U0, W0, V0, hM0, hnr0⟩ := RegularForm123.regular_1_2_3_of_three_mul_odd (2 * k + 1) (by omega)
  let U : ℤ := |U0|
  let W : ℤ := |W0|
  let V : ℤ := |V0|
  have hU : 0 ≤ U := abs_nonneg U0
  have hW : 0 ≤ W := abs_nonneg W0
  have hV : 0 ≤ V := abs_nonneg V0
  have hM : U ^ 2 + 2 * W ^ 2 + 3 * V ^ 2 = 6 * (k : ℤ) + 3 := by
    simp only [U, W, V, sq_abs]
    push_cast at hM0
    linarith
  have hnr : ¬ ((3 : ℤ) ∣ U ∧ (3 : ℤ) ∣ W) := by
    intro ⟨h3u, h3w⟩
    refine hnr0 ⟨?_, ?_⟩
    · dsimp only [U] at h3u
      rcases abs_choice U0 with h | h <;> rw [h] at h3u
      · exact h3u
      · exact dvd_neg.mp h3u
    · dsimp only [W] at h3w
      rcases abs_choice W0 with h | h <;> rw [h] at h3w
      · exact h3w
      · exact dvd_neg.mp h3w
  have hOct : InCone (1, 0, 0) (0, 1, 0) (0, 0, 1) (U, W, V) :=
    ⟨U, W, V, hU, hW, hV, 1, by norm_num, by ring, by ring, by ring⟩
  rcases inCone_subdiv4 hOct with hb0 | hb1 | hb2 | hb3
  · rcases inCone_subdiv4 hb0 with hc0 | hc1 | hc2 | hc3
    · exact exists_of_cone_covered125 hm4Cover_0 hc0 hM hnr
    · exact exists_of_cone_covered125 hm4Cover_1 hc1 hM hnr
    · exact exists_of_cone_covered125 hm4Cover_2 hc2 hM hnr
    · exact exists_of_cone_covered125 hm4Cover_3 hc3 hM hnr
  · rcases inCone_subdiv4 hb1 with hc0 | hc1 | hc2 | hc3
    · exact exists_of_cone_covered125 hm4Cover_4 hc0 hM hnr
    · exact exists_of_cone_covered125 hm4Cover_5 hc1 hM hnr
    · exact exists_of_cone_covered125 hm4Cover_6 hc2 hM hnr
    · exact exists_of_cone_covered125 hm4Cover_7 hc3 hM hnr
  · rcases inCone_subdiv4 hb2 with hc0 | hc1 | hc2 | hc3
    · exact exists_of_cone_covered125 hm4Cover_8 hc0 hM hnr
    · exact exists_of_cone_covered125 hm4Cover_9 hc1 hM hnr
    · exact exists_of_cone_covered125 hm4Cover_10 hc2 hM hnr
    · exact exists_of_cone_covered125 hm4Cover_11 hc3 hM hnr
  · rcases inCone_subdiv4 hb3 with hc0 | hc1 | hc2 | hc3
    · exact exists_of_cone_covered125 hm4Cover_12 hc0 hM hnr
    · exact exists_of_cone_covered125 hm4Cover_13 hc1 hM hnr
    · exact exists_of_cone_covered125 hm4Cover_14 hc2 hM hnr
    · exact exists_of_cone_covered125 hm4Cover_15 hc3 hM hnr

/-! ### Part 3: Elementary 5-adic Hensel Bijection for `p₇(z)` mod `5⁶ = 15,625` -/

private lemma two_mul_poly7_int (z : ℕ) :
    2 * (polygonalNumber 7 z : ℤ) = 5 * (z : ℤ) ^ 2 - 3 * (z : ℤ) := by
  have h := two_mul_poly_int_10 7 z (by norm_num)
  norm_num at h
  linarith

/-- For every `j ≥ 1`, `p₇(z) = z(5z - 3)/2` is surjective onto `ℤ / 5^j ℤ`. -/
theorem poly7_surj_mod_five_pow (j : ℕ) (hj : 1 ≤ j) (r : ℕ) :
    ∃ z < 5 ^ j, polygonalNumber 7 z % 5 ^ j = r % 5 ^ j := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨r % 5, by omega, ?_⟩
    have hz := two_mul_poly7_int (r % 5)
    have hmod5 : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
    rcases hmod5 with h | h | h | h | h <;> rw [h] at hz ⊢ <;> omega
  | succ k hk ih =>
    obtain ⟨z0, hz0_lt, hz0_eq⟩ := ih
    have h2 : ((r : ℤ) - (polygonalNumber 7 z0 : ℤ)) % ((5 : ℤ) ^ k) = 0 := by
      have hm : ((polygonalNumber 7 z0 : ℤ) % ((5 : ℤ) ^ k)) = ((r : ℤ) % ((5 : ℤ) ^ k)) := by
        exact_mod_cast hz0_eq
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm.symm
    obtain ⟨q, hq⟩ : (5 ^ k : ℤ) ∣ (r : ℤ) - (polygonalNumber 7 z0 : ℤ) :=
      Int.dvd_of_emod_eq_zero h2
    let t : ℕ := (q % 5).toNat
    have ht_lt : t < 5 := by dsimp [t]; omega
    let z : ℕ := z0 + 5 ^ k * t
    refine ⟨z, ?_, ?_⟩
    · dsimp [z]
      have : 5 ^ (k + 1) = 5 ^ k * 5 := by rw [pow_succ]
      nlinarith
    · have hz_int := two_mul_poly7_int z
      have hz0_int := two_mul_poly7_int z0
      have hstep : 2 * ((polygonalNumber 7 z : ℤ) - (polygonalNumber 7 z0 : ℤ)) =
          5 ^ k * (t : ℤ) * (10 * (z0 : ℤ) + 5 * (5 ^ k : ℤ) * (t : ℤ) - 3) := by
        have hzz : (z : ℤ) = (z0 : ℤ) + (5 ^ k : ℤ) * (t : ℤ) := by push_cast [z]; ring
        linarith [hz_int, hz0_int, show (z : ℤ) ^ 2 = (z0 : ℤ) ^ 2 + 2 * (z0 : ℤ) * (5 ^ k : ℤ) * (t : ℤ) + (5 ^ k : ℤ) ^ 2 * (t : ℤ) ^ 2 by rw [hzz]; ring]
      have hlin : (5 ^ (k + 1) : ℤ) ∣ 2 * ((polygonalNumber 7 z : ℤ) - (r : ℤ)) := by
        have hrewrite : 2 * ((polygonalNumber 7 z : ℤ) - (r : ℤ)) =
            (5 ^ k : ℤ) * ((t : ℤ) * (10 * (z0 : ℤ) + 5 * (5 ^ k : ℤ) * (t : ℤ) - 3) - 2 * q) := by
          linarith [hstep, hq]
        rw [hrewrite, pow_succ]
        refine mul_dvd_mul_left (5 ^ k : ℤ) ?_
        have h5_dvd : (5 : ℤ) ∣ (5 ^ k : ℤ) := by
          have : 5 ^ 1 ∣ 5 ^ k := Nat.pow_dvd_pow 5 hk
          simpa using (show ((5 : ℕ) : ℤ) ∣ ((5 ^ k : ℕ) : ℤ) by exact_mod_cast this)
        have htm : (t : ℤ) % 5 = q % 5 := by
          dsimp [t]; omega
        obtain ⟨s, hs⟩ := h5_dvd
        have hterm : ((t : ℤ) * (10 * (z0 : ℤ) + 5 * (5 ^ k : ℤ) * (t : ℤ) - 3) - 2 * q) % 5 = 0 := by
          rw [hs]
          have : (t : ℤ) * (10 * (z0 : ℤ) + 5 * (5 * s) * (t : ℤ) - 3) - 2 * q =
              5 * ((t : ℤ) * (2 * (z0 : ℤ) + 5 * s * (t : ℤ))) + (-3 * (t : ℤ) - 2 * q) := by ring
          rw [this]; omega
        exact Int.dvd_of_emod_eq_zero hterm
      have hdvd_diff : (5 ^ (k + 1) : ℤ) ∣ (polygonalNumber 7 z : ℤ) - (r : ℤ) := by
        have hcop : IsCoprime (5 ^ (k + 1) : ℤ) 2 := by
          have : Nat.Coprime (5 ^ (k + 1)) 2 := (by decide : Nat.Coprime 5 2).pow_left (k + 1)
          exact Nat.isCoprime_iff_coprime.mpr this
        exact hcop.dvd_of_dvd_mul_left hlin
      have hz_eq : ((polygonalNumber 7 z : ℤ) % (5 ^ (k + 1) : ℤ)) = ((r : ℤ) % (5 ^ (k + 1) : ℤ)) := by
        obtain ⟨u, hu⟩ := hdvd_diff
        have hsum : (polygonalNumber 7 z : ℤ) = (r : ℤ) + (5 ^ (k + 1) : ℤ) * u := by linarith
        rw [hsum]; simp
      exact_mod_cast hz_eq

/-- Surjectivity of `p₇(z)` modulo `5⁶ = 15,625`. -/
theorem poly7_surj_mod_15625 (r : ℕ) :
    ∃ z < 15625, polygonalNumber 7 z % 15625 = r % 15625 := by
  simpa using poly7_surj_mod_five_pow 6 (by norm_num) r

/-! ### Part 4: Bootstrap `[0 .. 610,257,816]` & Headline Theorems -/

private lemma conjecture2At4_of_four (x y z w n : ℕ)
    (h : polygonalNumber 5 x + polygonalNumber 6 y + polygonalNumber 7 z + polygonalNumber 8 w = n) :
    Conjecture2At 4 n := by
  refine ⟨![x, y, z, w], ?_⟩
  simp only [Fin.sum_univ_four]
  simpa using h.symm

private lemma threeVar568_of_raw {n : ℕ}
    (h : ∃ x y w : Nat, (3 * x * x - x) / 2 + (2 * y * y - y) + (3 * w * w - 2 * w) = n) :
    ∃ x y w : ℕ, polygonalNumber 5 x + polygonalNumber 6 y + polygonalNumber 8 w = n := by
  obtain ⟨x, y, w, heq⟩ := h
  refine ⟨x, y, w, ?_⟩
  have h5 : polygonalNumber 5 x = (3 * x * x - x) / 2 := by
    have hz : 2 * (polygonalNumber 5 x : ℤ) = 3 * (x : ℤ) ^ 2 + (x : ℤ) - 2 * (x : ℤ) := by
      have := two_mul_poly_int_10 5 x (by norm_num); norm_num at this; linarith
    rcases x with _ | x'
    · simp [polygonalNumber]
    · have hle : x' + 1 ≤ 3 * (x' + 1) * (x' + 1) := by nlinarith
      have heq_n : 2 * polygonalNumber 5 (x' + 1) = 3 * (x' + 1) * (x' + 1) - (x' + 1) := by
        zify [hle]; push_cast at hz; ring_nf at hz ⊢; linarith
      omega
  have h6 : polygonalNumber 6 y = 2 * y * y - y := by
    have hz : 2 * (polygonalNumber 6 y : ℤ) = 4 * (y : ℤ) ^ 2 - 2 * (y : ℤ) := by
      have := two_mul_poly_int_10 6 y (by norm_num); norm_num at this; linarith
    rcases y with _ | y'
    · simp [polygonalNumber]
    · have hle : y' + 1 ≤ 2 * (y' + 1) * (y' + 1) := by nlinarith
      zify [hle]; push_cast at hz; ring_nf at hz ⊢; linarith
  have h8 : polygonalNumber 8 w = 3 * w * w - 2 * w := by
    have hz : 2 * (polygonalNumber 8 w : ℤ) = 6 * (w : ℤ) ^ 2 - 4 * (w : ℤ) := by
      have := two_mul_poly_int_10 8 w (by norm_num); norm_num at this; linarith
    rcases w with _ | w'
    · simp [polygonalNumber]
    · have hle : 2 * (w' + 1) ≤ 3 * (w' + 1) * (w' + 1) := by nlinarith
      zify [hle]; push_cast at hz; ring_nf at hz ⊢; linarith
  rw [h5, h6, h8]; exact heq

private lemma m4_3var_1118_79239 (n : ℕ) (hlo : 1118 ≤ n) (hhi : n ≤ 79239) :
    ∃ x y w : ℕ, polygonalNumber 5 x + polygonalNumber 6 y + polygonalNumber 8 w = n := by
  by_cases h1 : n ≤ 20117
  · exact threeVar568_of_raw (m4_base_s1 n hlo h1)
  · by_cases h2 : n ≤ 40117
    · exact threeVar568_of_raw (m4_base_s2 n (by omega) h2)
    · by_cases h3 : n ≤ 60117
      · exact threeVar568_of_raw (m4_base_s3 n (by omega) h3)
      · exact threeVar568_of_raw (m4_base_s4 n (by omega) hhi)

private lemma poly7_step_cover (n : ℕ) (hlo : 1118 ≤ n) (hhi : n ≤ 610257816) :
    ∃ z x y w : ℕ,
      polygonalNumber 5 x + polygonalNumber 6 y + polygonalNumber 7 z + polygonalNumber 8 w = n := by
  let z : ℕ := Nat.findGreatest (fun t => polygonalNumber 7 t + 1118 ≤ n) 15624
  have hz_le : z ≤ 15624 := Nat.findGreatest_le 15624
  have hz_ok : polygonalNumber 7 z + 1118 ≤ n := by
    refine Nat.findGreatest_spec (P := fun t => polygonalNumber 7 t + 1118 ≤ n)
      (m := 0) (Nat.zero_le 15624) ?_
    simpa [polygonalNumber] using hlo
  have hdiff_le : n - polygonalNumber 7 z ≤ 79239 := by
    by_cases hmax : z = 15624
    · have hp : polygonalNumber 7 15624 = 610250004 := by norm_num [polygonalNumber]
      rw [hmax, hp] at hz_ok ⊢; omega
    · have hnot : ¬ (polygonalNumber 7 (z + 1) + 1118 ≤ n) :=
        Nat.findGreatest_is_greatest (P := fun t => polygonalNumber 7 t + 1118 ≤ n)
          (k := z + 1) (lt_add_one z) (by omega)
      have hstep : polygonalNumber 7 (z + 1) = polygonalNumber 7 z + (5 * z + 1) := by
        have h1 := two_mul_poly_int_10 7 z (by norm_num)
        have h2 := two_mul_poly_int_10 7 (z + 1) (by norm_num)
        norm_num at h1 h2
        have hz_eq : (polygonalNumber 7 (z + 1) : ℤ) = (polygonalNumber 7 z : ℤ) + (5 * (z : ℤ) + 1) := by
          linarith
        exact_mod_cast hz_eq
      omega
  obtain ⟨x, y, w, hxw⟩ := m4_3var_1118_79239 (n - polygonalNumber 7 z) (by omega) hdiff_le
  exact ⟨z, x, y, w, by omega⟩

/-- **Complete Resolution of Sun's Conjecture 2 at `m = 4`**:
Every natural number `n : ℕ` is representable as `p₅(x) + p₆(y) + p₇(z) + p₈(w)`. -/
theorem conjecture2_m4_all_nat (n : ℕ) : Conjecture2At 4 n := by
  by_cases hsmall : n ≤ 1117
  · by_cases he : n = 4 ∨ n = 25 ∨ n = 82 ∨ n = 95 ∨ n = 130 ∨ n = 164 ∨ n = 206 ∨ n = 1117
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact conjecture2At4_of_four 1 1 1 1 4 (by norm_num [polygonalNumber])
      · exact conjecture2At4_of_four 4 1 1 1 25 (by norm_num [polygonalNumber])
      · exact conjecture2At4_of_four 5 5 1 1 82 (by norm_num [polygonalNumber])
      · exact conjecture2At4_of_four 8 1 1 1 95 (by norm_num [polygonalNumber])
      · exact conjecture2At4_of_four 1 8 1 2 130 (by norm_num [polygonalNumber])
      · exact conjecture2At4_of_four 9 5 1 1 164 (by norm_num [polygonalNumber])
      · exact conjecture2At4_of_four 11 4 1 1 206 (by norm_num [polygonalNumber])
      · exact conjecture2At4_of_four 25 10 1 1 1117 (by norm_num [polygonalNumber])
    · push Not at he
      obtain ⟨x, y, w, hxw⟩ := threeVar568_of_raw (m4_base_small n hsmall he)
      exact conjecture2At4_of_four x y 0 w n (by simpa [polygonalNumber] using hxw)
  · by_cases hbig : 610257816 ≤ n
    · let r : ℕ := (n + 15625 - 7812) % 15625
      obtain ⟨z, hz_lt, hz_mod⟩ := poly7_surj_mod_15625 r
      have hp7_le : polygonalNumber 7 z ≤ polygonalNumber 7 15624 := by
        have h1 := two_mul_poly_int_10 7 z (by norm_num)
        have h2 := two_mul_poly_int_10 7 15624 (by norm_num)
        norm_num at h1 h2
        have hz_le : z ≤ 15624 := by omega
        have hle_z : (polygonalNumber 7 z : ℤ) ≤ (polygonalNumber 7 15624 : ℤ) := by
          rcases Nat.eq_zero_or_pos z with rfl | hpos
          · simp [polygonalNumber]
          · nlinarith
        exact_mod_cast hle_z
      have hp7_max : polygonalNumber 7 15624 = 610250004 := by norm_num [polygonalNumber]
      have hsub_ge : 7812 ≤ n - polygonalNumber 7 z := by omega
      have hdiv : 15625 ∣ (n - polygonalNumber 7 z - 7812) := by
        have : (n - polygonalNumber 7 z - 7812) % 15625 = 0 := by
          dsimp [r] at hz_mod; omega
        exact Nat.dvd_of_mod_eq_zero this
      obtain ⟨k, hk⟩ := hdiv
      have heq_rem : n - polygonalNumber 7 z = 15625 * k + 7812 := by omega
      obtain ⟨x, y, w, hxw⟩ := subtriple_5_6_8_pos_density_125 k
      exact conjecture2At4_of_four x y z w n (by omega)
    · obtain ⟨z, x, y, w, h⟩ := poly7_step_cover n (by omega) (by omega)
      exact conjecture2At4_of_four x y z w n h

/-- **Phase 10 Headline Theorem — Sun's Conjecture 2 for ALL `m ≥ 4` and ALL `n : ℕ`**:
Uniting `conjecture2_m4_all_nat` with Phase 9B's `conjecture2_all_m_ge_5`. -/
theorem conjecture2_all_m_ge_4 (m n : ℕ) (hm : 4 ≤ m) : Conjecture2At m n := by
  by_cases h4 : m = 4
  · subst h4; exact conjecture2_m4_all_nat n
  · exact conjecture2_all_m_ge_5 m n (by omega)

/-- **Phase 10 Equivalence Theorem — Unrestricted Conjecture 2 ↔ Conjecture 1**:
Because every order `m ≥ 4` is unconditionally resolved for all `n : ℕ`,
Sun's Conjecture 2 holds in full if and only if Conjecture 1 holds for all `n : ℕ`. -/
theorem conjecture2_iff_conjecture1 :
    (∀ m > 2, ∀ n : ℕ, Conjecture2At m n) ↔ (∀ n : ℕ, 0 < a n) := by
  constructor
  · intro h n
    obtain ⟨x, hx⟩ := h 3 (by norm_num) n
    have h4 : Conjecture4At 3 n := ⟨x 0, x 1, x 2, 0, by omega, by
      simp only [Fin.sum_univ_three] at hx
      simpa using hx⟩
    exact conjecture1_of_conjecture4At_three n h4
  · intro h m hm n
    by_cases h3 : m = 3
    · subst h3
      have hpos : 0 < a n := h n
      unfold a at hpos
      dsimp only at hpos
      obtain ⟨x, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      obtain ⟨y, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      obtain ⟨z, _, h3z⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      have heq : x ^ 2 + pentagonal y + hexagonal z = n := by
        by_contra hne
        rw [ite_eq_right hne] at h3z
        exact h3z rfl
      refine ⟨![x, y, z], ?_⟩
      simp only [Fin.sum_univ_three]
      have hsq : polygonalNumber 4 x = x ^ 2 := by
        have hz := two_mul_poly_int_10 4 x (by norm_num)
        norm_num at hz
        have hqz : (polygonalNumber 4 x : ℤ) = (x : ℤ) ^ 2 := by linarith
        exact_mod_cast hqz
      change n = polygonalNumber 4 x + pentagonal y + hexagonal z
      rw [hsq]; exact heq.symm
    · exact conjecture2_all_m_ge_4 m n (by omega)

end OeisA160324
