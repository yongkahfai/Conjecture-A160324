module

public import RegularForm123

/-!
# Regularity of `U² + 2W² + 3V²` on All Odd Multiples of 3 (Non-Radical)

Extends `RegularForm123` (leaving `proofs/RegularForm123.lean` untouched) to prove:

    theorem regular_1_2_3_of_three_mul_odd (m0 : ℕ) (hm0 : m0 % 2 = 1) :
        ∃ U W V : ℤ, U ^ 2 + 2 * W ^ 2 + 3 * V ^ 2 = (3 * m0 : ℤ) ∧
          ¬ ((3 : ℤ) ∣ U ∧ (3 : ℤ) ∣ W)

using a unified CRT modulo `24 * m0` (zero `m0 % 3` case split!), pure-integer
positive-definiteness of `G = !![3*m0, 0, 1; 0, 3*p, b; 1, b, c]` (`det G = 6`),
and `RegularForm123.genus_1_2_3_represents_diag` reused verbatim.
-/

@[expose] public section

namespace RegularForm123

open scoped Matrix

private lemma mul_adj_eq_one_of_unimod' (P : Matrix (Fin 3) (Fin 3) ℤ) (hdet : P.det.natAbs = 1) :
    P * (P.det • P.adjugate) = 1 ∧ (P.det • P.adjugate) * P = 1 := by
  have hsq : P.det * P.det = 1 := by
    rcases Int.natAbs_eq P.det with h | h <;> rw [hdet] at h <;> simp [h]
  constructor
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]

private lemma quad_cong_vec' (G P : Matrix (Fin 3) (Fin 3) ℤ) (w : Fin 3 → ℤ) :
    w ⬝ᵥ (Pᵀ * G * P).mulVec w = (P.mulVec w) ⬝ᵥ G.mulVec (P.mulVec w) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private lemma exists_prime_ankeny_123_3m0 (m0 : ℕ) (hm0 : m0 % 2 = 1) (hge : 3 ≤ m0) :
    ∃ p : ℕ, Nat.Prime p ∧ 24 * m0 < p ∧
      p % 8 = (if m0 % 8 = 1 ∨ m0 % 8 = 3 then 1 else 5) ∧
      p % (3 * m0) = 3 * m0 - 2 := by
  let r8 : ℕ := if m0 % 8 = 1 ∨ m0 % 8 = 3 then 1 else 5
  have hr8_lt : r8 < 8 := by dsimp [r8]; split_ifs <;> omega
  have hr8_odd : r8 % 2 = 1 := by dsimp [r8]; split_ifs <;> omega
  have hcop : Nat.Coprime 8 (3 * m0) := by
    have h2 : Nat.Coprime 2 (3 * m0) := by
      rw [Nat.Coprime, Nat.gcd_rec 2 (3 * m0)]
      have : (3 * m0) % 2 = 1 := by omega
      rw [this]; decide
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2.pow_left 3
  let crt := Nat.chineseRemainder hcop r8 (3 * m0 - 2)
  let r := crt.val
  have hr_8 : r % 8 = r8 := by
    have := crt.property.1
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr8_lt] at this
    exact this
  have hr_3m0 : r % (3 * m0) = 3 * m0 - 2 := by
    have := crt.property.2
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 3 * m0 - 2 < 3 * m0)] at this
    exact this
  let N := 24 * m0
  have hN_ne : N ≠ 0 := by omega
  have hcop_rN : Nat.Coprime r N := by
    rw [show N = 8 * (3 * m0) by ring]
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 8 r, hr_8]
      dsimp [r8]; split_ifs <;> decide
    · have hgcd : Nat.gcd r (3 * m0) = Nat.gcd (3 * m0 - 2) (3 * m0) := by
        rw [Nat.gcd_comm r (3 * m0), Nat.gcd_rec (3 * m0) r, hr_3m0]
      rw [Nat.Coprime, hgcd]
      have hsub : 3 * m0 = 2 + (3 * m0 - 2) := by omega
      have h1 : Nat.gcd (3 * m0 - 2) (3 * m0) = Nat.gcd (3 * m0 - 2) 2 := by
        calc Nat.gcd (3 * m0 - 2) (3 * m0)
            = Nat.gcd (3 * m0 - 2) (2 + (3 * m0 - 2)) := by rw [← hsub]
          _ = Nat.gcd (3 * m0 - 2) 2 := Nat.gcd_add_self_right (3 * m0 - 2) 2
      rw [h1, Nat.gcd_comm, Nat.gcd_rec 2 (3 * m0 - 2)]
      have : (3 * m0 - 2) % 2 = 1 := by omega
      rw [this]; decide
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (24 * m0) hN_ne hcop_rN
  have hp_8 : p % 8 = r8 := by
    calc p % 8 = r % 8 := hp_mod.of_dvd ⟨3 * m0, by ring⟩
      _ = r8 := hr_8
  have hp_3m0 : p % (3 * m0) = 3 * m0 - 2 := by
    calc p % (3 * m0) = r % (3 * m0) := hp_mod.of_dvd ⟨8, by ring⟩
      _ = 3 * m0 - 2 := hr_3m0
  exact ⟨p, hp_prime, hp_gt, hp_8, hp_3m0⟩

/-- **Non-Radical Regularity Theorem for `U² + 2W² + 3V²` on All Odd Multiples of 3**:
For every odd natural number `m0`, `3 * m0` is represented as `U² + 2W² + 3V²` over `ℤ`
with `(U, W) ≢ (0, 0) (mod 3)`. -/
theorem regular_1_2_3_of_three_mul_odd (m0 : ℕ) (hm0 : m0 % 2 = 1) :
    ∃ U W V : ℤ, U ^ 2 + 2 * W ^ 2 + 3 * V ^ 2 = (3 * m0 : ℤ) ∧
      ¬ ((3 : ℤ) ∣ U ∧ (3 : ℤ) ∣ W) := by
  by_cases h1 : m0 = 1
  · subst h1
    exact ⟨1, 1, 0, by norm_num, by omega⟩
  have hge : 3 ≤ m0 := by omega
  obtain ⟨p, hp_prime, hp_gt, hp_8, hp_3m0⟩ := exists_prime_ankeny_123_3m0 m0 hm0 hge
  have hm0_pos : 0 < m0 := by omega
  have hm0_odd : Odd m0 := Nat.odd_iff.mpr hm0
  have hp_odd : Odd p := Nat.odd_iff.mpr (by split_ifs at hp_8 <;> omega)
  have hp_mod4 : p % 4 = 1 := by split_ifs at hp_8 <;> omega
  have h3m0_nat : 3 * m0 ∣ p + 2 := by
    have hdiv := Nat.div_add_mod p (3 * m0)
    rw [hp_3m0] at hdiv
    refine ⟨p / (3 * m0) + 1, ?_⟩
    have : 3 * m0 * (p / (3 * m0) + 1) = 3 * m0 * (p / (3 * m0)) + 3 * m0 := by ring
    omega
  have hm0_dvd_p2 : (m0 : ℤ) ∣ (p : ℤ) + 2 := by
    exact_mod_cast (dvd_of_mul_left_dvd h3m0_nat)
  have h3m0_dvd_p2 : (3 * (m0 : ℤ)) ∣ (p : ℤ) + 2 := by
    exact_mod_cast h3m0_nat
  have hp_mod3 : p % 3 = 1 := by
    have h3 : 3 ∣ p + 2 := dvd_of_mul_right_dvd h3m0_nat
    omega
  -- Compute Jacobi symbol J(-2 * m0, p) = 1
  have hJ_m0_p : jacobiSym (m0 : ℤ) p = jacobiSym (-2 : ℤ) m0 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm0_odd hp_mod4]
    have hp_eq : (p : ℤ) ≡ -2 [ZMOD (m0 : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨t, ht⟩ := hm0_dvd_p2
      exact ⟨-t, by linarith⟩
    exact jacobiSym.mod_left' hp_eq
  have hJ_neg2_p : jacobiSym (-2 : ℤ) p = jacobiSym (-2 : ℤ) m0 := by
    have hsplit : (-2 : ℤ) = (-1) * 2 := by norm_num
    rw [hsplit, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hp_odd, jacobiSym.at_two hp_odd,
      jacobiSym.at_neg_one hm0_odd, jacobiSym.at_two hm0_odd,
      ZMod.χ₄_nat_mod_four p, ZMod.χ₈_nat_mod_eight p,
      ZMod.χ₄_nat_mod_four m0, ZMod.χ₈_nat_mod_eight m0,
      hp_mod4, hp_8]
    have hm0_cases : m0 % 8 = 1 ∨ m0 % 8 = 3 ∨ m0 % 8 = 5 ∨ m0 % 8 = 7 := by omega
    rcases hm0_cases with h | h | h | h
    · have h4 : m0 % 4 = 1 := by omega
      rw [h, h4]; decide
    · have h4 : m0 % 4 = 3 := by omega
      rw [h, h4]; decide
    · have h4 : m0 % 4 = 1 := by omega
      rw [h, h4]; decide
    · have h4 : m0 % 4 = 3 := by omega
      rw [h, h4]; decide
  have hJ_prod : jacobiSym (-2 * (m0 : ℤ)) p = 1 := by
    rw [jacobiSym.mul_left, hJ_neg2_p, hJ_m0_p]
    have hm0_cases : m0 % 8 = 1 ∨ m0 % 8 = 3 ∨ m0 % 8 = 5 ∨ m0 % 8 = 7 := by omega
    have hsplit : (-2 : ℤ) = (-1) * 2 := by norm_num
    rw [hsplit, jacobiSym.mul_left,
      jacobiSym.at_neg_one hm0_odd, jacobiSym.at_two hm0_odd,
      ZMod.χ₄_nat_mod_four m0, ZMod.χ₈_nat_mod_eight m0]
    rcases hm0_cases with h | h | h | h
    · have h4 : m0 % 4 = 1 := by omega
      rw [h, h4]; decide
    · have h4 : m0 % 4 = 3 := by omega
      rw [h, h4]; decide
    · have h4 : m0 % 4 = 1 := by omega
      rw [h, h4]; decide
    · have h4 : m0 % 4 = 3 := by omega
      rw [h, h4]; decide
  -- Extract b0 : ℤ with p ∣ m0 * b0^2 + 2
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hm0_ne0 : (m0 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ m0 := (ZMod.natCast_eq_zero_iff m0 p).mp h0
    have := Nat.le_of_dvd hm0_pos hd
    omega
  have hneg2m0_ne0 : ((-2 * (m0 : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hm : (-2 : ZMod p) * (m0 : ZMod p) = 0 := by simpa using h0
    rcases mul_eq_zero.mp hm with h_1 | h_2
    · exact h2_ne0 (neg_eq_zero.mp h_1)
    · exact hm0_ne0 h_2
  have hsq : IsSquare ((-2 * (m0 : ℤ) : ℤ) : ZMod p) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hJ_prod
    exact (legendreSym.eq_one_iff p hneg2m0_ne0).mp hJ_prod
  obtain ⟨r0, hr0⟩ := hsq
  let bz : ZMod p := r0 * (m0 : ZMod p)⁻¹
  have hbz : (m0 : ZMod p) * bz ^ 2 + (2 : ZMod p) = 0 := by
    have hr2 : r0 * r0 = (-2 : ZMod p) * (m0 : ZMod p) := by simpa using hr0.symm
    have hcalc : (m0 : ZMod p) * bz ^ 2 = -2 := by
      dsimp only [bz]
      calc (m0 : ZMod p) * (r0 * (m0 : ZMod p)⁻¹) ^ 2
          = (m0 : ZMod p) * (r0 * r0) * ((m0 : ZMod p)⁻¹ * (m0 : ZMod p)⁻¹) := by ring
        _ = (-2 : ZMod p) * ((m0 : ZMod p) * (m0 : ZMod p)⁻¹) *
              ((m0 : ZMod p) * (m0 : ZMod p)⁻¹) := by rw [hr2]; ring
        _ = -2 := by rw [mul_inv_cancel₀ hm0_ne0]; ring
    rw [hcalc]; ring
  let b0 : ℤ := bz.val
  have hp_dvd_b0 : (p : ℤ) ∣ (m0 : ℤ) * b0 ^ 2 + 2 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
    push_cast
    simpa [b0] using hbz
  -- Lift b0 mod p to b divisible by 3 (since p % 3 = 1)
  let b : ℤ :=
    if b0 % 3 = 0 then b0 else if b0 % 3 = 1 then b0 + 2 * (p : ℤ) else b0 + (p : ℤ)
  have hb_mod3 : (3 : ℤ) ∣ b := by
    dsimp [b]; split_ifs <;> omega
  have hp_dvd_b : (p : ℤ) ∣ (m0 : ℤ) * b ^ 2 + 2 := by
    have hdiff : (p : ℤ) ∣ b - b0 := by
      dsimp [b]; split_ifs
      · exact ⟨0, by ring⟩
      · exact ⟨2, by ring⟩
      · exact ⟨1, by ring⟩
    obtain ⟨t, ht⟩ := hdiff
    have hb_eq : b = b0 + (p : ℤ) * t := by linarith
    rw [hb_eq]
    have hexp : (m0 : ℤ) * (b0 + (p : ℤ) * t) ^ 2 + 2 =
        ((m0 : ℤ) * b0 ^ 2 + 2) + (p : ℤ) * ((m0 : ℤ) * (2 * b0 * t + (p : ℤ) * t ^ 2)) := by
      ring
    rw [hexp]
    exact dvd_add hp_dvd_b0 (dvd_mul_right _ _)
  have hcop_3m0_p : IsCoprime (3 * (m0 : ℤ)) (p : ℤ) := by
    have hcop_p_3m0 : Nat.Coprime p (3 * m0) :=
      hp_prime.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by omega : 0 < 3 * m0) hd; omega
    exact Nat.isCoprime_iff_coprime.mpr hcop_p_3m0.symm
  have hdvd_num : (3 * (m0 : ℤ)) * (p : ℤ) ∣ (m0 : ℤ) * b ^ 2 + (p : ℤ) + 2 := by
    refine hcop_3m0_p.mul_dvd ?_ ?_
    · obtain ⟨b', hb'⟩ := hb_mod3
      have hrewrite : (m0 : ℤ) * b ^ 2 + (p : ℤ) + 2 =
          (3 * (m0 : ℤ)) * (3 * b' ^ 2) + ((p : ℤ) + 2) := by rw [hb']; ring
      rw [hrewrite]
      exact dvd_add (dvd_mul_right _ _) h3m0_dvd_p2
    · have hrewrite : (m0 : ℤ) * b ^ 2 + (p : ℤ) + 2 =
          ((m0 : ℤ) * b ^ 2 + 2) + (p : ℤ) := by ring
      rw [hrewrite]
      exact dvd_add hp_dvd_b (dvd_refl _)
  let c : ℤ := ((m0 : ℤ) * b ^ 2 + (p : ℤ) + 2) / (3 * (m0 : ℤ) * (p : ℤ))
  have hc_eq : 3 * (m0 : ℤ) * (p : ℤ) * c = (m0 : ℤ) * b ^ 2 + (p : ℤ) + 2 :=
    Int.mul_ediv_cancel' hdvd_num
  let G : Matrix (Fin 3) (Fin 3) ℤ :=
    !![3 * (m0 : ℤ), 0, 1;
       0, 3 * (p : ℤ), b;
       1, b, c]
  have hG_sym : Gᵀ = G := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hG_det : G.det = 6 := by
    rw [Matrix.det_fin_three]
    simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith [hc_eq]
  have hG_pos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v := by
    intro v hv
    have hm0z : (0 : ℤ) < (m0 : ℤ) := by exact_mod_cast hm0_pos
    have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_prime.pos
    have hquad : 3 * (m0 : ℤ) * (p : ℤ) * (v ⬝ᵥ G.mulVec v) =
        (p : ℤ) * (3 * (m0 : ℤ) * v 0 + v 2) ^ 2 +
        (m0 : ℤ) * (3 * (p : ℤ) * v 1 + b * v 2) ^ 2 +
        2 * v 2 ^ 2 := by
      simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination v 2 ^ 2 * hc_eq
    have hden_pos : (0 : ℤ) < 3 * (m0 : ℤ) * (p : ℤ) := by positivity
    have hRHS_pos : 0 < (p : ℤ) * (3 * (m0 : ℤ) * v 0 + v 2) ^ 2 +
        (m0 : ℤ) * (3 * (p : ℤ) * v 1 + b * v 2) ^ 2 + 2 * v 2 ^ 2 := by
      by_cases hv2 : v 2 ≠ 0
      · have h2 : 0 < 2 * v 2 ^ 2 := by nlinarith [sq_pos_of_ne_zero hv2]
        nlinarith [sq_nonneg (3 * (m0 : ℤ) * v 0 + v 2),
          sq_nonneg (3 * (p : ℤ) * v 1 + b * v 2)]
      · push Not at hv2
        by_cases hv1 : v 1 ≠ 0
        · have h1 : 0 < (m0 : ℤ) * (3 * (p : ℤ) * v 1) ^ 2 :=
            mul_pos hm0z (sq_pos_of_ne_zero (mul_ne_zero (by omega) hv1))
          rw [hv2]; norm_num; nlinarith [sq_nonneg (3 * (m0 : ℤ) * v 0)]
        · push Not at hv1
          have hv0 : v 0 ≠ 0 := fun h0 => hv <| by
            ext i; fin_cases i <;> assumption
          have h0 : 0 < (p : ℤ) * (3 * (m0 : ℤ) * v 0) ^ 2 :=
            mul_pos hpz (sq_pos_of_ne_zero (mul_ne_zero (by omega) hv0))
          rw [hv1, hv2]; norm_num; exact h0
    nlinarith
  have hG_odd : ∃ v : Fin 3 → ℤ, (v ⬝ᵥ G.mulVec v) % 2 = 1 :=
    ⟨![1, 0, 0], by simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; omega⟩
  have hG_mod3 : ∃ v : Fin 3 → ℤ, (3 : ℤ) ∣ (v ⬝ᵥ G.mulVec v) ∧
      ¬ (∀ i : Fin 3, (3 : ℤ) ∣ (G.mulVec v) i) := by
    refine ⟨![1, 0, 0], ?_, ?_⟩
    · have : (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ G.mulVec ![1, 0, 0] = 3 * (m0 : ℤ) := by
        simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [this]; exact dvd_mul_right 3 _
    · intro hall
      have h2 := hall 2
      have : (G.mulVec ![1, 0, 0]) 2 = 1 := by
        simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [this] at h2; omega
  obtain ⟨P, hP_det, hP_diag⟩ :=
    genus_1_2_3_represents_diag G hG_sym hG_pos hG_det hG_odd hG_mod3
  let Q : Matrix (Fin 3) (Fin 3) ℤ := P.det • P.adjugate
  have hPQ : P * Q = 1 ∧ Q * P = 1 := mul_adj_eq_one_of_unimod' P hP_det
  let w : Fin 3 → ℤ := Q.mulVec ![1, 0, 0]
  have hPw : P.mulVec w = ![1, 0, 0] := by
    rw [Matrix.mulVec_mulVec, hPQ.1, Matrix.one_mulVec]
  refine ⟨w 0, w 1, w 2, ?_, ?_⟩
  · have heq : w ⬝ᵥ (Pᵀ * G * P).mulVec w =
        (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ G.mulVec ![1, 0, 0] := by
      rw [quad_cong_vec', hPw]
    rw [hP_diag] at heq
    simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    linarith
  · intro ⟨h3u, h3w⟩
    have hdiag_vec : Pᵀ.mulVec (G.mulVec ![1, 0, 0]) =
        (Matrix.diagonal ![1, 2, 3]).mulVec w := by
      have h := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M.mulVec w) hP_diag
      rw [← Matrix.mulVec_mulVec, hPw, ← Matrix.mulVec_mulVec] at h
      exact h
    have hinv : Qᵀ * Pᵀ = 1 := by
      rw [← Matrix.transpose_mul, hPQ.1, Matrix.transpose_one]
    have hGe0 : G.mulVec ![1, 0, 0] =
        Qᵀ.mulVec ((Matrix.diagonal ![1, 2, 3]).mulVec w) := by
      have h := congr_arg Qᵀ.mulVec hdiag_vec
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h
      exact h
    have h3_dw : ∀ j : Fin 3, (3 : ℤ) ∣ ((Matrix.diagonal ![1, 2, 3]).mulVec w) j := by
      intro j
      fin_cases j
      · simpa [Matrix.mulVec_diagonal] using h3u
      · simpa [Matrix.mulVec_diagonal] using dvd_mul_of_dvd_right h3w 2
      · simp [Matrix.mulVec_diagonal]
    have h3_2 : (3 : ℤ) ∣ (G.mulVec ![1, 0, 0]) 2 := by
      rw [hGe0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      exact dvd_add
        (dvd_add (dvd_mul_of_dvd_right (h3_dw 0) _) (dvd_mul_of_dvd_right (h3_dw 1) _))
        (dvd_mul_of_dvd_right (h3_dw 2) _)
    have hval : (G.mulVec ![1, 0, 0]) 2 = 1 := by
      simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hval] at h3_2
    omega

end RegularForm123
