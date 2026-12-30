module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Tactic

/-!
# From-Scratch Regularity for `X² + 2Y² + 3Z²` on `M ≡ 11 (mod 24)`

Proves unconditionally, without real analysis or Minkowski's convex body theorem:
- `genus_1_2_3_represents_diag`: every positive-definite symmetric `3 × 3` integer matrix
  `G` of determinant `6` that represents an odd value and admits a mod-3 isotropic vector
  outside its mod-3 radical is unimodularly congruent over `ℤ` to `diag(1, 2, 3)`.
- `regular_1_2_3_of_mod_24`: every natural number `M` with `M % 24 = 11` is represented
  over `ℤ` as `X² + 2Y² + 3Z²`.

The proof eliminates all three non-target `det = 6` classes purely algebraically:
1. Elementary 2D Gauss reduction and Bézout `SL(3, ℤ)` primitive extension plus the
   3D Hermite bound `27 * m₁³ ≤ 64 * 6 = 384`, yielding `m₁ ∈ {1, 2}`.
2. Both `m₁ = 2` classes (`⟨2⟩ ⊕ A₂` and the `K' = diag(3, 4)` extension) are even-valued
   modulo 2, contradicting `∃ v, Q_G(v) % 2 = 1`.
3. Among `m₁ = 1` classes (`diag(1, 2, 3)` and `diag(1, 1, 6)`), `diag(1, 1, 6)` satisfies
   `3 ∣ (x² + y² + 6z²) ⟹ 3 ∣ x ∧ 3 ∣ y`, placing every mod-3 isotropic vector in its
   mod-3 radical, contradicting the `v = ![1, 1, 0]` witness on the Ankeny Gram matrix
   `!![M, 0, 1; 0, q, b; 1, b, c]` (`q` prime, `q ≡ 1 mod 24`, `q ≡ -6 mod M`).
-/

@[expose] public section

namespace RegularForm123

open Matrix

/-! ### Part 1: Elementary 2D Gauss Reduction & Bézout `SL(3, ℤ)` Extension -/

private lemma binary_gauss_reduce_aux :
    ∀ n : ℕ, ∀ B : Matrix (Fin 2) (Fin 2) ℤ,
      2 * (B 0 0 + B 1 1).toNat + (if B 0 0 > B 1 1 then 1 else 0) = n →
      B 0 1 = B 1 0 →
      0 < B 0 0 → 0 < B 1 1 →
      0 < B 0 0 * B 1 1 - B 0 1 * B 1 0 →
      ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det.natAbs = 1 ∧
        0 < (Uᵀ * B * U) 0 0 ∧
        (Uᵀ * B * U) 0 0 ≤ (Uᵀ * B * U) 1 1 ∧
        2 * |(Uᵀ * B * U) 0 1| ≤ (Uᵀ * B * U) 0 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hn hsym ha hc hdet
    set a := B 0 0
    set b := B 0 1
    set c := B 1 1
    have hb_eq : B 1 0 = b := hsym.symm
    have hdet' : 0 < a * c - b * b := by simpa [a, b, c, hb_eq] using hdet
    by_cases hswap : a > c
    · let S : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
      let B' : Matrix (Fin 2) (Fin 2) ℤ := Sᵀ * B * S
      have hB'00 : B' 0 0 = c := by simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, c]
      have hB'11 : B' 1 1 = a := by simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, a]
      have hB'01 : B' 0 1 = b := by simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, hb_eq]
      have hB'10 : B' 1 0 = b := by simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, b]
      have hlt : 2 * (B' 0 0 + B' 1 1).toNat + (if B' 0 0 > B' 1 1 then 1 else 0) < n := by
        rw [hB'00, hB'11]
        have hnot : ¬ (c > a) := by omega
        simp only [hnot, hswap, ↓reduceIte] at hn ⊢
        omega
      obtain ⟨U', hU'det, h1, h2, h3⟩ :=
        ih _ hlt B' rfl (by rw [hB'01, hB'10]) (by omega) (by omega)
          (by rw [hB'00, hB'11, hB'01, hB'10]; linarith)
      refine ⟨S * U', ?_, ?_, ?_, ?_⟩
      · have hSdet : S.det = -1 := by simp [S, Matrix.det_fin_two]
        rw [Matrix.det_mul, hSdet, neg_one_mul, Int.natAbs_neg]; exact hU'det
      all_goals
        have hcong : (S * U')ᵀ * B * (S * U') = U'ᵀ * B' * U' := by
          simp [B', Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hcong]
        first | exact h1 | exact h2 | exact h3
    · have hac : a ≤ c := le_of_not_gt hswap
      by_cases hred : 2 * |b| ≤ a
      · exact ⟨1, by simp, by simpa using ha, by simpa using hac, by simpa using hred⟩
      · push Not at hred
        have hb0 : b ≠ 0 := fun h0 => by simp [h0] at hred; omega
        let s : ℤ := if 0 < b then -1 else 1
        have hsb : s * b = -|b| := by
          by_cases hbp : 0 < b
          · simp [s, hbp, abs_of_pos hbp]
          · have hbn : b < 0 := lt_of_le_of_ne (le_of_not_gt hbp) hb0
            simp [s, hbp, abs_of_neg hbn]
        have hs2 : s * s = 1 := by by_cases hbp : 0 < b <;> simp [s, hbp]
        let E : Matrix (Fin 2) (Fin 2) ℤ := !![1, s; 0, 1]
        let B' : Matrix (Fin 2) (Fin 2) ℤ := Eᵀ * B * E
        have hB'00 : B' 0 0 = a := by simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a]
        have hB'01 : B' 0 1 = s * a + b := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a, b]; ring
        have hB'10 : B' 1 0 = s * a + b := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a, b, hb_eq]
        have hB'11 : B' 1 1 = a + 2 * s * b + c := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, hb_eq]
          have : s ^ 2 = 1 := by rw [sq]; exact hs2
          linear_combination a * this
        have hdetB' : 0 < B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0 := by
          rw [hB'00, hB'11, hB'01, hB'10]
          have hsq : (s * a + b) * (s * a + b) = a * a + 2 * s * a * b + b * b := by
            linear_combination a * a * hs2
          linarith
        have hB'11_pos : 0 < B' 1 1 := by
          have hsq : 0 ≤ B' 0 1 * B' 1 0 := by rw [hB'10, ← hB'01]; exact mul_self_nonneg _
          have : 0 < a * B' 1 1 := by rw [← hB'00]; linarith
          nlinarith
        have hB'11_lt : B' 1 1 < c := by
          rw [hB'11]
          have : 2 * s * b = -2 * |b| := by linarith
          linarith
        have hlt : 2 * (B' 0 0 + B' 1 1).toNat + (if B' 0 0 > B' 1 1 then 1 else 0) < n := by
          rw [hB'00]
          simp only [hswap, ↓reduceIte] at hn
          split_ifs <;> omega
        obtain ⟨U', hU'det, h1, h2, h3⟩ :=
          ih _ hlt B' rfl (by rw [hB'01, hB'10]) (by rw [hB'00]; exact ha) hB'11_pos hdetB'
        refine ⟨E * U', ?_, ?_, ?_, ?_⟩
        · have hEdet : E.det = 1 := by simp [E, Matrix.det_fin_two]
          rw [Matrix.det_mul, hEdet, one_mul]; exact hU'det
        all_goals
          have hcong : (E * U')ᵀ * B * (E * U') = U'ᵀ * B' * U' := by
            simp [B', Matrix.transpose_mul, Matrix.mul_assoc]
          rw [hcong]
          first | exact h1 | exact h2 | exact h3

private lemma binary_gauss_reduce (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : Bᵀ = B) (ha : 0 < B 0 0) (hc : 0 < B 1 1) (hdet : 0 < B.det) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det.natAbs = 1 ∧
      0 < (Uᵀ * B * U) 0 0 ∧
      (Uᵀ * B * U) 0 0 ≤ (Uᵀ * B * U) 1 1 ∧
      2 * |(Uᵀ * B * U) 0 1| ≤ (Uᵀ * B * U) 0 0 ∧
      (Uᵀ * B * U) 0 1 = (Uᵀ * B * U) 1 0 ∧
      (Uᵀ * B * U).det = B.det ∧
      3 * ((Uᵀ * B * U) 0 0) ^ 2 ≤ 4 * B.det := by
  have h01 : B 0 1 = B 1 0 := by
    have := congr_fun (congr_fun hsym 1) 0
    simpa [Matrix.transpose_apply] using this
  have hdet' : 0 < B 0 0 * B 1 1 - B 0 1 * B 1 0 := by rwa [Matrix.det_fin_two] at hdet
  obtain ⟨U, hUdet, hpos, hle, hred⟩ := binary_gauss_reduce_aux _ B rfl h01 ha hc hdet'
  set B' := Uᵀ * B * U
  have hsym' : B'ᵀ = B' := by simp [B', Matrix.transpose_mul, Matrix.mul_assoc, hsym]
  have h01' : B' 0 1 = B' 1 0 := by
    have := congr_fun (congr_fun hsym' 1) 0
    simpa [Matrix.transpose_apply] using this
  have hdet_eq : B'.det = B.det := by
    rw [show B' = Uᵀ * B * U from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have : U.det = 1 ∨ U.det = -1 := by omega
    rcases this with h | h <;> simp [h]
  have hbound : 3 * (B' 0 0) ^ 2 ≤ 4 * B.det := by
    have hb2 : 4 * (B' 0 1) ^ 2 ≤ (B' 0 0) ^ 2 := by
      have h1 : (2 * |B' 0 1|) ^ 2 ≤ (B' 0 0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hred 2
      have h2 : |B' 0 1| ^ 2 = (B' 0 1) ^ 2 := sq_abs _
      nlinarith
    have hdet_b' : B' 0 0 * B' 1 1 - (B' 0 1) ^ 2 = B.det := by
      rw [← hdet_eq, Matrix.det_fin_two, ← h01']; ring
    nlinarith
  exact ⟨U, hUdet, hpos, hle, hred, h01', hdet_eq, hbound⟩

private lemma quad_col0_two (B U : Matrix (Fin 2) (Fin 2) ℤ) :
    (fun i : Fin 2 => U i 0) ⬝ᵥ B.mulVec (fun i : Fin 2 => U i 0) = (Uᵀ * B * U) 0 0 := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
  ring

private lemma quad_cong_two (B U : Matrix (Fin 2) (Fin 2) ℤ) (w : Fin 2 → ℤ) :
    w ⬝ᵥ (Uᵀ * B * U).mulVec w = (U.mulVec w) ⬝ᵥ B.mulVec (U.mulVec w) := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
  ring

private lemma primitive_vec_extend_sl3 (v : Fin 3 → ℤ)
    (hg : Nat.gcd (Nat.gcd (v 0).natAbs (v 1).natAbs) (v 2).natAbs = 1) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, U.det = 1 ∧ (∀ i, U i 0 = v i) := by
  by_cases h01 : v 0 = 0 ∧ v 1 = 0
  · obtain ⟨hv0, hv1⟩ := h01
    have h2 : (v 2).natAbs = 1 := by simpa [hv0, hv1] using hg
    have hv2sq : v 2 * v 2 = 1 := by
      rcases (show v 2 = 1 ∨ v 2 = -1 by omega) with h | h <;> simp [h]
    refine ⟨!![0, 1, 0; 0, 0, v 2; v 2, 0, 0], ?_, ?_⟩
    · rw [Matrix.det_fin_three]; simp [hv2sq]
    · intro i; fin_cases i <;> simp [hv0, hv1]
  · set gN := Nat.gcd (v 0).natAbs (v 1).natAbs
    have hgN_pos : 0 < gN := by
      by_contra h0
      have hgz : gN = 0 := by omega
      have h1 : (v 0).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left hgz
      have h2 : (v 1).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right hgz
      exact h01 ⟨by omega, by omega⟩
    let g : ℤ := (gN : ℤ)
    have hd0 : g ∣ v 0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd1 : g ∣ v 1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    obtain ⟨a, ha⟩ := hd0
    obtain ⟨b, hb⟩ := hd1
    have hab_gcd : Int.gcd a b = 1 := by
      have hmul : gN * Nat.gcd a.natAbs b.natAbs = gN := by
        calc gN * Nat.gcd a.natAbs b.natAbs
            = Nat.gcd (gN * a.natAbs) (gN * b.natAbs) := (Nat.gcd_mul_left _ _ _).symm
          _ = Nat.gcd (v 0).natAbs (v 1).natAbs := by
              rw [ha, hb, Int.natAbs_mul, Int.natAbs_mul]; rfl
          _ = gN := rfl
      have h1 : Nat.gcd a.natAbs b.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left hgN_pos (by simpa using hmul)
      simpa [Int.gcd] using h1
    have hbez1 : a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
      have h := Int.gcd_eq_gcd_ab a b
      rw [hab_gcd] at h; simpa using h.symm
    let α := Int.gcdA a b
    let β := Int.gcdB a b
    let M₁ : Matrix (Fin 3) (Fin 3) ℤ :=
      !![a, -β, 0;
         b, α, 0;
         0, 0, 1]
    have hM1_det : M₁.det = 1 := by
      rw [Matrix.det_fin_three]; simp [M₁]; linarith
    have hg2_gcd : Int.gcd g (v 2) = 1 := by simpa [Int.gcd, g] using hg
    have hbez2 : g * Int.gcdA g (v 2) + v 2 * Int.gcdB g (v 2) = 1 := by
      have h := Int.gcd_eq_gcd_ab g (v 2)
      rw [hg2_gcd] at h; simpa using h.symm
    let γ := Int.gcdA g (v 2)
    let δ := Int.gcdB g (v 2)
    let M₂ : Matrix (Fin 3) (Fin 3) ℤ :=
      !![g, 0, -δ;
         0, 1, 0;
         v 2, 0, γ]
    have hM2_det : M₂.det = 1 := by
      rw [Matrix.det_fin_three]; simp [M₂]; linarith
    refine ⟨M₁ * M₂, by rw [Matrix.det_mul, hM1_det, hM2_det, mul_one], ?_⟩
    intro i
    fin_cases i <;>
      simp [M₁, M₂, Matrix.mul_apply, Fin.sum_univ_three, ha, hb] <;> ring

private lemma quad_smul_three (G : Matrix (Fin 3) (Fin 3) ℤ) (c : ℤ) (w : Fin 3 → ℤ) :
    (c • w) ⬝ᵥ G.mulVec (c • w) = c ^ 2 * (w ⬝ᵥ G.mulVec w) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

private lemma quad_cong_vec (G U : Matrix (Fin 3) (Fin 3) ℤ) (w : Fin 3 → ℤ) :
    w ⬝ᵥ (Uᵀ * G * U).mulVec w = (U.mulVec w) ⬝ᵥ G.mulVec (U.mulVec w) := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
  ring

private lemma quad_col0_three (G U : Matrix (Fin 3) (Fin 3) ℤ) :
    (Uᵀ * G * U) 0 0 = (fun i : Fin 3 => U i 0) ⬝ᵥ G.mulVec (fun i : Fin 3 => U i 0) := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
  ring

private lemma mul_adj_eq_one_of_unimod {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ)
    (hdet : P.det.natAbs = 1) :
    P * (P.det • P.adjugate) = 1 ∧ (P.det • P.adjugate) * P = 1 := by
  have hsq : P.det * P.det = 1 := by
    rcases (show P.det = 1 ∨ P.det = -1 by omega) with h | h <;> simp [h]
  constructor
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]

private lemma exists_min_quad_val (G : Matrix (Fin 3) (Fin 3) ℤ)
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v) :
    ∃ (m : ℕ) (v : Fin 3 → ℤ), 0 < m ∧ v ≠ 0 ∧
      v ⬝ᵥ G.mulVec v = (m : ℤ) ∧
      (∀ w : Fin 3 → ℤ, w ≠ 0 → (m : ℤ) ≤ w ⬝ᵥ G.mulVec w) ∧
      Nat.gcd (Nat.gcd (v 0).natAbs (v 1).natAbs) (v 2).natAbs = 1 := by
  classical
  let P : ℕ → Prop := fun m => 0 < m ∧ ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ v ⬝ᵥ G.mulVec v = (m : ℤ)
  have hEx : ∃ m, P m := by
    have he0 : (![1, 0, 0] : Fin 3 → ℤ) ≠ 0 := fun h => by
      have := congr_fun h 0; norm_num at this
    have hp := hpos ![1, 0, 0] he0
    refine ⟨(![1, 0, 0] ⬝ᵥ G.mulVec ![1, 0, 0]).toNat, by omega, ![1, 0, 0], he0, by omega⟩
  let m := Nat.find hEx
  obtain ⟨hm_pos, v, hv_ne, hv_eq⟩ := Nat.find_spec hEx
  have hmin : ∀ w : Fin 3 → ℤ, w ≠ 0 → (m : ℤ) ≤ w ⬝ᵥ G.mulVec w := by
    intro w hw
    have hp := hpos w hw
    have hPm : P (w ⬝ᵥ G.mulVec w).toNat := ⟨by omega, w, hw, by omega⟩
    have := Nat.find_min' hEx hPm
    omega
  have hprim : Nat.gcd (Nat.gcd (v 0).natAbs (v 1).natAbs) (v 2).natAbs = 1 := by
    set d := Nat.gcd (Nat.gcd (v 0).natAbs (v 1).natAbs) (v 2).natAbs
    have hd_pos : 0 < d := by
      by_contra h0
      have hdz : d = 0 := by omega
      have h01 : Nat.gcd (v 0).natAbs (v 1).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left hdz
      have hv2 : (v 2).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right hdz
      have hv0 : v 0 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h01)
      have hv1 : v 1 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h01)
      have hv2 : v 2 = 0 := Int.natAbs_eq_zero.mp hv2
      apply hv_ne; ext i; fin_cases i <;> assumption
    by_contra hne1
    have hd2 : 2 ≤ d := by omega
    have hd0 : (d : ℤ) ∣ v 0 :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    have hd1 : (d : ℤ) ∣ v 1 :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    have hd2' : (d : ℤ) ∣ v 2 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    obtain ⟨w0, hw0⟩ := hd0
    obtain ⟨w1, hw1⟩ := hd1
    obtain ⟨w2, hw2⟩ := hd2'
    let w : Fin 3 → ℤ := ![w0, w1, w2]
    have hv_smul : v = (d : ℤ) • w := by
      ext i; fin_cases i <;> simp [w, hw0, hw1, hw2]
    have hw_ne : w ≠ 0 := fun h0 => hv_ne (by rw [hv_smul, h0, smul_zero])
    have hw_ge := hmin w hw_ne
    have hq_eq : (m : ℤ) = (d : ℤ) ^ 2 * (w ⬝ᵥ G.mulVec w) := by
      rw [← hv_eq, hv_smul, quad_smul_three]
    have hd2_ge : (4 : ℤ) ≤ (d : ℤ) ^ 2 := by nlinarith
    nlinarith
  exact ⟨m, v, hm_pos, hv_ne, hv_eq, hmin, hprim⟩

private lemma hermite_three_bound (H : Matrix (Fin 3) (Fin 3) ℤ)
    (hsym : Hᵀ = H) (hm_pos : 0 < H 0 0) (hdet_pos : 0 < H.det)
    (hmin : ∀ w : Fin 3 → ℤ, w ≠ 0 → H 0 0 ≤ w ⬝ᵥ H.mulVec w) :
    27 * (H 0 0) ^ 3 ≤ 64 * H.det := by
  set m := H 0 0
  set b := H 0 1
  set c := H 0 2
  set d := H 1 1
  set e := H 1 2
  set f := H 2 2
  have h10 : H 1 0 = b := by
    have := congr_fun (congr_fun hsym 1) 0; simpa [b, Matrix.transpose_apply] using this.symm
  have h20 : H 2 0 = c := by
    have := congr_fun (congr_fun hsym 2) 0; simpa [c, Matrix.transpose_apply] using this.symm
  have h21 : H 2 1 = e := by
    have := congr_fun (congr_fun hsym 2) 1; simpa [e, Matrix.transpose_apply] using this.symm
  let S : Matrix (Fin 2) (Fin 2) ℤ :=
    !![m * d - b ^ 2, m * e - b * c;
       m * e - b * c, m * f - c ^ 2]
  have hS_sym : Sᵀ = S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_det : S.det = m * H.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_three]
    simp only [S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      m, b, c, d, e, f, h10, h20, h21]
    ring
  have hS_det_pos : 0 < S.det := by rw [hS_det]; positivity
  have hschur : ∀ x y z : ℤ,
      m * ((![x, y, z] : Fin 3 → ℤ) ⬝ᵥ H.mulVec ![x, y, z]) =
      (m * x + b * y + c * z) ^ 2 + ((![y, z] : Fin 2 → ℤ) ⬝ᵥ S.mulVec ![y, z]) := by
    intro x y z
    simp only [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, m, b, c, d, e, f, h10, h20, h21]
    ring
  have hS00_pos : 0 < S 0 0 := by
    have hw_ne : (![-b, m, 0] : Fin 3 → ℤ) ≠ 0 := fun h => by
      have := congr_fun h 1; simp at this; omega
    have hge := hmin ![-b, m, 0] hw_ne
    have hq := hschur (-b) m 0
    have hS00 : (![m, 0] : Fin 2 → ℤ) ⬝ᵥ S.mulVec ![m, 0] = m ^ 2 * S 0 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    nlinarith
  have hS11_pos : 0 < S 1 1 := by
    have hw_ne : (![-c, 0, m] : Fin 3 → ℤ) ≠ 0 := fun h => by
      have := congr_fun h 2; simp at this; omega
    have hge := hmin ![-c, 0, m] hw_ne
    have hq := hschur (-c) 0 m
    have hS11 : (![0, m] : Fin 2 → ℤ) ⬝ᵥ S.mulVec ![0, m] = m ^ 2 * S 1 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    nlinarith
  obtain ⟨V, hVdet, hp_pos, _, _, _, _, hp_bound⟩ :=
    binary_gauss_reduce S hS_sym hS00_pos hS11_pos hS_det_pos
  set y := V 0 0
  set z := V 1 0
  set p := (Vᵀ * S * V) 0 0
  have hyz_ne : y ≠ 0 ∨ z ≠ 0 := by
    by_contra h0; push Not at h0
    have : V.det = 0 := by rw [Matrix.det_fin_two]; simp [y, z] at h0; simp [h0.1, h0.2]
    simp [this] at hVdet
  have hp_eq : (![y, z] : Fin 2 → ℤ) ⬝ᵥ S.mulVec ![y, z] = p := by
    have : (fun i : Fin 2 => V i 0) = ![y, z] := by ext i; fin_cases i <;> rfl
    rw [← this, quad_col0_two]
  set t := b * y + c * z
  let x : ℤ := if 2 * (t % m) ≤ m then -(t / m) else -(t / m + 1)
  have hrem_bd : 4 * (m * x + t) ^ 2 ≤ m ^ 2 := by
    have hdiv : t % m + m * (t / m) = t := Int.emod_add_mul_ediv t m
    have hr0 : 0 ≤ t % m := Int.emod_nonneg t (by omega)
    have hr1 : t % m < m := Int.emod_lt_of_pos t hm_pos
    by_cases hle : 2 * (t % m) ≤ m
    · have : m * x + t = t % m := by dsimp [x]; simp [hle]; linarith
      rw [this]; nlinarith
    · have : m * x + t = t % m - m := by dsimp [x]; simp [hle]; linarith
      rw [this]; nlinarith
  have hw_ne : (![x, y, z] : Fin 3 → ℤ) ≠ 0 := by
    intro h0
    rcases hyz_ne with hy | hz
    · exact hy (by simpa using congr_fun h0 1)
    · exact hz (by simpa using congr_fun h0 2)
  have hge := hmin ![x, y, z] hw_ne
  have hq := hschur x y z
  rw [hp_eq] at hq
  have h3m2 : 3 * m ^ 2 ≤ 4 * p := by nlinarith
  have h9m4 : 9 * m ^ 4 ≤ 16 * p ^ 2 := by nlinarith
  rw [hS_det] at hp_bound
  nlinarith

/-! ### Part 2: Elementary Genus Reduction (`det G = 6 ⟹ G ≅ diag(1, 2, 3)`) -/

private lemma block_diag_embed_det (V : Matrix (Fin 2) (Fin 2) ℤ) :
    (!![1, 0, 0;
        0, V 0 0, V 0 1;
        0, V 1 0, V 1 1] : Matrix (Fin 3) (Fin 3) ℤ).det = V.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp

private lemma even_of_two_orth_split (H : Matrix (Fin 3) (Fin 3) ℤ)
    (hH_sym : Hᵀ = H) (hH00 : H 0 0 = 2) (hH01 : (2 : ℤ) ∣ H 0 1) (hH02 : (2 : ℤ) ∣ H 0 2)
    (hH_det : H.det = 6) (hmin : ∀ w : Fin 3 → ℤ, w ≠ 0 → 2 ≤ w ⬝ᵥ H.mulVec w) :
    ∀ v : Fin 3 → ℤ, (v ⬝ᵥ H.mulVec v) % 2 = 0 := by
  obtain ⟨k1, hk1⟩ := hH01
  obtain ⟨k2, hk2⟩ := hH02
  let E : Matrix (Fin 3) (Fin 3) ℤ := !![1, -k1, -k2; 0, 1, 0; 0, 0, 1]
  have hE_det : E.det = 1 := by rw [Matrix.det_fin_three]; simp [E]
  let H' : Matrix (Fin 3) (Fin 3) ℤ := Eᵀ * H * E
  have hH'_sym : H'ᵀ = H' := by simp [H', Matrix.transpose_mul, Matrix.mul_assoc, hH_sym]
  have hH'00 : H' 0 0 = 2 := by simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00]
  have hH'01 : H' 0 1 = 0 := by simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00, hk1]
  have hH'02 : H' 0 2 = 0 := by simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00, hk2]
  have hH'10 : H' 1 0 = 0 := by
    have := congr_fun (congr_fun hH'_sym 0) 1; simpa [hH'01] using this
  have hH'20 : H' 2 0 = 0 := by
    have := congr_fun (congr_fun hH'_sym 0) 2; simpa [hH'02] using this
  have hH'_det : H'.det = 6 := by
    rw [show H' = Eᵀ * H * E from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hE_det, hH_det]; norm_num
  have hmin' : ∀ w : Fin 3 → ℤ, w ≠ 0 → 2 ≤ w ⬝ᵥ H'.mulVec w := by
    intro w hw
    have hEw_ne : E.mulVec w ≠ 0 := fun h0 => hw <| by
      have h := congr_arg (E.det • E.adjugate).mulVec h0
      rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod E (by rw [hE_det]; decide)).2,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    rw [show H' = Eᵀ * H * E from rfl, quad_cong_vec]
    exact hmin _ hEw_ne
  let B : Matrix (Fin 2) (Fin 2) ℤ := fun i j => H' i.succ j.succ
  have hB_sym : Bᵀ = B := by
    ext i j
    exact congr_fun (congr_fun hH'_sym i.succ) j.succ
  have hB_det : B.det = 3 := by
    have hd : H'.det = 2 * B.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_two]
      simp [B, hH'00, hH'01, hH'02, hH'10, hH'20]; ring
    linarith
  have hB00_ge : 2 ≤ B 0 0 := by
    have := hmin' ![0, 1, 0] (fun h => by have := congr_fun h 1; norm_num at this)
    simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hB11_ge : 2 ≤ B 1 1 := by
    have := hmin' ![0, 0, 1] (fun h => by have := congr_fun h 2; norm_num at this)
    simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  obtain ⟨V, hVdet, _, hVle, hVred, hV01, hVdet_eq, hVbd⟩ :=
    binary_gauss_reduce B hB_sym (by omega) (by omega) (by rw [hB_det]; norm_num)
  set B' := Vᵀ * B * V
  have hB'00_ge : 2 ≤ B' 0 0 := by
    have hcol : (![0, V 0 0, V 1 0] : Fin 3 → ℤ) ≠ 0 := by
      intro h0
      have hv0 : V 0 0 = 0 := by simpa using congr_fun h0 1
      have hv1 : V 1 0 = 0 := by simpa using congr_fun h0 2
      have : V.det = 0 := by rw [Matrix.det_fin_two, hv0, hv1]; ring
      simp [this] at hVdet
    have hge := hmin' ![0, V 0 0, V 1 0] hcol
    have heq : (![0, V 0 0, V 1 0] : Fin 3 → ℤ) ⬝ᵥ H'.mulVec ![0, V 0 0, V 1 0] = B' 0 0 := by
      have hc0 := (quad_col0_two B V).symm
      change _ = (Vᵀ * B * V) 0 0
      rw [hc0]
      simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hH'01, hH'02]
    linarith
  have hB'00_eq : B' 0 0 = 2 := by rw [hB_det] at hVbd; nlinarith
  have hB'01_cases : B' 0 1 = 0 ∨ B' 0 1 = 1 ∨ B' 0 1 = -1 := by
    rw [hB'00_eq] at hVred
    have : |B' 0 1| ≤ 1 := by omega
    rw [abs_le] at this; omega
  have hB'11_eq : B' 1 1 = 2 := by
    rw [Matrix.det_fin_two, ← hV01, hB'00_eq, hB_det] at hVdet_eq
    rcases hB'01_cases with h | h | h <;> (rw [h] at hVdet_eq; omega)
  let W : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, V 0 0, V 0 1; 0, V 1 0, V 1 1]
  have hW_det : W.det.natAbs = 1 := by rw [block_diag_embed_det]; exact hVdet
  let P : Matrix (Fin 3) (Fin 3) ℤ := E * W
  have hP_det : P.det.natAbs = 1 := by
    rw [Matrix.det_mul, hE_det, one_mul]; exact hW_det
  let Q : Matrix (Fin 3) (Fin 3) ℤ := Pᵀ * H * P
  have hQ_eq : Q = Wᵀ * H' * W := by simp [Q, P, H', Matrix.transpose_mul, Matrix.mul_assoc]
  have hQ_even : ∀ w : Fin 3 → ℤ, (w ⬝ᵥ Q.mulVec w) % 2 = 0 := by
    intro w
    have hQ00 : Q 0 0 = 2 := by
      rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'00, hH'01, hH'02]
    have hQ01 : Q 0 1 = 0 := by
      rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'01, hH'02]
    have hQ02 : Q 0 2 = 0 := by
      rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'01, hH'02]
    have hQ10 : Q 1 0 = 0 := by
      rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'10, hH'20]
    have hQ20 : Q 2 0 = 0 := by
      rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'10, hH'20]
    have hQsub : ∀ i j : Fin 2, Q i.succ j.succ = B' i j := by
      intro i j
      rw [hQ_eq]
      fin_cases i <;> fin_cases j <;>
        (simp only [B', Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two];
         simp [W, B, Fin.sum_univ_three, hH'10, hH'20])
    have hQ11 : Q 1 1 = 2 := by simpa [hB'00_eq] using hQsub 0 0
    have hQ22 : Q 2 2 = 2 := by simpa [hB'11_eq] using hQsub 1 1
    have hQ21 : Q 2 1 = Q 1 2 := (hQsub 1 0).trans (hV01.symm.trans (hQsub 0 1).symm)
    have hquad : w ⬝ᵥ Q.mulVec w =
        2 * (w 0 ^ 2 + w 1 ^ 2 + Q 1 2 * w 1 * w 2 + w 2 ^ 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hQ00, hQ01, hQ02, hQ10, hQ20,
        hQ11, hQ22, hQ21]
      ring
    rw [hquad]; omega
  intro v
  let w := (P.det • P.adjugate).mulVec v
  have hPw : P.mulVec w = v := by
    rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod P hP_det).1, Matrix.one_mulVec]
  have hveq : v ⬝ᵥ H.mulVec v = w ⬝ᵥ Q.mulVec w := by
    rw [show Q = Pᵀ * H * P from rfl, quad_cong_vec, hPw]
  rw [hveq]
  exact hQ_even w

private lemma even_of_two_odd_split (H : Matrix (Fin 3) (Fin 3) ℤ)
    (hH_sym : Hᵀ = H) (hH00 : H 0 0 = 2) (hodd12 : ¬ ((2 : ℤ) ∣ H 0 1 ∧ (2 : ℤ) ∣ H 0 2))
    (hH_det : H.det = 6) (hmin : ∀ w : Fin 3 → ℤ, w ≠ 0 → 2 ≤ w ⬝ᵥ H.mulVec w) :
    ∀ v : Fin 3 → ℤ, (v ⬝ᵥ H.mulVec v) % 2 = 0 := by
  -- Step 1: ensure (0, 1) is odd via optional swap of cols 1, 2
  have hex_step1 : ∃ H1 : Matrix (Fin 3) (Fin 3) ℤ,
      H1ᵀ = H1 ∧ H1 0 0 = 2 ∧ H1 0 1 % 2 = 1 ∧ H1.det = 6 ∧
      (∀ w : Fin 3 → ℤ, w ≠ 0 → 2 ≤ w ⬝ᵥ H1.mulVec w) ∧
      (∀ v : Fin 3 → ℤ, ∃ w : Fin 3 → ℤ, v ⬝ᵥ H.mulVec v = w ⬝ᵥ H1.mulVec w) := by
    by_cases hb : H 0 1 % 2 = 1
    · exact ⟨H, hH_sym, hH00, hb, hH_det, hmin, fun v => ⟨v, rfl⟩⟩
    · have hc : H 0 2 % 2 = 1 := by
        by_contra hnc
        apply hodd12
        exact ⟨by omega, by omega⟩
      let S : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
      have hS_det : S.det = -1 := by rw [Matrix.det_fin_three]; simp [S]
      have hS_u : S.det.natAbs = 1 := by rw [hS_det]; decide
      refine ⟨Sᵀ * H * S,
        by simp [Matrix.transpose_mul, Matrix.mul_assoc, hH_sym],
        by simp [S, Matrix.mul_apply, Fin.sum_univ_three, hH00],
        by simpa [S, Matrix.mul_apply, Fin.sum_univ_three] using hc,
        by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hS_det, hH_det]; norm_num,
        fun w hw => ?_,
        fun v => ⟨(S.det • S.adjugate).mulVec v, by
          rw [quad_cong_vec, Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod S hS_u).1,
            Matrix.one_mulVec]⟩⟩
      have hSw : S.mulVec w ≠ 0 := fun h0 => hw <| by
        have h := congr_arg (S.det • S.adjugate).mulVec h0
        rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod S hS_u).2,
          Matrix.one_mulVec, Matrix.mulVec_zero] at h
        exact h
      rw [quad_cong_vec]; exact hmin _ hSw
  obtain ⟨H1, hH1_sym, hH1_00, hH1_01, hH1_det, hH1_min, hH1_trans⟩ := hex_step1
  -- Step 2: shear into H2 with H2 0 0 = 2, H2 0 1 = 1, H2 0 2 = 0
  let k1 : ℤ := (H1 0 1 - 1) / 2
  let k2 : ℤ := H1 0 2 / 2
  let c0 : ℤ := H1 0 2 % 2
  have hk1_eq : H1 0 1 - 2 * k1 = 1 := by dsimp [k1]; omega
  have hk2_eq : H1 0 2 - 2 * k2 = c0 := by dsimp [k2, c0]; omega
  have hc0_cases : c0 = 0 ∨ c0 = 1 := by dsimp [c0]; omega
  let E : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, -k1, -k2;
       0, 1, 0;
       0, 0, 1] *
    !![1, 0, 0;
       0, 1, -c0;
       0, 0, 1]
  have hE_det : E.det = 1 := by
    simp only [E, Matrix.det_mul, Matrix.det_fin_three]
    norm_num
  have hE_u : E.det.natAbs = 1 := by rw [hE_det]; decide
  let H2 : Matrix (Fin 3) (Fin 3) ℤ := Eᵀ * H1 * E
  have hH2_sym : H2ᵀ = H2 := by simp [H2, Matrix.transpose_mul, Matrix.mul_assoc, hH1_sym]
  have hH2_00 : H2 0 0 = 2 := by
    simp [H2, E, Matrix.mul_apply, Fin.sum_univ_three, hH1_00]
  have hH2_01 : H2 0 1 = 1 := by
    simp [H2, E, Matrix.mul_apply, Fin.sum_univ_three, hH1_00]
    linarith
  have hH2_02 : H2 0 2 = 0 := by
    simp [H2, E, Matrix.mul_apply, Fin.sum_univ_three, hH1_00]
    linear_combination hk2_eq - c0 * hk1_eq
  have hH2_10 : H2 1 0 = 1 := by
    have := congr_fun (congr_fun hH2_sym 0) 1; simpa [hH2_01] using this
  have hH2_20 : H2 2 0 = 0 := by
    have := congr_fun (congr_fun hH2_sym 0) 2; simpa [hH2_02] using this
  have hH2_21 : H2 2 1 = H2 1 2 := by
    have := congr_fun (congr_fun hH2_sym 1) 2; simpa [Matrix.transpose_apply] using this
  have hH2_det : H2.det = 6 := by
    rw [show H2 = Eᵀ * H1 * E from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hE_det, hH1_det]; norm_num
  have hH2_min : ∀ w : Fin 3 → ℤ, w ≠ 0 → 2 ≤ w ⬝ᵥ H2.mulVec w := by
    intro w hw
    have hEw : E.mulVec w ≠ 0 := fun h0 => hw <| by
      have h := congr_arg (E.det • E.adjugate).mulVec h0
      rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod E hE_u).2,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    rw [show H2 = Eᵀ * H1 * E from rfl, quad_cong_vec]; exact hH1_min _ hEw
  -- Step 3: analyze Schur complement K = !![2a - 1, 2d; 2d, 2c] of det 12
  set a := H2 1 1
  set d := H2 1 2
  set c := H2 2 2
  let K : Matrix (Fin 2) (Fin 2) ℤ := !![2 * a - 1, 2 * d; 2 * d, 2 * c]
  have hK_sym : Kᵀ = K := by ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hK_det : K.det = 12 := by
    rw [Matrix.det_fin_two]
    rw [Matrix.det_fin_three] at hH2_det
    simp only [K, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [hH2_00, hH2_01, hH2_02, hH2_10, hH2_20, hH2_21, a, d, c] at hH2_det ⊢
    linarith
  have hschur : ∀ x y z : ℤ,
      2 * ((![x, y, z] : Fin 3 → ℤ) ⬝ᵥ H2.mulVec ![x, y, z]) =
        (2 * x + y) ^ 2 + ((![y, z] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![y, z]) := by
    intro x y z
    simp only [K, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hH2_00, hH2_01, hH2_02, hH2_10, hH2_20, hH2_21, a, d, c]
    ring
  have hK_min : ∀ y z : ℤ, (y ≠ 0 ∨ z ≠ 0) → 3 ≤ (![y, z] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![y, z] := by
    intro y z hyz
    let x : ℤ := -(y / 2)
    have hxy_bd : (2 * x + y) ^ 2 ≤ 1 := by
      have : 2 * x + y = y % 2 := by dsimp [x]; omega
      rw [this]
      have : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    have hw_ne : (![x, y, z] : Fin 3 → ℤ) ≠ 0 := fun h0 => by
      rcases hyz with hy | hz
      · exact hy (by simpa using congr_fun h0 1)
      · exact hz (by simpa using congr_fun h0 2)
    have hge := hH2_min ![x, y, z] hw_ne
    have hs := hschur x y z
    linarith
  have hK00_ge : 3 ≤ K 0 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hK_min 1 0 (Or.inl one_ne_zero)
  have hK11_ge : 3 ≤ K 1 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hK_min 0 1 (Or.inr one_ne_zero)
  obtain ⟨V, hVdet, _, hVle, hVred, hV01, hVdet_eq, hVbd⟩ :=
    binary_gauss_reduce K hK_sym (by omega) (by omega) (by rw [hK_det]; norm_num)
  set K' := Vᵀ * K * V
  have hK'00_ge : 3 ≤ K' 0 0 := by
    have hvne : V 0 0 ≠ 0 ∨ V 1 0 ≠ 0 := by
      by_contra h0; push Not at h0
      have : V.det = 0 := by rw [Matrix.det_fin_two, h0.1, h0.2]; ring
      simp [this] at hVdet
    have heq : (![V 0 0, V 1 0] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![V 0 0, V 1 0] = K' 0 0 := by
      have hc0 := (quad_col0_two K V).symm
      change _ = (Vᵀ * K * V) 0 0
      rw [hc0]
      have : (fun i : Fin 2 => V i 0) = ![V 0 0, V 1 0] := by ext i; fin_cases i <;> rfl
      rw [this]
    linarith [hK_min (V 0 0) (V 1 0) hvne]
  have hK'00_le4 : K' 0 0 ≤ 4 := by rw [hK_det] at hVbd; nlinarith
  have hK'00_ne4 : K' 0 0 ≠ 4 := by
    intro h4
    rw [h4] at hVred hVle
    have hβ_bd : |K' 0 1| ≤ 2 := by omega
    rw [abs_le] at hβ_bd
    rw [Matrix.det_fin_two, ← hV01, h4, hK_det] at hVdet_eq
    have hK'even : ∀ w : Fin 2 → ℤ, (w ⬝ᵥ K'.mulVec w) % 2 = 0 := by
      have hcases : K' 0 1 = -2 ∨ K' 0 1 = -1 ∨ K' 0 1 = 0 ∨ K' 0 1 = 1 ∨ K' 0 1 = 2 := by omega
      rcases hcases with h | h | h | h | h
      all_goals rw [h] at hVdet_eq hV01
      · have hγ : K' 1 1 = 4 := by omega
        intro w
        have hq : w ⬝ᵥ K'.mulVec w = 2 * (2 * w 0 ^ 2 - 2 * w 0 * w 1 + 2 * w 1 ^ 2) := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h4, hγ, h, ← hV01]; ring
        rw [hq]; omega
      · omega
      · omega
      · omega
      · have hγ : K' 1 1 = 4 := by omega
        intro w
        have hq : w ⬝ᵥ K'.mulVec w = 2 * (2 * w 0 ^ 2 + 2 * w 0 * w 1 + 2 * w 1 ^ 2) := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h4, hγ, h, ← hV01]; ring
        rw [hq]; omega
    let u := (V.det • V.adjugate).mulVec ![1, 0]
    have hVu : V.mulVec u = ![1, 0] := by
      rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod V hVdet).1, Matrix.one_mulVec]
    have hodd_val : (![1, 0] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![1, 0] = 2 * a - 1 := by
      simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hev := hK'even u
    rw [show K' = Vᵀ * K * V from rfl, quad_cong_two, hVu, hodd_val] at hev
    omega
  have hK'00_eq3 : K' 0 0 = 3 := by omega
  have hK'01_eq0 : K' 0 1 = 0 := by
    rw [hK'00_eq3] at hVred
    have hβ_bd : |K' 0 1| ≤ 1 := by omega
    rw [abs_le] at hβ_bd
    rw [Matrix.det_fin_two, ← hV01, hK'00_eq3, hK_det] at hVdet_eq
    have : K' 0 1 = -1 ∨ K' 0 1 = 0 ∨ K' 0 1 = 1 := by omega
    rcases this with h | h | h
    · rw [h] at hVdet_eq; omega
    · exact h
    · rw [h] at hVdet_eq; omega
  have hK'11_eq4 : K' 1 1 = 4 := by
    rw [Matrix.det_fin_two, ← hV01, hK'00_eq3, hK'01_eq0, hK_det] at hVdet_eq
    omega
  -- Conclude every vector has even quadratic value under H2, hence under H
  have hH2_even : ∀ w : Fin 3 → ℤ, (w ⬝ᵥ H2.mulVec w) % 2 = 0 := by
    intro w
    have hw_eq : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    rw [hw_eq]
    have hs := hschur (w 0) (w 1) (w 2)
    let u : Fin 2 → ℤ := (V.det • V.adjugate).mulVec ![w 1, w 2]
    have hVu : V.mulVec u = ![w 1, w 2] := by
      rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod V hVdet).1, Matrix.one_mulVec]
    have hKeq : (![w 1, w 2] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![w 1, w 2] = 3 * u 0 ^ 2 + 4 * u 1 ^ 2 := by
      have h1 : u ⬝ᵥ K'.mulVec u = (![w 1, w 2] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![w 1, w 2] := by
        rw [show K' = Vᵀ * K * V from rfl, quad_cong_two, hVu]
      rw [← h1]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hK'00_eq3, hK'01_eq0, hK'11_eq4, ← hV01]
      ring
    have hKmod2 : ((![w 1, w 2] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![w 1, w 2]) % 2 = (w 1 ^ 2) % 2 := by
      have hLHS : (![w 1, w 2] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![w 1, w 2] =
          w 1 ^ 2 + 2 * ((a - 1) * w 1 ^ 2 + 2 * d * w 1 * w 2 + c * w 2 ^ 2) := by
        simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hLHS]; omega
    have hu_par : u 0 % 2 = w 1 % 2 := by
      have h1 : (3 * u 0 ^ 2 + 4 * u 1 ^ 2) % 2 = (w 1 ^ 2) % 2 := by rw [← hKeq, hKmod2]
      have hu_c : u 0 % 2 = 0 ∨ u 0 % 2 = 1 := by omega
      have hw_c : w 1 % 2 = 0 ∨ w 1 % 2 = 1 := by omega
      rcases hu_c with hu0 | hu1 <;> rcases hw_c with hw0 | hw1
      · omega
      · have hsq1 : (u 0 ^ 2) % 2 = 0 := by rw [sq, Int.mul_emod, hu0]; norm_num
        have hsq2 : (w 1 ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, hw1]; norm_num
        omega
      · have hsq1 : (u 0 ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, hu1]; norm_num
        have hsq2 : (w 1 ^ 2) % 2 = 0 := by rw [sq, Int.mul_emod, hw0]; norm_num
        omega
      · omega
    have h4dvd : (2 * w 0 + w 1) ^ 2 % 4 = (u 0 ^ 2) % 4 := by
      have hpar : (2 * w 0 + w 1) % 2 = u 0 % 2 := by omega
      have : (2 * w 0 + w 1) % 2 = 0 ∨ (2 * w 0 + w 1) % 2 = 1 := by omega
      rcases this with hp | hp
      · have hq : ∃ t, 2 * w 0 + w 1 = 2 * t := ⟨(2 * w 0 + w 1) / 2, by omega⟩
        have hq2 : ∃ s, u 0 = 2 * s := ⟨u 0 / 2, by omega⟩
        obtain ⟨t, ht⟩ := hq; obtain ⟨s, hs⟩ := hq2
        rw [ht, hs]
        have ht1 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        have hs1 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
        rw [ht1, hs1]; omega
      · have hq : ∃ t, 2 * w 0 + w 1 = 2 * t + 1 := ⟨(2 * w 0 + w 1) / 2, by omega⟩
        have hq2 : ∃ s, u 0 = 2 * s + 1 := ⟨u 0 / 2, by omega⟩
        obtain ⟨t, ht⟩ := hq; obtain ⟨s, hs⟩ := hq2
        rw [ht, hs]
        have ht1 : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
        have hs1 : (2 * s + 1) ^ 2 = 4 * (s ^ 2 + s) + 1 := by ring
        rw [ht1, hs1]; omega
    rw [hKeq] at hs
    omega
  intro v
  obtain ⟨w1, hw1⟩ := hH1_trans v
  let w2 := (E.det • E.adjugate).mulVec w1
  have hEw2 : E.mulVec w2 = w1 := by
    rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod E hE_u).1, Matrix.one_mulVec]
  rw [hw1, ← hEw2, ← quad_cong_vec]
  exact hH2_even w2

/-- **Regularity Classification Theorem for `X² + 2Y² + 3Z²`**:
Every positive-definite symmetric `3 × 3` integer matrix `G` of determinant `6`
representing an odd value and admitting a mod-3 isotropic vector outside its mod-3
radical is unimodularly congruent over `ℤ` to `diag(1, 2, 3)`. -/
theorem genus_1_2_3_represents_diag (G : Matrix (Fin 3) (Fin 3) ℤ)
    (hsym : Gᵀ = G)
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v)
    (hdet : G.det = 6)
    (hodd : ∃ v : Fin 3 → ℤ, (v ⬝ᵥ G.mulVec v) % 2 = 1)
    (hmod3 : ∃ v : Fin 3 → ℤ, (3 : ℤ) ∣ (v ⬝ᵥ G.mulVec v) ∧
      ¬ (∀ i : Fin 3, (3 : ℤ) ∣ (G.mulVec v) i)) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det.natAbs = 1 ∧
      Pᵀ * G * P = Matrix.diagonal ![1, 2, 3] := by
  obtain ⟨m, v₁, hm_pos, _, hv₁_eq, hmin_G, hv₁_prim⟩ := exists_min_quad_val G hpos
  obtain ⟨U, hU_det, hU_col0⟩ := primitive_vec_extend_sl3 v₁ hv₁_prim
  have hU_u : U.det.natAbs = 1 := by rw [hU_det]; decide
  let H : Matrix (Fin 3) (Fin 3) ℤ := Uᵀ * G * U
  have hH_sym : Hᵀ = H := by simp [H, Matrix.transpose_mul, Matrix.mul_assoc, hsym]
  have hH_det : H.det = 6 := by
    rw [show H = Uᵀ * G * U from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hU_det, hdet]; norm_num
  have hH00 : H 0 0 = (m : ℤ) := by
    rw [show H = Uᵀ * G * U from rfl, quad_col0_three,
      show (fun i => U i 0) = v₁ from funext hU_col0, hv₁_eq]
  have hmin_H : ∀ w : Fin 3 → ℤ, w ≠ 0 → H 0 0 ≤ w ⬝ᵥ H.mulVec w := by
    intro w hw
    have hUw : U.mulVec w ≠ 0 := fun h0 => hw <| by
      have h := congr_arg (U.det • U.adjugate).mulVec h0
      rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod U hU_u).2,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    rw [hH00, show H = Uᵀ * G * U from rfl, quad_cong_vec]
    exact hmin_G _ hUw
  have hherm := hermite_three_bound H hH_sym (by rw [hH00]; exact_mod_cast hm_pos)
    (by rw [hH_det]; norm_num) hmin_H
  rw [hH00, hH_det] at hherm
  have hm_le2 : m ≤ 2 := by
    by_contra h
    have h3 : (3 : ℤ) ≤ (m : ℤ) := by omega
    have hsq : (9 : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
    have hcb : (27 : ℤ) ≤ (m : ℤ) ^ 3 := by nlinarith
    linarith
  have hm_cases : m = 1 ∨ m = 2 := by omega
  rcases hm_cases with hm1 | hm2
  · -- Case m = 1: orthogonal split ⟨1⟩ ⊕ B with det B = 6
    have hH00_1 : H 0 0 = 1 := by rw [hH00, hm1]; norm_num
    let E : Matrix (Fin 3) (Fin 3) ℤ := !![1, -(H 0 1), -(H 0 2); 0, 1, 0; 0, 0, 1]
    have hE_det : E.det = 1 := by rw [Matrix.det_fin_three]; simp [E]
    let H' : Matrix (Fin 3) (Fin 3) ℤ := Eᵀ * H * E
    have hH'_sym : H'ᵀ = H' := by simp [H', Matrix.transpose_mul, Matrix.mul_assoc, hH_sym]
    have hH'00 : H' 0 0 = 1 := by simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00_1]
    have hH'01 : H' 0 1 = 0 := by simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00_1]
    have hH'02 : H' 0 2 = 0 := by simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00_1]
    have hH'10 : H' 1 0 = 0 := by
      have := congr_fun (congr_fun hH'_sym 0) 1; simpa [hH'01] using this
    have hH'20 : H' 2 0 = 0 := by
      have := congr_fun (congr_fun hH'_sym 0) 2; simpa [hH'02] using this
    have hH'_det : H'.det = 6 := by
      rw [show H' = Eᵀ * H * E from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        hE_det, hH_det]; norm_num
    have hE_u : E.det.natAbs = 1 := by rw [hE_det]; decide
    have hmin_H' : ∀ w : Fin 3 → ℤ, w ≠ 0 → 1 ≤ w ⬝ᵥ H'.mulVec w := by
      intro w hw
      have hEw : E.mulVec w ≠ 0 := fun h0 => hw <| by
        have h := congr_arg (E.det • E.adjugate).mulVec h0
        rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod E hE_u).2,
          Matrix.one_mulVec, Matrix.mulVec_zero] at h
        exact h
      rw [show H' = Eᵀ * H * E from rfl, quad_cong_vec]
      have := hmin_H _ hEw; rw [hH00_1] at this; exact this
    let B : Matrix (Fin 2) (Fin 2) ℤ := fun i j => H' i.succ j.succ
    have hB_sym : Bᵀ = B := by
      ext i j
      exact congr_fun (congr_fun hH'_sym i.succ) j.succ
    have hB_det : B.det = 6 := by
      have hd : H'.det = 1 * B.det := by
        rw [Matrix.det_fin_three, Matrix.det_fin_two]
        simp [B, hH'00, hH'01, hH'02, hH'10, hH'20]
      linarith
    have hB00_pos : 0 < B 0 0 := by
      have := hmin_H' ![0, 1, 0] (fun h => by have := congr_fun h 1; norm_num at this)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at this
      change 0 < H' 1 1; linarith
    have hB11_pos : 0 < B 1 1 := by
      have := hmin_H' ![0, 0, 1] (fun h => by have := congr_fun h 2; norm_num at this)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at this
      change 0 < H' 2 2; linarith
    obtain ⟨V, hVdet, hVpos, _, hVred, hV01, hVdet_eq, hVbd⟩ :=
      binary_gauss_reduce B hB_sym hB00_pos hB11_pos (by rw [hB_det]; norm_num)
    set B' := Vᵀ * B * V
    have hB'00_le2 : B' 0 0 ≤ 2 := by rw [hB_det] at hVbd; nlinarith
    have hB'00_cases : B' 0 0 = 1 ∨ B' 0 0 = 2 := by omega
    let W : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, V 0 0, V 0 1; 0, V 1 0, V 1 1]
    have hW_det : W.det.natAbs = 1 := by rw [block_diag_embed_det]; exact hVdet
    let P : Matrix (Fin 3) (Fin 3) ℤ := U * E * W
    have hP_det : P.det.natAbs = 1 := by
      simp only [P, Matrix.det_mul, hU_det, hE_det, one_mul]; exact hW_det
    have hQ_eq : Pᵀ * G * P = Wᵀ * H' * W := by
      simp [P, H', H, Matrix.transpose_mul, Matrix.mul_assoc]
    have hQsub : ∀ i j : Fin 2, (Pᵀ * G * P) i.succ j.succ = B' i j := by
      intro i j
      rw [hQ_eq]
      fin_cases i <;> fin_cases j <;>
        (simp only [B', Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two];
         simp [W, B, Fin.sum_univ_three, hH'10, hH'20])
    rcases hB'00_cases with h1 | h2
    · -- Rule out diag(1, 1, 6) via the mod-3 isotropic-outside-radical invariant
      have hB'01 : B' 0 1 = 0 := by
        have hle : |B' 0 1| ≤ 0 := by rw [h1] at hVred; omega
        exact abs_nonpos_iff.mp hle
      have hB'11 : B' 1 1 = 6 := by
        rw [Matrix.det_fin_two, ← hV01, h1, hB'01, hB_det] at hVdet_eq; omega
      have hP_diag : Pᵀ * G * P = Matrix.diagonal ![1, 1, 6] := by
        ext i j; fin_cases i <;> fin_cases j
        · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'00, hH'01, hH'02]
        · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'01, hH'02]
        · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'01, hH'02]
        · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'10, hH'20]
        · simpa [h1] using hQsub 0 0
        · simpa [hB'01] using hQsub 0 1
        · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'10, hH'20]
        · simpa [← hV01, hB'01] using hQsub 1 0
        · simpa [hB'11] using hQsub 1 1
      exfalso
      obtain ⟨v, hvdvd, hnotrad⟩ := hmod3
      let Pinv : Matrix (Fin 3) (Fin 3) ℤ := P.det • P.adjugate
      have hPPinv := (mul_adj_eq_one_of_unimod P hP_det).1
      let w : Fin 3 → ℤ := Pinv.mulVec v
      have hPw : P.mulVec w = v := by
        rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
      have hquad : w 0 ^ 2 + w 1 ^ 2 + 6 * w 2 ^ 2 = v ⬝ᵥ G.mulVec v := by
        have h1' : w ⬝ᵥ (Pᵀ * G * P).mulVec w = v ⬝ᵥ G.mulVec v := by
          rw [quad_cong_vec, hPw]
        rw [hP_diag] at h1'
        rw [← h1']
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      have h3w01 : (3 : ℤ) ∣ w 0 ∧ (3 : ℤ) ∣ w 1 := by
        rw [← hquad] at hvdvd
        have h0c : w 0 % 3 = 0 ∨ w 0 % 3 = 1 ∨ w 0 % 3 = 2 := by omega
        have h1c : w 1 % 3 = 0 ∨ w 1 % 3 = 1 ∨ w 1 % 3 = 2 := by omega
        rcases h0c with h0 | h0 | h0 <;> rcases h1c with h1' | h1' | h1'
        · exact ⟨by omega, by omega⟩
        all_goals
          have hs0 : (w 0 ^ 2) % 3 = (w 0 % 3) ^ 2 % 3 := by rw [sq, Int.mul_emod, ← sq]
          have hs1 : (w 1 ^ 2) % 3 = (w 1 % 3) ^ 2 % 3 := by rw [sq, Int.mul_emod, ← sq]
          rw [h0] at hs0; rw [h1'] at hs1; norm_num at hs0 hs1; omega
      have h3rad : ∀ i : Fin 3, (3 : ℤ) ∣ (G.mulVec v) i := by
        have hG_eq : G.mulVec v = Pinvᵀ.mulVec ((Matrix.diagonal ![1, 1, 6]).mulVec w) := by
          have hPinvT_PT : Pinvᵀ * Pᵀ = 1 := by
            rw [← Matrix.transpose_mul, hPPinv, Matrix.transpose_one]
          have hmat : Pinvᵀ * (Pᵀ * G * P) * Pinv = G := by
            calc Pinvᵀ * (Pᵀ * G * P) * Pinv
                = (Pinvᵀ * Pᵀ) * G * (P * Pinv) := by simp only [Matrix.mul_assoc]
              _ = 1 * G * 1 := by rw [hPinvT_PT, hPPinv]
              _ = G := by simp
          rw [← hP_diag, show w = Pinv.mulVec v from rfl, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, hmat]
        rw [hG_eq]
        intro i
        have hdw : ∀ j : Fin 3, (3 : ℤ) ∣ ((Matrix.diagonal ![1, 1, 6]).mulVec w) j := by
          intro j; fin_cases j
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h3w01.1
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h3w01.2
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; exact ⟨2 * w 2, by ring⟩
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hdw j) _
      exact hnotrad h3rad
    · -- Winning case: diag(1, 2, 3)!
      have hB'01_cases : B' 0 1 = -1 ∨ B' 0 1 = 0 ∨ B' 0 1 = 1 := by
        have hle : |B' 0 1| ≤ 1 := by rw [h2] at hVred; omega
        rw [abs_le] at hle; omega
      have hB'01 : B' 0 1 = 0 := by
        rw [Matrix.det_fin_two, ← hV01, h2, hB_det] at hVdet_eq
        rcases hB'01_cases with h | h | h
        · rw [h] at hVdet_eq; omega
        · exact h
        · rw [h] at hVdet_eq; omega
      have hB'11 : B' 1 1 = 3 := by
        rw [Matrix.det_fin_two, ← hV01, h2, hB'01, hB_det] at hVdet_eq; omega
      refine ⟨P, hP_det, ?_⟩
      ext i j; fin_cases i <;> fin_cases j
      · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'00, hH'01, hH'02]
      · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'01, hH'02]
      · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'01, hH'02]
      · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'10, hH'20]
      · simpa [h2] using hQsub 0 0
      · simpa [hB'01] using hQsub 0 1
      · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'10, hH'20]
      · simpa [← hV01, hB'01] using hQsub 1 0
      · simpa [hB'11] using hQsub 1 1
  · -- Case m = 2: ruled out since every det = 6 ternary form with m₁ = 2 is even-valued
    exfalso
    have hH00_2 : H 0 0 = 2 := by rw [hH00, hm2]; norm_num
    have hH_min2 : ∀ w : Fin 3 → ℤ, w ≠ 0 → 2 ≤ w ⬝ᵥ H.mulVec w := by
      intro w hw; have := hmin_H w hw; rw [hH00_2] at this; exact this
    have hH_even : ∀ w : Fin 3 → ℤ, (w ⬝ᵥ H.mulVec w) % 2 = 0 := by
      by_cases hdiv : (2 : ℤ) ∣ H 0 1 ∧ (2 : ℤ) ∣ H 0 2
      · exact even_of_two_orth_split H hH_sym hH00_2 hdiv.1 hdiv.2 hH_det hH_min2
      · exact even_of_two_odd_split H hH_sym hH00_2 hdiv hH_det hH_min2
    obtain ⟨v, hv_odd⟩ := hodd
    let w := (U.det • U.adjugate).mulVec v
    have hUw : U.mulVec w = v := by
      rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod U hU_u).1, Matrix.one_mulVec]
    have hev := hH_even w
    rw [show H = Uᵀ * G * U from rfl, quad_cong_vec, hUw] at hev
    omega

/-! ### Part 3: Ankeny `det = 6` Gram Matrix Construction for `M ≡ 11 (mod 24)` -/

private lemma exists_prime_ankeny_123 (M : ℕ) (h24 : M % 24 = 11) :
    ∃ q : ℕ, Nat.Prime q ∧ 24 * M < q ∧ q % 24 = 1 ∧ q % M = M - 6 := by
  have hM_ge : 11 ≤ M := by omega
  have hcop : Nat.Coprime 24 M := by
    rw [Nat.Coprime, Nat.gcd_rec 24 M, h24]; decide
  let crt := Nat.chineseRemainder hcop 1 (M - 6)
  let r := crt.val
  have hr24 : r % 24 = 1 := crt.property.1
  have hrM : r % M = M - 6 := by
    have := crt.property.2
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : M - 6 < M)] at this
    exact this
  let N := 24 * M
  have hN_ne : N ≠ 0 := by omega
  have hcop_rN : Nat.Coprime r N := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 24 r, hr24]; decide
    · have h6 : Nat.gcd 6 M = 1 := by
        have hM2 : M % 2 = 1 := by omega
        have hM3 : M % 3 = 2 := by omega
        have hc2 : Nat.Coprime 2 M := by rw [Nat.Coprime, Nat.gcd_rec 2 M, hM2]; decide
        have hc3 : Nat.Coprime 3 M := by rw [Nat.Coprime, Nat.gcd_rec 3 M, hM3]; decide
        simpa [show (6 : ℕ) = 2 * 3 by norm_num] using hc2.mul_left hc3
      have hgcd_rM : Nat.gcd r M = Nat.gcd (M - 6) M := by
        rw [Nat.gcd_comm r M, Nat.gcd_rec M r, hrM]
      rw [Nat.Coprime, hgcd_rM]
      have hgd : Nat.gcd (M - 6) M = Nat.gcd 6 M := by
        have hM1 : M = 6 + (M - 6) := by omega
        have hM2 : M = (M - 6) + 6 := by omega
        have h1 : Nat.gcd (M - 6) M = Nat.gcd (M - 6) 6 := by
          calc Nat.gcd (M - 6) M = Nat.gcd (M - 6) (6 + (M - 6)) := by rw [← hM1]
            _ = Nat.gcd (M - 6) 6 := Nat.gcd_add_self_right (M - 6) 6
        have h2 : Nat.gcd 6 M = Nat.gcd 6 (M - 6) := by
          calc Nat.gcd 6 M = Nat.gcd 6 ((M - 6) + 6) := by rw [← hM2]
            _ = Nat.gcd 6 (M - 6) := Nat.gcd_add_self_right 6 (M - 6)
        rw [h1, h2, Nat.gcd_comm]
      rw [hgd, h6]
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (24 * M) hN_ne hcop_rN
  have hq24 : q % 24 = 1 := by
    calc q % 24 = r % 24 := hq_mod.of_dvd ⟨M, by ring⟩
      _ = 1 := hr24
  have hqM : q % M = M - 6 := by
    calc q % M = r % M := hq_mod.of_dvd ⟨24, by ring⟩
      _ = M - 6 := hrM
  exact ⟨q, hq_prime, hq_gt, hq24, hqM⟩

/-- **Unconditional Regularity Theorem for `X² + 2Y² + 3Z²` on `M ≡ 11 (mod 24)`**:
Every natural number `M` with `M % 24 = 11` is representable as `X² + 2Y² + 3Z²` over `ℤ`. -/
theorem regular_1_2_3_of_mod_24 (M : ℕ) (h24 : M % 24 = 11) :
    ∃ X Y Z : ℤ, X ^ 2 + 2 * Y ^ 2 + 3 * Z ^ 2 = (M : ℤ) := by
  obtain ⟨q, hq_prime, hq_gt, hq24, hqM⟩ := exists_prime_ankeny_123 M h24
  have hM_pos : 0 < M := by omega
  have hM_odd_n : M % 2 = 1 := by omega
  have hM_odd : Odd M := Nat.odd_iff.mpr hM_odd_n
  have hM_mod4 : M % 4 = 3 := by omega
  have hM_mod8 : M % 8 = 3 := by omega
  have hM_mod3 : M % 3 = 2 := by omega
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hq_mod4 : q % 4 = 1 := by omega
  have hq_mod8 : q % 8 = 1 := by omega
  have hq_mod3 : q % 3 = 1 := by omega
  -- Compute Jacobi symbol J(-6*M, q) = 1
  have hJ_M_q : jacobiSym (M : ℤ) q = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hM_odd hq_mod4]
    have hq_eq_neg6 : (q : ℤ) ≡ -6 [ZMOD M] := by
      rw [Int.modEq_iff_dvd]
      have hdiv := Nat.div_add_mod q M
      rw [hqM] at hdiv
      refine ⟨-((q / M + 1 : ℕ) : ℤ), ?_⟩
      have hdivz : (M : ℤ) * ((q / M : ℕ) : ℤ) + ((M : ℤ) - 6) = (q : ℤ) := by
        have hc : ((M * (q / M) + (M - 6) : ℕ) : ℤ) = (q : ℤ) := by exact_mod_cast hdiv
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 6 ≤ M)] at hc
        simpa using hc
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
    rw [jacobiSym.mod_left' hq_eq_neg6]
    have hsplit : (-6 : ℤ) = (-1) * 2 * 3 := by norm_num
    rw [hsplit, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hM_odd, ZMod.χ₄_nat_mod_four, hM_mod4,
      jacobiSym.at_two hM_odd, ZMod.χ₈_nat_mod_eight, hM_mod8]
    have hJ3M : jacobiSym (3 : ℤ) M = 1 := by
      have hqr := jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3 % 4 = 3) hM_mod4
      simp only [Nat.cast_ofNat] at hqr
      rw [hqr]
      have hM3z : (M : ℤ) ≡ 2 [ZMOD (3 : ℤ)] := by rw [Int.modEq_iff_dvd]; omega
      rw [jacobiSym.mod_left' hM3z]
      norm_num [jacobiSym]
    rw [hJ3M]; decide
  have hJ_neg6_q : jacobiSym (-6 : ℤ) q = 1 := by
    have hsplit : (-6 : ℤ) = (-1) * 2 * 3 := by norm_num
    rw [hsplit, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_mod_four, hq_mod4,
      jacobiSym.at_two hq_odd, ZMod.χ₈_nat_mod_eight, hq_mod8]
    have hJ3q : jacobiSym (3 : ℤ) q = 1 := by
      have hqr := (jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) hq_mod4).symm
      simp only [Nat.cast_ofNat] at hqr
      rw [← hqr]
      have hq3z : (q : ℤ) ≡ 1 [ZMOD (3 : ℤ)] := by rw [Int.modEq_iff_dvd]; omega
      rw [jacobiSym.mod_left' hq3z]
      norm_num [jacobiSym]
    rw [hJ3q]; decide
  have hJ_prod : jacobiSym (-6 * (M : ℤ)) q = 1 := by
    rw [jacobiSym.mul_left, hJ_neg6_q, hJ_M_q]; norm_num
  -- Extract b : ℤ with q ∣ M * b^2 + 6
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  have hM_ne0 : (M : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ M := (ZMod.natCast_eq_zero_iff M q).mp h0
    have := Nat.le_of_dvd hM_pos hd
    omega
  have hneg6M_ne0 : ((-6 * (M : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have h6_ne0 : (6 : ZMod q) ≠ 0 := by
      intro h6
      have hd : q ∣ 6 := (ZMod.natCast_eq_zero_iff 6 q).mp (by simpa using h6)
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hm : (-6 : ZMod q) * (M : ZMod q) = 0 := by simpa using h0
    rcases mul_eq_zero.mp hm with h1 | h2
    · exact h6_ne0 (neg_eq_zero.mp h1)
    · exact hM_ne0 h2
  have hsq : IsSquare ((-6 * (M : ℤ) : ℤ) : ZMod q) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hJ_prod
    exact (legendreSym.eq_one_iff q hneg6M_ne0).mp hJ_prod
  obtain ⟨r0, hr0⟩ := hsq
  let bz : ZMod q := r0 * (M : ZMod q)⁻¹
  have hbz : (M : ZMod q) * bz ^ 2 + (6 : ZMod q) = 0 := by
    have hr2 : r0 * r0 = (-6 : ZMod q) * (M : ZMod q) := by simpa using hr0.symm
    have hcalc : (M : ZMod q) * bz ^ 2 = -6 := by
      dsimp only [bz]
      calc (M : ZMod q) * (r0 * (M : ZMod q)⁻¹) ^ 2
          = (M : ZMod q) * (r0 * r0) * ((M : ZMod q)⁻¹ * (M : ZMod q)⁻¹) := by ring
        _ = (-6 : ZMod q) * ((M : ZMod q) * (M : ZMod q)⁻¹) * ((M : ZMod q) * (M : ZMod q)⁻¹) := by
              rw [hr2]; ring
        _ = -6 := by rw [mul_inv_cancel₀ hM_ne0]; ring
    rw [hcalc]; ring
  let b : ℤ := bz.val
  have hq_dvd : (q : ℤ) ∣ (M : ℤ) * b ^ 2 + 6 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast
    simpa [b] using hbz
  have hM_dvd : (M : ℤ) ∣ (q : ℤ) + 6 := by
    have hdiv := Nat.div_add_mod q M
    rw [hqM] at hdiv
    refine ⟨((q / M + 1 : ℕ) : ℤ), ?_⟩
    have hdivz : (M : ℤ) * ((q / M : ℕ) : ℤ) + ((M : ℤ) - 6) = (q : ℤ) := by
      have hc : ((M * (q / M) + (M - 6) : ℕ) : ℤ) = (q : ℤ) := by exact_mod_cast hdiv
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 6 ≤ M)] at hc
      simpa using hc
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  have hcop_Mq : IsCoprime (M : ℤ) (q : ℤ) := by
    have hcop_qM : Nat.Coprime q M :=
      hq_prime.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd hM_pos hd; omega
    exact (Nat.isCoprime_iff_coprime.mpr hcop_qM.symm)
  have hMq_dvd : (M : ℤ) * (q : ℤ) ∣ (M : ℤ) * b ^ 2 + (q : ℤ) + 6 := by
    refine hcop_Mq.mul_dvd ?_ ?_
    · have : (M : ℤ) * b ^ 2 + (q : ℤ) + 6 = (M : ℤ) * b ^ 2 + ((q : ℤ) + 6) := by ring
      rw [this]; exact dvd_add (dvd_mul_right _ _) hM_dvd
    · have : (M : ℤ) * b ^ 2 + (q : ℤ) + 6 = ((M : ℤ) * b ^ 2 + 6) + (q : ℤ) := by ring
      rw [this]; exact dvd_add hq_dvd (dvd_refl _)
  let c : ℤ := ((M : ℤ) * b ^ 2 + (q : ℤ) + 6) / ((M : ℤ) * (q : ℤ))
  have hc_eq : (M : ℤ) * (q : ℤ) * c = (M : ℤ) * b ^ 2 + (q : ℤ) + 6 :=
    Int.mul_ediv_cancel' hMq_dvd
  let G : Matrix (Fin 3) (Fin 3) ℤ :=
    !![(M : ℤ), 0, 1;
       0, (q : ℤ), b;
       1, b, c]
  have hG_sym : Gᵀ = G := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hG_det : G.det = 6 := by
    rw [Matrix.det_fin_three]
    simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith [hc_eq]
  have hG_pos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v := by
    intro v hv
    have hMz : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_prime.pos
    have hquad : (M : ℤ) * (q : ℤ) * (v ⬝ᵥ G.mulVec v) =
        (q : ℤ) * ((M : ℤ) * v 0 + v 2) ^ 2 +
        (M : ℤ) * ((q : ℤ) * v 1 + b * v 2) ^ 2 +
        6 * v 2 ^ 2 := by
      simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination v 2 ^ 2 * hc_eq
    have hMq_pos : (0 : ℤ) < (M : ℤ) * (q : ℤ) := mul_pos hMz hqz
    have hRHS_pos : 0 < (q : ℤ) * ((M : ℤ) * v 0 + v 2) ^ 2 +
        (M : ℤ) * ((q : ℤ) * v 1 + b * v 2) ^ 2 + 6 * v 2 ^ 2 := by
      by_cases hv2 : v 2 ≠ 0
      · have h6 : 0 < 6 * v 2 ^ 2 := by nlinarith [sq_pos_of_ne_zero hv2]
        nlinarith [sq_nonneg ((M : ℤ) * v 0 + v 2), sq_nonneg ((q : ℤ) * v 1 + b * v 2)]
      · push Not at hv2
        by_cases hv1 : v 1 ≠ 0
        · have h1 : 0 < (M : ℤ) * ((q : ℤ) * v 1) ^ 2 :=
            mul_pos hMz (sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hqz) hv1))
          rw [hv2]; norm_num; nlinarith [sq_nonneg ((M : ℤ) * v 0)]
        · push Not at hv1
          have hv0 : v 0 ≠ 0 := fun h0 => hv <| by
            ext i; fin_cases i <;> assumption
          have h0 : 0 < (q : ℤ) * ((M : ℤ) * v 0) ^ 2 :=
            mul_pos hqz (sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hMz) hv0))
          rw [hv1, hv2]; norm_num; exact h0
    nlinarith
  have hG_odd : ∃ v : Fin 3 → ℤ, (v ⬝ᵥ G.mulVec v) % 2 = 1 :=
    ⟨![1, 0, 0], by simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; omega⟩
  have hG_mod3 : ∃ v : Fin 3 → ℤ, (3 : ℤ) ∣ (v ⬝ᵥ G.mulVec v) ∧
      ¬ (∀ i : Fin 3, (3 : ℤ) ∣ (G.mulVec v) i) := by
    refine ⟨![1, 1, 0], ?_, ?_⟩
    · have : (![1, 1, 0] : Fin 3 → ℤ) ⬝ᵥ G.mulVec ![1, 1, 0] = (M : ℤ) + (q : ℤ) := by
        simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [this]; omega
    · intro hall
      have h0 := hall 0
      have : (G.mulVec ![1, 1, 0]) 0 = (M : ℤ) := by
        simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [this] at h0; omega
  obtain ⟨P, hP_det, hP_diag⟩ :=
    genus_1_2_3_represents_diag G hG_sym hG_pos hG_det hG_odd hG_mod3
  let w : Fin 3 → ℤ := (P.det • P.adjugate).mulVec ![1, 0, 0]
  have hPw : P.mulVec w = ![1, 0, 0] := by
    rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod P hP_det).1, Matrix.one_mulVec]
  refine ⟨w 0, w 1, w 2, ?_⟩
  have heq : w ⬝ᵥ (Pᵀ * G * P).mulVec w = (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ G.mulVec ![1, 0, 0] := by
    rw [quad_cong_vec, hPw]
  rw [hP_diag] at heq
  simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
  linarith

end RegularForm123
