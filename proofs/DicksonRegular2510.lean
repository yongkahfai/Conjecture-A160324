module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Tactic

/-!
# From-Scratch Dickson Regularity for `2X² + 5Y² + 10Z²` on `M ≡ 7 (mod 40)`

Proves unconditionally, without real analysis or Minkowski's convex body theorem:
- `genus_2_5_10_represents_diag`: every positive-definite symmetric `3 × 3` integer matrix
  `G` of determinant `100` satisfying the rank-1 mod-2 and mod-5 genus conditions and
  `∀ v, (v ⬝ᵥ G.mulVec v) % 8 ≠ 3` is unimodularly congruent over `ℤ` to `diag(2, 5, 10)`.
- `dickson_2_5_10_of_mod_40`: every natural number `M` with `M % 8 = 7` and `M % 5 = 2`
  (i.e. `M ≡ 7 (mod 40)`) is represented over `ℤ` as `2X² + 5Y² + 10Z²`.

The proof combines:
1. Elementary 2D Gauss reduction and explicit Bézout `SL(3, ℤ)` primitive vector extension.
2. A 5-line 3D Hermite bound (`27 * m₁³ ≤ 64 * det G`) on the scaled Schur complement.
3. An explicit `det = 100` Ankeny Gram matrix `!![M, 0, 10; 0, 10q, 10b; 10, 10b, 10c]`
   built directly via CRT, Dirichlet's theorem on primes in AP, and Jacobi reciprocity
   (requiring no squarefree descent).
-/

@[expose] public section

namespace DicksonRegular2510

open Matrix

/-! ### Part 1: Elementary 2D Gauss Reduction and Bézout `SL(3, ℤ)` Extension -/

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

private lemma quad_col0_two (B : Matrix (Fin 2) (Fin 2) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ) :
    (fun i : Fin 2 => U i 0) ⬝ᵥ B.mulVec (fun i : Fin 2 => U i 0) = (Uᵀ * B * U) 0 0 := by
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
    have hd0 : g ∣ v 0 := by
      have : gN ∣ (v 0).natAbs := Nat.gcd_dvd_left _ _
      exact Int.natCast_dvd.mpr this
    have hd1 : g ∣ v 1 := by
      have : gN ∣ (v 1).natAbs := Nat.gcd_dvd_right _ _
      exact Int.natCast_dvd.mpr this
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
    have hg2_gcd : Int.gcd g (v 2) = 1 := by
      simpa [Int.gcd, g] using hg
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

/-! ### Part 2: Elementary Genus Reduction (`det G = 100 ⟹ G ≅ diag(2, 5, 10)`) -/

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
      apply hv_ne; ext i; fin_cases i
      · exact hv0
      · exact hv1
      · exact hv2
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

private lemma rank1_mod_cong {p k : ℤ} (G U : Matrix (Fin 3) (Fin 3) ℤ) (r : Fin 3 → ℤ)
    (hr : ∀ i j, G i j ≡ k * r i * r j [ZMOD p]) :
    ∀ i j, (Uᵀ * G * U) i j ≡ k * (Uᵀ.mulVec r) i * (Uᵀ.mulVec r) j [ZMOD p] := by
  intro i j
  rw [Int.modEq_iff_dvd]
  have hd : ∀ a b, p ∣ k * r a * r b - G a b := fun a b => Int.modEq_iff_dvd.mp (hr a b)
  have hexp :
      k * (Uᵀ.mulVec r) i * (Uᵀ.mulVec r) j - (Uᵀ * G * U) i j =
      ∑ a : Fin 3, ∑ b : Fin 3, U a i * U b j * (k * r a * r b - G a b) := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
    ring
  rw [hexp]
  refine Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => ?_
  exact dvd_mul_of_dvd_right (hd a b) _

private lemma quad_mod5_of_rank1 (G : Matrix (Fin 3) (Fin 3) ℤ) (r₅ : Fin 3 → ℤ)
    (hr₅ : ∀ i j, G i j ≡ 2 * r₅ i * r₅ j [ZMOD 5]) (v : Fin 3 → ℤ) :
    (v ⬝ᵥ G.mulVec v) % 5 = 0 ∨ (v ⬝ᵥ G.mulVec v) % 5 = 2 ∨ (v ⬝ᵥ G.mulVec v) % 5 = 3 := by
  have hd : ∀ i j, (5 : ℤ) ∣ 2 * r₅ i * r₅ j - G i j := fun i j => Int.modEq_iff_dvd.mp (hr₅ i j)
  have hEq : 2 * (r₅ ⬝ᵥ v) ^ 2 - (v ⬝ᵥ G.mulVec v) =
      ∑ i : Fin 3, ∑ j : Fin 3, v i * v j * (2 * r₅ i * r₅ j - G i j) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hdiv : (5 : ℤ) ∣ 2 * (r₅ ⬝ᵥ v) ^ 2 - (v ⬝ᵥ G.mulVec v) := by
    rw [hEq]
    exact Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hd i j) _
  set s := r₅ ⬝ᵥ v
  have hs : s % 5 = 0 ∨ s % 5 = 1 ∨ s % 5 = 2 ∨ s % 5 = 3 ∨ s % 5 = 4 := by omega
  have h2s : (2 * s ^ 2) % 5 = 0 ∨ (2 * s ^ 2) % 5 = 2 ∨ (2 * s ^ 2) % 5 = 3 := by
    rcases hs with h | h | h | h | h <;>
      (rw [sq, Int.mul_emod, Int.mul_emod s s, h]; norm_num)
  omega

/-- **Genus Reduction Theorem for `2X² + 5Y² + 10Z²`**:
Every positive-definite symmetric `3 × 3` integer matrix `G` with `det G = 100`,
rank-1 mod-2 and mod-5 structure, and `∀ v, Q_G(v) % 8 ≠ 3` is unimodularly congruent
over `ℤ` to `diag(2, 5, 10)`. -/
theorem genus_2_5_10_represents_diag
    (G : Matrix (Fin 3) (Fin 3) ℤ) (hsym : Gᵀ = G)
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v)
    (hdet : G.det = 100)
    (r₂ r₅ : Fin 3 → ℤ)
    (hr₂ : ∀ i j, G i j ≡ r₂ i * r₂ j [ZMOD 2])
    (hr₅ : ∀ i j, G i j ≡ 2 * r₅ i * r₅ j [ZMOD 5])
    (hmod8 : ∀ v : Fin 3 → ℤ, (v ⬝ᵥ G.mulVec v) % 8 ≠ 3) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ,
      P.det.natAbs = 1 ∧ Pᵀ * G * P = Matrix.diagonal ![2, 5, 10] := by
  obtain ⟨m, v₁, hm_pos, _hv₁_ne, hv₁_eq, hmin_G, hv₁_prim⟩ := exists_min_quad_val G hpos
  obtain ⟨U, hU_det, hU_col0⟩ := primitive_vec_extend_sl3 v₁ hv₁_prim
  have hU_unit : IsUnit U.det := by rw [hU_det]; exact isUnit_one
  let H : Matrix (Fin 3) (Fin 3) ℤ := Uᵀ * G * U
  have hH_sym : Hᵀ = H := by simp [H, Matrix.transpose_mul, Matrix.mul_assoc, hsym]
  have hH_det : H.det = 100 := by
    rw [show H = Uᵀ * G * U from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hU_det, hdet]; norm_num
  have hH00 : H 0 0 = (m : ℤ) := by
    rw [show H = Uᵀ * G * U from rfl, quad_col0_three, show (fun i => U i 0) = v₁ from funext hU_col0,
      hv₁_eq]
  have hmin_H : ∀ w : Fin 3 → ℤ, w ≠ 0 → H 0 0 ≤ w ⬝ᵥ H.mulVec w := by
    intro w hw
    have hUw_ne : U.mulVec w ≠ 0 := by
      intro h0
      apply hw
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU_unit] using congr_arg U⁻¹.mulVec h0
    rw [hH00, show H = Uᵀ * G * U from rfl, quad_cong_vec]
    exact hmin_G _ hUw_ne
  have hherm := hermite_three_bound H hH_sym (by rw [hH00]; exact_mod_cast hm_pos)
    (by rw [hH_det]; norm_num) hmin_H
  rw [hH00, hH_det] at hherm
  have hm_le6 : m ≤ 6 := by
    by_contra h
    have h7 : (7 : ℤ) ≤ (m : ℤ) := by omega
    have hsq : (49 : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
    have hcb : (343 : ℤ) ≤ (m : ℤ) ^ 3 := by nlinarith
    linarith
  have hm_mod5 := quad_mod5_of_rank1 G r₅ hr₅ v₁
  rw [hv₁_eq] at hm_mod5
  have hm_ne3 : m ≠ 3 := fun h3 => hmod8 v₁ (by rw [hv₁_eq, h3]; norm_num)
  have hm_cases : m = 2 ∨ m = 5 := by omega
  let s₂ := Uᵀ.mulVec r₂
  let s₅ := Uᵀ.mulVec r₅
  have hH_r2 : ∀ i j, H i j ≡ s₂ i * s₂ j [ZMOD 2] := by
    intro i j
    have h := rank1_mod_cong G U r₂ (k := 1) (by intro a b; simpa [one_mul] using hr₂ a b) i j
    simpa [one_mul, s₂, H] using h
  have hH_r5 : ∀ i j, H i j ≡ 2 * s₅ i * s₅ j [ZMOD 5] := rank1_mod_cong G U r₅ hr₅
  have hpos_H : ∀ w : Fin 3 → ℤ, w ≠ 0 → 0 < w ⬝ᵥ H.mulVec w := by
    intro w hw
    have : 0 < H 0 0 := by rw [hH00]; exact_mod_cast hm_pos
    linarith [hmin_H w hw]
  rcases hm_cases with hm2 | hm5
  · -- Unique valid case: m = 2
    have hprime2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2 : ℤ).natAbs)
    have hs20_dvd : (2 : ℤ) ∣ s₂ 0 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH_r2 0 0)
      rw [hH00, hm2] at hq
      push_cast at hq
      have hsq : (2 : ℤ) ∣ s₂ 0 * s₂ 0 := ⟨q + 1, by linarith⟩
      rcases hprime2.dvd_mul.mp hsq with h | h <;> exact h
    have hH01_dvd : (2 : ℤ) ∣ H 0 1 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH_r2 0 1)
      obtain ⟨t, ht⟩ := hs20_dvd
      exact ⟨t * s₂ 1 - q, by rw [ht] at hq; linarith⟩
    have hH02_dvd : (2 : ℤ) ∣ H 0 2 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH_r2 0 2)
      obtain ⟨t, ht⟩ := hs20_dvd
      exact ⟨t * s₂ 2 - q, by rw [ht] at hq; linarith⟩
    obtain ⟨k1, hk1⟩ := hH01_dvd
    obtain ⟨k2, hk2⟩ := hH02_dvd
    let E : Matrix (Fin 3) (Fin 3) ℤ :=
      !![1, -k1, -k2;
         0, 1, 0;
         0, 0, 1]
    have hE_det : E.det = 1 := by rw [Matrix.det_fin_three]; simp [E]
    let H' : Matrix (Fin 3) (Fin 3) ℤ := Eᵀ * H * E
    have hH'_sym : H'ᵀ = H' := by simp [H', Matrix.transpose_mul, Matrix.mul_assoc, hH_sym]
    have hH'00 : H' 0 0 = 2 := by
      simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00, hm2]
    have hH'01 : H' 0 1 = 0 := by
      simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00, hm2, hk1]
    have hH'02 : H' 0 2 = 0 := by
      simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00, hm2, hk2]
    have hH'10 : H' 1 0 = 0 := by
      have := congr_fun (congr_fun hH'_sym 0) 1; simpa [hH'01] using this
    have hH'20 : H' 2 0 = 0 := by
      have := congr_fun (congr_fun hH'_sym 0) 2; simpa [hH'02] using this
    have hH'_det : H'.det = 100 := by
      rw [show H' = Eᵀ * H * E from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        hE_det, hH_det]; norm_num
    let t₅ := Eᵀ.mulVec s₅
    have hH'_r5 : ∀ i j, H' i j ≡ 2 * t₅ i * t₅ j [ZMOD 5] := rank1_mod_cong H E s₅ hH_r5
    have hprime5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5 : ℤ).natAbs)
    have ht50_ndvd : ¬ ((5 : ℤ) ∣ t₅ 0) := by
      rintro ⟨q, hq⟩
      obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp (hH'_r5 0 0)
      rw [hH'00, hq] at hr
      have : (2 : ℤ) = 5 * (10 * q ^ 2 - r) := by linarith
      omega
    have h5_dvd_t51 : (5 : ℤ) ∣ t₅ 1 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH'_r5 0 1)
      rw [hH'01] at hq
      have h2t : (5 : ℤ) ∣ 2 * (t₅ 0 * t₅ 1) := ⟨q, by linarith⟩
      have hmul : (5 : ℤ) ∣ t₅ 0 * t₅ 1 :=
        (hprime5.dvd_mul.mp h2t).resolve_left (by intro ⟨r, hr⟩; omega)
      exact (hprime5.dvd_mul.mp hmul).resolve_left ht50_ndvd
    have h5_dvd_t52 : (5 : ℤ) ∣ t₅ 2 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH'_r5 0 2)
      rw [hH'02] at hq
      have h2t : (5 : ℤ) ∣ 2 * (t₅ 0 * t₅ 2) := ⟨q, by linarith⟩
      have hmul : (5 : ℤ) ∣ t₅ 0 * t₅ 2 :=
        (hprime5.dvd_mul.mp h2t).resolve_left (by intro ⟨r, hr⟩; omega)
      exact (hprime5.dvd_mul.mp hmul).resolve_left ht50_ndvd
    have h5_dvd_sub : ∀ i j : Fin 2, (5 : ℤ) ∣ H' i.succ j.succ := by
      intro i j
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH'_r5 i.succ j.succ)
      have hi : (5 : ℤ) ∣ t₅ i.succ := by fin_cases i <;> assumption
      obtain ⟨qi, hqi⟩ := hi
      exact ⟨2 * qi * t₅ j.succ - q, by rw [hqi] at hq; linarith⟩
    let H₀ : Matrix (Fin 2) (Fin 2) ℤ := fun i j => H' i.succ j.succ / 5
    have hH0_eq : ∀ i j : Fin 2, 5 * H₀ i j = H' i.succ j.succ := fun i j =>
      Int.mul_ediv_cancel' (h5_dvd_sub i j)
    have hH0_sym : H₀ᵀ = H₀ := by
      ext i j
      have h := congr_fun (congr_fun hH'_sym i.succ) j.succ
      simp only [Matrix.transpose_apply] at h ⊢
      have e1 := hH0_eq j i; have e2 := hH0_eq i j
      linarith
    have hH0_det : H₀.det = 2 := by
      have hd : H'.det = 2 * (H' 1 1 * H' 2 2 - H' 1 2 * H' 2 1) := by
        rw [Matrix.det_fin_three]; simp [hH'00, hH'01, hH'02, hH'10, hH'20]; ring
      have e11 : H' 1 1 = 5 * H₀ 0 0 := (hH0_eq 0 0).symm
      have e12 : H' 1 2 = 5 * H₀ 0 1 := (hH0_eq 0 1).symm
      have e21 : H' 2 1 = 5 * H₀ 1 0 := (hH0_eq 1 0).symm
      have e22 : H' 2 2 = 5 * H₀ 1 1 := (hH0_eq 1 1).symm
      rw [Matrix.det_fin_two]
      rw [hH'_det, e11, e12, e21, e22] at hd
      linarith
    have hH0_pos : ∀ w : Fin 2 → ℤ, w ≠ 0 → 0 < w ⬝ᵥ H₀.mulVec w := by
      intro w hw
      let w3 : Fin 3 → ℤ := ![0, w 0, w 1]
      have hw3_ne : w3 ≠ 0 := by
        intro h0; apply hw; ext i; fin_cases i
        · simpa [w3] using congr_fun h0 1
        · simpa [w3] using congr_fun h0 2
      have hEw3_ne : E.mulVec w3 ≠ 0 := by
        intro h0
        have hEu : IsUnit E.det := by rw [hE_det]; exact isUnit_one
        apply hw3_ne
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hEu] using congr_arg E⁻¹.mulVec h0
      have hpos3 : 0 < w3 ⬝ᵥ H'.mulVec w3 := by
        rw [show H' = Eᵀ * H * E from rfl, quad_cong_vec]
        exact hpos_H _ hEw3_ne
      have hrel : w3 ⬝ᵥ H'.mulVec w3 = 5 * (w ⬝ᵥ H₀.mulVec w) := by
        have e00 : H' 1 1 = 5 * H₀ 0 0 := (hH0_eq 0 0).symm
        have e01 : H' 1 2 = 5 * H₀ 0 1 := (hH0_eq 0 1).symm
        have e10 : H' 2 1 = 5 * H₀ 1 0 := (hH0_eq 1 0).symm
        have e11 : H' 2 2 = 5 * H₀ 1 1 := (hH0_eq 1 1).symm
        simp only [w3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Matrix.cons_val]
        rw [e00, e01, e10, e11]; ring
      linarith
    have hH00_pos : 0 < H₀ 0 0 := by
      have := hH0_pos ![1, 0] (fun h => by have := congr_fun h 0; norm_num at this)
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hH011_pos : 0 < H₀ 1 1 := by
      have := hH0_pos ![0, 1] (fun h => by have := congr_fun h 1; norm_num at this)
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    obtain ⟨V, hV_det, ha_pos, _, hred, h01_eq, hVdet_eq, hbound⟩ :=
      binary_gauss_reduce H₀ hH0_sym hH00_pos hH011_pos (by rw [hH0_det]; norm_num)
    rw [hH0_det] at hbound hVdet_eq
    set K := Vᵀ * H₀ * V
    have hK00 : K 0 0 = 1 := by nlinarith
    have hK01 : K 0 1 = 0 := by
      rw [hK00] at hred
      have hnn := abs_nonneg (K 0 1)
      have : |K 0 1| = 0 := by omega
      exact abs_eq_zero.mp this
    have hK10 : K 1 0 = 0 := by rw [← h01_eq]; exact hK01
    have hK11 : K 1 1 = 2 := by
      rw [Matrix.det_fin_two, hK00, hK01, hK10] at hVdet_eq; linarith
    let U₁ : Matrix (Fin 3) (Fin 3) ℤ :=
      !![1, 0, 0;
         0, V 0 0, V 0 1;
         0, V 1 0, V 1 1]
    have hU1_det : U₁.det.natAbs = 1 := by
      have : U₁.det = V.det := by rw [Matrix.det_fin_three, Matrix.det_fin_two]; simp [U₁]
      rw [this]; exact hV_det
    refine ⟨U * E * U₁, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul, hU_det, hE_det, hU1_det]
      norm_num
    · have hassoc : (U * E * U₁)ᵀ * G * (U * E * U₁) = U₁ᵀ * H' * U₁ := by
        simp [H', H, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hassoc]
      have e00 : H' 1 1 = 5 * H₀ 0 0 := (hH0_eq 0 0).symm
      have e01 : H' 1 2 = 5 * H₀ 0 1 := (hH0_eq 0 1).symm
      have e10 : H' 2 1 = 5 * H₀ 1 0 := (hH0_eq 1 0).symm
      have e11 : H' 2 2 = 5 * H₀ 1 1 := (hH0_eq 1 1).symm
      have expK : ∀ r c : Fin 2,
          (V 0 r * H₀ 0 0 + V 1 r * H₀ 1 0) * V 0 c +
          (V 0 r * H₀ 0 1 + V 1 r * H₀ 1 1) * V 1 c = K r c := fun r c => by
        simp [K, Matrix.mul_apply, Fin.sum_univ_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U₁, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal,
          hH'00, hH'01, hH'02, hH'10, hH'20]
      · rw [e00, e01, e10, e11]; linear_combination 5 * (expK 0 0).trans hK00
      · rw [e00, e01, e10, e11]; linear_combination 5 * (expK 0 1).trans hK01
      · rw [e00, e01, e10, e11]; linear_combination 5 * (expK 1 0).trans hK10
      · rw [e00, e01, e10, e11]; linear_combination 5 * (expK 1 1).trans hK11
  · -- Contradiction case: m = 5
    exfalso
    have hprime5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5 : ℤ).natAbs)
    have hs50_dvd : (5 : ℤ) ∣ s₅ 0 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH_r5 0 0)
      rw [hH00, hm5] at hq
      push_cast at hq
      have h2s : (5 : ℤ) ∣ 2 * (s₅ 0 * s₅ 0) := ⟨q + 1, by linarith⟩
      have hsq : (5 : ℤ) ∣ s₅ 0 * s₅ 0 :=
        (hprime5.dvd_mul.mp h2s).resolve_left (by intro ⟨r, hr⟩; omega)
      rcases hprime5.dvd_mul.mp hsq with h | h <;> exact h
    have hH01_dvd : (5 : ℤ) ∣ H 0 1 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH_r5 0 1)
      obtain ⟨t, ht⟩ := hs50_dvd
      exact ⟨2 * t * s₅ 1 - q, by rw [ht] at hq; linarith⟩
    have hH02_dvd : (5 : ℤ) ∣ H 0 2 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH_r5 0 2)
      obtain ⟨t, ht⟩ := hs50_dvd
      exact ⟨2 * t * s₅ 2 - q, by rw [ht] at hq; linarith⟩
    obtain ⟨k1, hk1⟩ := hH01_dvd
    obtain ⟨k2, hk2⟩ := hH02_dvd
    let E : Matrix (Fin 3) (Fin 3) ℤ :=
      !![1, -k1, -k2;
         0, 1, 0;
         0, 0, 1]
    have hE_det : E.det = 1 := by rw [Matrix.det_fin_three]; simp [E]
    let H' : Matrix (Fin 3) (Fin 3) ℤ := Eᵀ * H * E
    have hH'_sym : H'ᵀ = H' := by simp [H', Matrix.transpose_mul, Matrix.mul_assoc, hH_sym]
    have hH'00 : H' 0 0 = 5 := by
      simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00, hm5]
    have hH'01 : H' 0 1 = 0 := by
      simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00, hm5, hk1]
    have hH'02 : H' 0 2 = 0 := by
      simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00, hm5, hk2]
    have hH'10 : H' 1 0 = 0 := by
      have := congr_fun (congr_fun hH'_sym 0) 1; simpa [hH'01] using this
    have hH'20 : H' 2 0 = 0 := by
      have := congr_fun (congr_fun hH'_sym 0) 2; simpa [hH'02] using this
    have hH'_det : H'.det = 100 := by
      rw [show H' = Eᵀ * H * E from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        hE_det, hH_det]; norm_num
    let t₂ := Eᵀ.mulVec s₂
    have hH'_r2 : ∀ i j, H' i j ≡ t₂ i * t₂ j [ZMOD 2] := by
      intro i j
      have h := rank1_mod_cong H E s₂ (k := 1) (by intro a b; simpa [one_mul] using hH_r2 a b) i j
      simpa [one_mul, t₂, H'] using h
    have hprime2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2 : ℤ).natAbs)
    have ht20_odd : t₂ 0 % 2 = 1 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH'_r2 0 0)
      rw [hH'00] at hq
      have hpar : t₂ 0 % 2 = 0 ∨ t₂ 0 % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · exfalso
        have hsq : t₂ 0 * t₂ 0 = 2 * (q + 2) + 1 := by linarith
        set t0 := t₂ 0 / 2
        have hteq : t₂ 0 = 2 * t0 := by omega
        rw [hteq] at hsq
        have : (1 : ℤ) = 2 * (2 * t0 ^ 2 - q - 2) := by linarith
        omega
      · exact h1
    have h2_dvd_t21 : (2 : ℤ) ∣ t₂ 1 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH'_r2 0 1)
      rw [hH'01] at hq
      have hm : (2 : ℤ) ∣ t₂ 0 * t₂ 1 := ⟨q, by linarith⟩
      exact (hprime2.dvd_mul.mp hm).resolve_left (by intro ⟨r, hr⟩; omega)
    have h2_dvd_t22 : (2 : ℤ) ∣ t₂ 2 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH'_r2 0 2)
      rw [hH'02] at hq
      have hm : (2 : ℤ) ∣ t₂ 0 * t₂ 2 := ⟨q, by linarith⟩
      exact (hprime2.dvd_mul.mp hm).resolve_left (by intro ⟨r, hr⟩; omega)
    have h2_dvd_sub : ∀ i j : Fin 2, (2 : ℤ) ∣ H' i.succ j.succ := by
      intro i j
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hH'_r2 i.succ j.succ)
      have hi : (2 : ℤ) ∣ t₂ i.succ := by fin_cases i <;> assumption
      obtain ⟨qi, hqi⟩ := hi
      exact ⟨qi * t₂ j.succ - q, by rw [hqi] at hq; linarith⟩
    let K₀ : Matrix (Fin 2) (Fin 2) ℤ := fun i j => H' i.succ j.succ / 2
    have hK0_eq : ∀ i j : Fin 2, 2 * K₀ i j = H' i.succ j.succ := fun i j =>
      Int.mul_ediv_cancel' (h2_dvd_sub i j)
    have hK0_sym : K₀ᵀ = K₀ := by
      ext i j
      have h := congr_fun (congr_fun hH'_sym i.succ) j.succ
      simp only [Matrix.transpose_apply] at h ⊢
      have e1 := hK0_eq j i; have e2 := hK0_eq i j
      linarith
    have hK0_det : K₀.det = 5 := by
      have hd : H'.det = 5 * (H' 1 1 * H' 2 2 - H' 1 2 * H' 2 1) := by
        rw [Matrix.det_fin_three]; simp [hH'00, hH'01, hH'02, hH'10, hH'20]; ring
      have e11 : H' 1 1 = 2 * K₀ 0 0 := (hK0_eq 0 0).symm
      have e12 : H' 1 2 = 2 * K₀ 0 1 := (hK0_eq 0 1).symm
      have e21 : H' 2 1 = 2 * K₀ 1 0 := (hK0_eq 1 0).symm
      have e22 : H' 2 2 = 2 * K₀ 1 1 := (hK0_eq 1 1).symm
      rw [Matrix.det_fin_two]
      rw [hH'_det, e11, e12, e21, e22] at hd
      linarith
    have hK0_pos : ∀ w : Fin 2 → ℤ, w ≠ 0 → 0 < w ⬝ᵥ K₀.mulVec w := by
      intro w hw
      let w3 : Fin 3 → ℤ := ![0, w 0, w 1]
      have hw3_ne : w3 ≠ 0 := by
        intro h0; apply hw; ext i; fin_cases i
        · simpa [w3] using congr_fun h0 1
        · simpa [w3] using congr_fun h0 2
      have hEw3_ne : E.mulVec w3 ≠ 0 := by
        intro h0
        have hEu : IsUnit E.det := by rw [hE_det]; exact isUnit_one
        apply hw3_ne
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hEu] using congr_arg E⁻¹.mulVec h0
      have hpos3 : 0 < w3 ⬝ᵥ H'.mulVec w3 := by
        rw [show H' = Eᵀ * H * E from rfl, quad_cong_vec]
        exact hpos_H _ hEw3_ne
      have hrel : w3 ⬝ᵥ H'.mulVec w3 = 2 * (w ⬝ᵥ K₀.mulVec w) := by
        have e00 : H' 1 1 = 2 * K₀ 0 0 := (hK0_eq 0 0).symm
        have e01 : H' 1 2 = 2 * K₀ 0 1 := (hK0_eq 0 1).symm
        have e10 : H' 2 1 = 2 * K₀ 1 0 := (hK0_eq 1 0).symm
        have e11 : H' 2 2 = 2 * K₀ 1 1 := (hK0_eq 1 1).symm
        simp only [w3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Matrix.cons_val]
        rw [e00, e01, e10, e11]; ring
      linarith
    have hK00_pos : 0 < K₀ 0 0 := by
      have := hK0_pos ![1, 0] (fun h => by have := congr_fun h 0; norm_num at this)
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hK011_pos : 0 < K₀ 1 1 := by
      have := hK0_pos ![0, 1] (fun h => by have := congr_fun h 1; norm_num at this)
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    obtain ⟨V, hV_det, hp_pos, _, _, _, _, hp_bound⟩ :=
      binary_gauss_reduce K₀ hK0_sym hK00_pos hK011_pos (by rw [hK0_det]; norm_num)
    rw [hK0_det] at hp_bound
    have hp_le2 : (Vᵀ * K₀ * V) 0 0 ≤ 2 := by nlinarith
    let w2 : Fin 2 → ℤ := fun i => V i 0
    have hw2_ne : w2 ≠ 0 := by
      intro h0
      have : V.det = 0 := by
        rw [Matrix.det_fin_two]
        have e0 : V 0 0 = 0 := congr_fun h0 0
        have e1 : V 1 0 = 0 := congr_fun h0 1
        simp [e0, e1]
      simp [this] at hV_det
    let w3 : Fin 3 → ℤ := ![0, w2 0, w2 1]
    have hw3_ne : w3 ≠ 0 := by
      intro h0; apply hw2_ne; ext i; fin_cases i
      · simpa [w3] using congr_fun h0 1
      · simpa [w3] using congr_fun h0 2
    have hEw3_ne : E.mulVec w3 ≠ 0 := by
      intro h0
      have hEu : IsUnit E.det := by rw [hE_det]; exact isUnit_one
      apply hw3_ne
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hEu] using congr_arg E⁻¹.mulVec h0
    have hge := hmin_H (E.mulVec w3) hEw3_ne
    rw [← quad_cong_vec, show Eᵀ * H * E = H' from rfl] at hge
    have hrel : w3 ⬝ᵥ H'.mulVec w3 = 2 * ((Vᵀ * K₀ * V) 0 0) := by
      rw [← quad_col0_two]
      change w3 ⬝ᵥ H'.mulVec w3 = 2 * (w2 ⬝ᵥ K₀.mulVec w2)
      have e00 : H' 1 1 = 2 * K₀ 0 0 := (hK0_eq 0 0).symm
      have e01 : H' 1 2 = 2 * K₀ 0 1 := (hK0_eq 0 1).symm
      have e10 : H' 2 1 = 2 * K₀ 1 0 := (hK0_eq 1 0).symm
      have e11 : H' 2 2 = 2 * K₀ 1 1 := (hK0_eq 1 1).symm
      simp only [w3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Matrix.cons_val]
      rw [e00, e01, e10, e11]; ring
    rw [hH00, hm5] at hge
    omega

/-! ### Part 3: Ankeny `det = 100` Gram Matrix Construction (Zero Squarefree Descent) -/

private lemma modEq_coprime_left {a b m : ℕ} (h : a ≡ b [MOD m]) :
    a.Coprime m ↔ b.Coprime m := by
  change Nat.gcd a m = 1 ↔ Nat.gcd b m = 1
  rw [Nat.ModEq] at h
  rw [Nat.gcd_comm a m, Nat.gcd_rec m a, h, ← Nat.gcd_rec m b, Nat.gcd_comm m b]

private lemma gram_mod8_ne3 (M q b c x y z : ℤ)
    (hM : M % 8 = 7) (hq : q % 4 = 1) (hb : b % 2 = 1) (hc : c % 4 = 2) :
    (M * x ^ 2 + 10 * q * y ^ 2 + 10 * c * z ^ 2 + 20 * x * z + 20 * b * y * z) % 8 ≠ 3 := by
  have hx_par : x = 2 * (x / 2) ∨ x = 2 * (x / 2) + 1 := by omega
  have hy_par : y = 2 * (y / 2) ∨ y = 2 * (y / 2) + 1 := by omega
  have hz_par : z = 2 * (z / 2) ∨ z = 2 * (z / 2) + 1 := by omega
  set x₀ := x / 2; set y₀ := y / 2; set z₀ := z / 2
  have hq_eq : q = 4 * (q / 4) + 1 := by omega
  have hb_eq : b = 2 * (b / 2) + 1 := by omega
  have hc_eq : c = 4 * (c / 4) + 2 := by omega
  set kq := q / 4; set kb := b / 2; set kc := c / 4
  have hodd_sq : ∀ t : ℤ, (2 * t + 1) ^ 2 % 8 = 1 := fun t => by
    have h : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    have hev : 2 ∣ t * (t + 1) := by
      set t0 := t / 2
      rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with ht | ht
      · have ht0 : t = 2 * t0 := by omega
        exact ⟨t0 * (t + 1), by rw [ht0]; ring⟩
      · have ht0 : t + 1 = 2 * (t0 + 1) := by omega
        exact ⟨t * (t0 + 1), by rw [ht0]; ring⟩
    obtain ⟨u, hu⟩ := hev
    rw [h, hu]; omega
  rcases hx_par with hx | hx
  · rw [hx, show M * (2 * x₀) ^ 2 + 10 * q * y ^ 2 + 10 * c * z ^ 2 +
      20 * (2 * x₀) * z + 20 * b * y * z =
      2 * (2 * M * x₀ ^ 2 + 5 * q * y ^ 2 + 5 * c * z ^ 2 +
        20 * x₀ * z + 10 * b * y * z) by ring]
    omega
  · have h1 : (M * (2 * x₀ + 1) ^ 2) % 8 = 7 := by
      rw [Int.mul_emod, hM, hodd_sq x₀]; norm_num
    rw [hx, hq_eq, hb_eq, hc_eq]
    rcases hy_par with hy | hy <;> rcases hz_par with hz | hz
    · rw [hy, hz, show M * (2 * x₀ + 1) ^ 2 + 10 * (4 * kq + 1) * (2 * y₀) ^ 2 +
        10 * (4 * kc + 2) * (2 * z₀) ^ 2 + 20 * (2 * x₀ + 1) * (2 * z₀) +
        20 * (2 * kb + 1) * (2 * y₀) * (2 * z₀) =
        M * (2 * x₀ + 1) ^ 2 + 8 * (20 * kq * y₀ ^ 2 + 5 * y₀ ^ 2 + 20 * kc * z₀ ^ 2 +
          10 * z₀ ^ 2 + 10 * x₀ * z₀ + 5 * z₀ + 20 * kb * y₀ * z₀ + 10 * y₀ * z₀) by ring]
      omega
    · rw [hy, hz, show M * (2 * x₀ + 1) ^ 2 + 10 * (4 * kq + 1) * (2 * y₀) ^ 2 +
        10 * (4 * kc + 2) * (2 * z₀ + 1) ^ 2 + 20 * (2 * x₀ + 1) * (2 * z₀ + 1) +
        20 * (2 * kb + 1) * (2 * y₀) * (2 * z₀ + 1) =
        M * (2 * x₀ + 1) ^ 2 + 8 * (20 * kq * y₀ ^ 2 + 5 * y₀ ^ 2 +
          5 * kc * (2 * z₀ + 1) ^ 2 + 10 * z₀ ^ 2 + 10 * z₀ +
          10 * x₀ * z₀ + 5 * x₀ + 5 * z₀ + 5 * (2 * kb + 1) * y₀ * (2 * z₀ + 1) + 5) by ring]
      omega
    · have hyq := hodd_sq y₀
      rw [hy, hz, show M * (2 * x₀ + 1) ^ 2 + 10 * (4 * kq + 1) * (2 * y₀ + 1) ^ 2 +
        10 * (4 * kc + 2) * (2 * z₀) ^ 2 + 20 * (2 * x₀ + 1) * (2 * z₀) +
        20 * (2 * kb + 1) * (2 * y₀ + 1) * (2 * z₀) =
        M * (2 * x₀ + 1) ^ 2 + 2 * (2 * y₀ + 1) ^ 2 +
        8 * (5 * kq * (2 * y₀ + 1) ^ 2 + (2 * y₀ + 1) ^ 2 + 20 * kc * z₀ ^ 2 +
          10 * z₀ ^ 2 + 10 * x₀ * z₀ + 5 * z₀ + 5 * (2 * kb + 1) * (2 * y₀ + 1) * z₀) by ring]
      omega
    · have hyq := hodd_sq y₀
      rw [hy, hz, show M * (2 * x₀ + 1) ^ 2 + 10 * (4 * kq + 1) * (2 * y₀ + 1) ^ 2 +
        10 * (4 * kc + 2) * (2 * z₀ + 1) ^ 2 + 20 * (2 * x₀ + 1) * (2 * z₀ + 1) +
        20 * (2 * kb + 1) * (2 * y₀ + 1) * (2 * z₀ + 1) =
        M * (2 * x₀ + 1) ^ 2 + 2 * (2 * y₀ + 1) ^ 2 + 4 +
        8 * (5 * kq * (2 * y₀ + 1) ^ 2 + (2 * y₀ + 1) ^ 2 +
          5 * kc * (2 * z₀ + 1) ^ 2 + 10 * z₀ ^ 2 + 10 * z₀ +
          10 * x₀ * z₀ + 5 * x₀ + 5 * z₀ +
          5 * kb * (2 * y₀ + 1) * (2 * z₀ + 1) + 10 * y₀ * z₀ + 5 * y₀ + 5 * z₀ + 7) by ring]
      omega

/-- **Dickson's Regularity Theorem for `2X² + 5Y² + 10Z²` on `M ≡ 7 (mod 40)`**:
Every natural number `M` with `M % 8 = 7` and `M % 5 = 2` is unconditionally represented
as `2 * X ^ 2 + 5 * Y ^ 2 + 10 * Z ^ 2` with `X, Y, Z : ℤ`. -/
theorem dickson_2_5_10_of_mod_40 (M : ℕ) (h8 : M % 8 = 7) (h5 : M % 5 = 2) :
    ∃ X Y Z : ℤ, 2 * X ^ 2 + 5 * Y ^ 2 + 10 * Z ^ 2 = (M : ℤ) := by
  have hM7 : 7 ≤ M := by omega
  have hM4 : M % 4 = 3 := by omega
  have hM10 : M % 10 = 7 := by omega
  have hM_odd : Odd M := Nat.odd_iff.mpr (by omega)
  let rM : ℕ := (3 * M - 1) / 10
  have h10rM : 10 * rM + 1 = 3 * M := by omega
  have hcop_4M : (4 : ℕ).Coprime M := by
    have h2 : (2 : ℕ).Coprime M := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
    simpa using h2.pow_left 2
  let crt := Nat.chineseRemainder hcop_4M 1 rM
  let a₀ : ℕ := crt.val
  have ha0_4 : a₀ % 4 = 1 := by
    have h : a₀ % 4 = 1 % 4 := crt.property.1
    omega
  have ha0_M : a₀ ≡ rM [MOD M] := crt.property.2
  have hcop_a0_4 : a₀.Coprime 4 := by
    have h2 : (2 : ℕ).Coprime a₀ := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : a₀ % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
    simpa using h2.symm.pow_right 2
  have hcop_a0_M : a₀.Coprime M := by
    refine (modEq_coprime_left ha0_M).mpr ?_
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have hg1 : Nat.gcd rM M ∣ rM := Nat.gcd_dvd_left rM M
    have hg2 : Nat.gcd rM M ∣ M := Nat.gcd_dvd_right rM M
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hg1 10)).mp
      (by rw [h10rM]; exact dvd_mul_of_dvd_right hg2 3)
  have hcop_a0_4M : a₀.Coprime (4 * M) := hcop_a0_4.mul_right hcop_a0_M
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq M (by omega) hcop_a0_4M
  have hq4 : q % 4 = 1 := by
    have h : q % 4 = a₀ % 4 := hq_mod.of_dvd (show 4 ∣ 4 * M from ⟨M, rfl⟩)
    omega
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hq_mod_M : q ≡ rM [MOD M] :=
    (hq_mod.of_dvd (show M ∣ 4 * M from ⟨4, by ring⟩)).trans ha0_M
  have hM_dvd_10q1 : M ∣ 10 * q + 1 := by
    have h1 : 10 * q + 1 ≡ 10 * rM + 1 [MOD M] := (hq_mod_M.mul_left 10).add_right 1
    rw [h10rM] at h1
    have hmod0 : (10 * q + 1) % M = (3 * M) % M := h1
    exact Nat.dvd_of_mod_eq_zero (by simpa using hmod0)
  obtain ⟨k_nat, hk_nat⟩ := hM_dvd_10q1
  have hk4 : k_nat % 4 = 1 := by
    have hprod : (M * k_nat) % 4 = (10 * q + 1) % 4 := by rw [← hk_nat]
    rw [Nat.mul_mod, hM4] at hprod
    omega
  have h10q_mod_neg1 : (10 * (q : ℤ)) ≡ -1 [ZMOD (M : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(k_nat : ℤ), ?_⟩
    have hkz : 10 * (q : ℤ) + 1 = (M : ℤ) * (k_nat : ℤ) := by exact_mod_cast hk_nat
    linarith
  have hj_2M : jacobiSym (2 : ℤ) M = 1 := by
    rw [jacobiSym.at_two hM_odd, ZMod.χ₈_nat_mod_eight, h8]; decide
  have hj_5M : jacobiSym (5 : ℤ) M = -1 := by
    have hqr := (jacobiSym.quadratic_reciprocity_one_mod_four' hM_odd (by decide : 5 % 4 = 1)).symm
    simp only [Nat.cast_ofNat] at hqr
    rw [hqr]
    have hM5z : (M : ℤ) ≡ 2 [ZMOD (5 : ℤ)] := by
      rw [Int.modEq_iff_dvd]; omega
    rw [jacobiSym.mod_left' hM5z, jacobiSym.at_two (by decide : Odd 5), ZMod.χ₈_nat_mod_eight]
    decide
  have hj_10M : jacobiSym (10 : ℤ) M = -1 := by
    rw [show (10 : ℤ) = 2 * 5 by norm_num, jacobiSym.mul_left, hj_2M, hj_5M]; norm_num
  have hj_qM : jacobiSym (q : ℤ) M = 1 := by
    have hprod : jacobiSym (10 : ℤ) M * jacobiSym (q : ℤ) M = -1 := by
      rw [← jacobiSym.mul_left, jacobiSym.mod_left' h10q_mod_neg1,
        jacobiSym.at_neg_one hM_odd, ZMod.χ₄_nat_mod_four, hM4]
      decide
    rw [hj_10M] at hprod; linarith
  have hj_negM_q : jacobiSym (-(M : ℤ)) q = 1 := by
    rw [show (-(M : ℤ)) = (-1 : ℤ) * (M : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_mod_four, hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hM_odd hq4, hj_qM]
    decide
  have : Fact q.Prime := ⟨hq_prime⟩
  have hM_ne0 : ((M : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hd : (q : ℤ) ∣ (M : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
    have hd_n : q ∣ M := by exact_mod_cast hd
    have := Nat.le_of_dvd (by omega) hd_n
    omega
  have hnegM_ne0 : ((-(M : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    apply hM_ne0
    have : ((-(M : ℤ) : ℤ) : ZMod q) = -((M : ℤ) : ZMod q) := by push_cast; ring
    rw [this] at h0; exact neg_eq_zero.mp h0
  have hsq : IsSquare ((-(M : ℤ) : ℤ) : ZMod q) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hj_negM_q
    exact (legendreSym.eq_one_iff q hnegM_ne0).mp hj_negM_q
  obtain ⟨r, hr⟩ := hsq
  let b₀ : ZMod q := r * (M : ZMod q)⁻¹
  let b : ℤ := if b₀.val % 2 = 1 then (b₀.val : ℤ) else (b₀.val : ℤ) + (q : ℤ)
  have hb_odd : b % 2 = 1 := by
    have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    by_cases h : b₀.val % 2 = 1 <;> simp only [b, h, ↓reduceIte] <;> omega
  have hq_dvd_Mb2_1 : (q : ℤ) ∣ (M : ℤ) * b ^ 2 + 1 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    have hb_z : (b : ZMod q) = b₀ := by
      by_cases h : b₀.val % 2 = 1 <;> simp [b, h]
    push_cast
    rw [hb_z]
    have hMne : (M : ZMod q) ≠ 0 := by simpa using hM_ne0
    have hr2 : r * r = -(M : ZMod q) := by simpa using hr.symm
    have hb2 : (M : ZMod q) * b₀ ^ 2 = -1 := by
      dsimp only [b₀]
      calc (M : ZMod q) * (r * (M : ZMod q)⁻¹) ^ 2
          = (M : ZMod q) * (r * r) * ((M : ZMod q)⁻¹ * (M : ZMod q)⁻¹) := by ring
        _ = -(M : ZMod q) * ((M : ZMod q) * (M : ZMod q)⁻¹) * (M : ZMod q)⁻¹ := by
              rw [hr2]; ring
        _ = -(M : ZMod q) * 1 * (M : ZMod q)⁻¹ := by rw [mul_inv_cancel₀ hMne]
        _ = -1 := by rw [mul_one, neg_mul, mul_inv_cancel₀ hMne]
    rw [hb2]; ring
  have hk_eq : (M : ℤ) * (k_nat : ℤ) = 10 * (q : ℤ) + 1 := by
    have hc : ((M * k_nat : ℕ) : ℤ) = ((10 * q + 1 : ℕ) : ℤ) := by exact_mod_cast hk_nat.symm
    push_cast at hc; exact hc
  have hq_dvd_b2k : (q : ℤ) ∣ b ^ 2 + (k_nat : ℤ) := by
    have hcop_qM : IsCoprime (q : ℤ) (M : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hq_prime.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
    refine hcop_qM.dvd_of_dvd_mul_left ?_
    have hEq : (M : ℤ) * (b ^ 2 + (k_nat : ℤ)) = ((M : ℤ) * b ^ 2 + 1) + 10 * (q : ℤ) := by
      linarith
    rw [hEq]
    exact dvd_add hq_dvd_Mb2_1 (dvd_mul_left (q : ℤ) 10)
  obtain ⟨c, hc⟩ := hq_dvd_b2k
  have hc4 : c % 4 = 2 := by
    have hb4 : b ^ 2 % 4 = 1 := by
      have : b % 4 = 1 ∨ b % 4 = 3 := by omega
      rcases this with h | h <;> (rw [sq, Int.mul_emod, h]; norm_num)
    have hqc_eq : (q : ℤ) * c = b ^ 2 + (k_nat : ℤ) := by linarith
    have hqc4 : ((q : ℤ) * c) % 4 = 2 := by
      rw [hqc_eq, Int.add_emod, hb4, show (k_nat : ℤ) % 4 = 1 by omega]; norm_num
    rw [Int.mul_emod, show (q : ℤ) % 4 = 1 by omega, one_mul, Int.emod_emod] at hqc4
    exact hqc4
  let G : Matrix (Fin 3) (Fin 3) ℤ :=
    !![(M : ℤ), 0, 10;
       0, 10 * (q : ℤ), 10 * b;
       10, 10 * b, 10 * c]
  have hG_sym : Gᵀ = G := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hG_det : G.det = 100 := by
    rw [Matrix.det_fin_three]
    simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hqc : (q : ℤ) * c - b ^ 2 = (k_nat : ℤ) := by linarith
    linear_combination 100 * ((M : ℤ) * hqc + hk_eq)
  have hG_pos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v := by
    intro v hv
    have hMz : (0 : ℤ) < (M : ℤ) := by omega
    have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_prime.pos
    have hqc : (q : ℤ) * c - b ^ 2 = (k_nat : ℤ) := by linarith
    have hid : (M : ℤ) * (q : ℤ) * (v ⬝ᵥ G.mulVec v) =
        (q : ℤ) * ((M : ℤ) * v 0 + 10 * v 2) ^ 2 +
        10 * (M : ℤ) * ((q : ℤ) * v 1 + b * v 2) ^ 2 +
        10 * (v 2) ^ 2 := by
      simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination 10 * (v 2) ^ 2 * ((M : ℤ) * hqc + hk_eq)
    have hstrict : 0 < (q : ℤ) * ((M : ℤ) * v 0 + 10 * v 2) ^ 2 +
        10 * (M : ℤ) * ((q : ℤ) * v 1 + b * v 2) ^ 2 +
        10 * (v 2) ^ 2 := by
      have hs1 : 0 ≤ (q : ℤ) * ((M : ℤ) * v 0 + 10 * v 2) ^ 2 :=
        mul_nonneg (le_of_lt hqz) (sq_nonneg _)
      have hs2 : 0 ≤ 10 * (M : ℤ) * ((q : ℤ) * v 1 + b * v 2) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hs3 : 0 ≤ 10 * (v 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      by_cases hv2 : v 2 = 0
      · by_cases hv1 : v 1 = 0
        · have hv0 : v 0 ≠ 0 := by
            intro h0; apply hv; ext i; fin_cases i
            · exact h0
            · exact hv1
            · exact hv2
          have ht1 : 0 < (q : ℤ) * ((M : ℤ) * v 0 + 10 * v 2) ^ 2 := by
            rw [hv2]; simp only [mul_zero, add_zero]
            exact mul_pos hqz (sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hMz) hv0))
          linarith
        · have ht2 : 0 < 10 * (M : ℤ) * ((q : ℤ) * v 1 + b * v 2) ^ 2 := by
            rw [hv2]; simp only [mul_zero, add_zero]
            exact mul_pos (by linarith) (sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hqz) hv1))
          linarith
      · have ht3 : 0 < 10 * (v 2) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hv2)
        linarith
    have hMq_pos : 0 < (M : ℤ) * (q : ℤ) := mul_pos hMz hqz
    nlinarith [hid, hstrict, hMq_pos]
  have hG_r2 : ∀ i j, G i j ≡ (![1, 0, 0] : Fin 3 → ℤ) i * (![1, 0, 0] : Fin 3 → ℤ) j [ZMOD 2] := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [G, Int.modEq_iff_dvd]
    · exact ⟨-((M : ℤ) / 2), by omega⟩
    · exact ⟨5 * (q : ℤ), by ring⟩
    · exact ⟨5 * b, by ring⟩
    · exact ⟨5 * b, by ring⟩
    · exact ⟨5 * c, by ring⟩
  have hG_r5 : ∀ i j, G i j ≡ 2 * (![1, 0, 0] : Fin 3 → ℤ) i * (![1, 0, 0] : Fin 3 → ℤ) j [ZMOD 5] := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [G, Int.modEq_iff_dvd]
    · exact ⟨-((M : ℤ) / 5), by omega⟩
    · exact ⟨2 * (q : ℤ), by ring⟩
    · exact ⟨2 * b, by ring⟩
    · exact ⟨2 * b, by ring⟩
    · exact ⟨2 * c, by ring⟩
  have hG_mod8 : ∀ v : Fin 3 → ℤ, (v ⬝ᵥ G.mulVec v) % 8 ≠ 3 := by
    intro v
    have hv_eq : v ⬝ᵥ G.mulVec v =
        (M : ℤ) * (v 0) ^ 2 + 10 * (q : ℤ) * (v 1) ^ 2 + 10 * c * (v 2) ^ 2 +
        20 * v 0 * v 2 + 20 * b * v 1 * v 2 := by
      simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hv_eq]
    exact gram_mod8_ne3 (M : ℤ) (q : ℤ) b c (v 0) (v 1) (v 2)
      (by omega) (by omega) hb_odd hc4
  obtain ⟨P, hP_det, hP_eq⟩ :=
    genus_2_5_10_represents_diag G hG_sym hG_pos hG_det ![1, 0, 0] ![1, 0, 0] hG_r2 hG_r5 hG_mod8
  have hP_unit : IsUnit P.det := by
    have : P.det = 1 ∨ P.det = -1 := by omega
    exact Int.isUnit_iff.mpr this
  let y : Fin 3 → ℤ := P⁻¹.mulVec ![1, 0, 0]
  have hPy : P.mulVec y = ![1, 0, 0] := by
    simp [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP_unit]
  refine ⟨y 0, y 1, y 2, ?_⟩
  have hM_eval : (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ G.mulVec ![1, 0, 0] = (M : ℤ) := by
    simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdiag : ∀ w : Fin 3 → ℤ,
      2 * w 0 ^ 2 + 5 * w 1 ^ 2 + 10 * w 2 ^ 2 = w ⬝ᵥ (Matrix.diagonal ![2, 5, 10]).mulVec w := by
    intro w; simp [Matrix.diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sq]; ring
  calc 2 * y 0 ^ 2 + 5 * y 1 ^ 2 + 10 * y 2 ^ 2
      = y ⬝ᵥ (Matrix.diagonal ![2, 5, 10]).mulVec y := hdiag y
    _ = y ⬝ᵥ (Pᵀ * G * P).mulVec y := by rw [hP_eq]
    _ = (P.mulVec y) ⬝ᵥ G.mulVec (P.mulVec y) := quad_cong_vec G P y
    _ = (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ G.mulVec ![1, 0, 0] := by rw [hPy]
    _ = (M : ℤ) := hM_eval

end DicksonRegular2510
