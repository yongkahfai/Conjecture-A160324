module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-!
# Gauss's Eureka Theorem via Ankeny's 1957 Geometry-of-Numbers Proof

Proves `gauss_eureka`: every natural number `Q` is a sum of three triangular numbers
`a * (a - 1) / 2 + b * (b - 1) / 2 + c * (c - 1) / 2`, using:
1. Unimodular reduction of positive-definite symmetric `2 × 2` matrices of determinant `1`.
2. Minkowski's convex body theorem on `3 × 3` unimodular positive-definite forms to find a
   vector of norm `1`.
3. Orthogonal complement splitting over `ℤ` (PID) to diagonalize any unimodular `3 × 3`
   positive-definite symmetric matrix to `I₃` over `ℤ`.
4. Ankeny's 1957 auxiliary prime `q` (via Dirichlet's theorem on primes in AP + CRT + Jacobi
   reciprocity) to represent every squarefree `m ≡ 3 (mod 8)` as a sum of three squares.
5. Square-factor descent for all `N ≡ 3 (mod 8)` and specialization to `N = 8 * Q + 3`.
-/

@[expose] public section

namespace GaussEureka

open Matrix MeasureTheory

/-! ### Part 1: Unimodular reduction of `2 × 2` symmetric forms -/

private lemma det_two_eq (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  simp [Matrix.det_fin_two]

private lemma unimodular_two_aux :
    ∀ n : ℕ, ∀ B : Matrix (Fin 2) (Fin 2) ℤ,
      2 * (B 0 0 + B 1 1).toNat + (if B 0 0 > B 1 1 then 1 else 0) = n →
      B 0 1 = B 1 0 →
      0 < B 0 0 → 0 < B 1 1 →
      B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 →
      ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det.natAbs = 1 ∧ Uᵀ * B * U = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hn hsym ha hc hdet
    set a := B 0 0
    set b := B 0 1
    set c := B 1 1
    have hb_eq : B 1 0 = b := hsym.symm
    have hdet' : a * c - b * b = 1 := by simpa [a, b, c, hb_eq] using hdet
    by_cases hswap : a > c
    · let S : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
      let B' : Matrix (Fin 2) (Fin 2) ℤ := Sᵀ * B * S
      have hB'00 : B' 0 0 = c := by
        simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, c]
      have hB'11 : B' 1 1 = a := by
        simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, a]
      have hB'01 : B' 0 1 = b := by
        simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, hb_eq]
      have hB'10 : B' 1 0 = b := by
        simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, b]
      have hlt : 2 * (B' 0 0 + B' 1 1).toNat + (if B' 0 0 > B' 1 1 then 1 else 0) < n := by
        rw [hB'00, hB'11]
        have hnot : ¬ (c > a) := by omega
        simp only [hnot, hswap, ↓reduceIte] at hn ⊢
        omega
      obtain ⟨U', hU'det, hU'eq⟩ :=
        ih _ hlt B' rfl (by rw [hB'01, hB'10]) (by omega) (by omega)
          (by rw [hB'00, hB'11, hB'01, hB'10]; linarith)
      refine ⟨S * U', ?_, ?_⟩
      · have hSdet : S.det = -1 := by simp [S, Matrix.det_fin_two]
        rw [Matrix.det_mul, hSdet, neg_one_mul, Int.natAbs_neg]
        exact hU'det
      · calc
          (S * U')ᵀ * B * (S * U') = U'ᵀ * (Sᵀ * B * S) * U' := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := hU'eq
    · have hac : a ≤ c := le_of_not_gt hswap
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by nlinarith
        have hc1 : c = 1 := by nlinarith
        refine ⟨1, by simp, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [a, b, c, ha1, hc1, hb0, hb_eq]
      · have h2b : a < 2 * |b| := by
          by_contra hle
          push Not at hle
          have hsq : 4 * b * b ≤ a * a := by
            have h1 : (2 * |b|) ^ 2 ≤ a ^ 2 :=
              pow_le_pow_left₀ (by positivity) hle 2
            have habs : |b| ^ 2 = b ^ 2 := sq_abs b
            nlinarith
          have hb_pos : 1 ≤ b * b := by
            rcases lt_or_gt_of_ne hb0 with hlt | hgt <;> nlinarith
          nlinarith
        let s : ℤ := if 0 < b then -1 else 1
        have hsb : s * b = -|b| := by
          by_cases hbp : 0 < b
          · simp [s, hbp, abs_of_pos hbp]
          · have hbn : b < 0 := lt_of_le_of_ne (le_of_not_gt hbp) hb0
            simp [s, hbp, abs_of_neg hbn]
        have hs2 : s * s = 1 := by by_cases hbp : 0 < b <;> simp [s, hbp]
        let E : Matrix (Fin 2) (Fin 2) ℤ := !![1, s; 0, 1]
        let B' : Matrix (Fin 2) (Fin 2) ℤ := Eᵀ * B * E
        have hB'00 : B' 0 0 = a := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a]
        have hB'01 : B' 0 1 = s * a + b := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a, b]
          ring
        have hB'10 : B' 1 0 = s * a + b := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a, b, hb_eq]
        have hB'11 : B' 1 1 = a + 2 * s * b + c := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, hb_eq]
          have : s ^ 2 = 1 := by rw [sq]; exact hs2
          linear_combination a * this
        have hdetB' : B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0 = 1 := by
          rw [hB'00, hB'11, hB'01, hB'10]
          linear_combination hdet' - a * a * hs2
        have hB'11_pos : 0 < B' 1 1 := by
          by_contra hle
          push Not at hle
          have hB'00_pos : 0 < B' 0 0 := by rw [hB'00]; exact ha
          have h1 : B' 0 0 * B' 1 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hB'00_pos) hle
          have hsq : 0 ≤ B' 0 1 * B' 1 0 := by rw [hB'10, ← hB'01]; exact mul_self_nonneg _
          linarith
        have hB'11_lt : B' 1 1 < c := by
          rw [hB'11]
          linarith
        have hlt : 2 * (B' 0 0 + B' 1 1).toNat + (if B' 0 0 > B' 1 1 then 1 else 0) < n := by
          rw [hB'00]
          simp only [hswap, ↓reduceIte] at hn
          split_ifs <;> omega
        obtain ⟨U', hU'det, hU'eq⟩ :=
          ih _ hlt B' rfl (by rw [hB'01, hB'10]) (by rw [hB'00]; exact ha) hB'11_pos hdetB'
        refine ⟨E * U', ?_, ?_⟩
        · have hEdet : E.det = 1 := by simp [E, Matrix.det_fin_two]
          rw [Matrix.det_mul, hEdet, one_mul]
          exact hU'det
        · calc
            (E * U')ᵀ * B * (E * U') = U'ᵀ * (Eᵀ * B * E) * U' := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = 1 := hU'eq

theorem unimodular_two_exists_orthonormal (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : Bᵀ = B) (ha : 0 < B 0 0) (hc : 0 < B 1 1) (hdet : B.det = 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det.natAbs = 1 ∧ Uᵀ * B * U = 1 := by
  have h01 : B 0 1 = B 1 0 := by
    have := congr_fun (congr_fun hsym 1) 0
    simpa [Matrix.transpose_apply] using this
  have hdet' : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by rwa [det_two_eq] at hdet
  exact unimodular_two_aux _ B rfl h01 ha hc hdet'

/-! ### Part 2: Minkowski convex body step for `3 × 3` unimodular forms -/

theorem unimodular_three_exists_unit
    (A : Matrix (Fin 3) (Fin 3) ℤ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hLdet : |L.det| = 1)
    (hgram : ∀ v : Fin 3 → ℤ,
      ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) = ∑ i : Fin 3, (L.mulVec (fun j => (v j : ℝ)) i) ^ 2) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ v ⬝ᵥ A.mulVec v = 1 := by
  have hdet_ne : L.det ≠ 0 := fun h0 => by simp [h0] at hLdet
  have hunit : IsUnit L.det := isUnit_iff_ne_zero.mpr hdet_ne
  let eL : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' L) (Matrix.toLin' L⁻¹)
      (LinearMap.ext fun x => funext fun i => by
        have h : (L * L⁻¹).mulVec x i = x i := by
          rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using h)
      (LinearMap.ext fun x => funext fun i => by
        have h : (L⁻¹ * L).mulVec x i = x i := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using h)
  let b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := (Pi.basisFun ℝ (Fin 3)).map eL
  have hmat : Matrix.of b = Lᵀ := by
    ext j i
    simp [b, eL, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.basisFun_apply,
      Matrix.transpose_apply, Pi.single_apply]
  let Λ : AddSubgroup (Fin 3 → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  let F : Set (Fin 3 → ℝ) := ZSpan.fundamentalDomain b
  have hfund : IsAddFundamentalDomain Λ F volume := ZSpan.isAddFundamentalDomain' b volume
  have hF_vol : volume F = 1 := by
    rw [show F = ZSpan.fundamentalDomain b from rfl, ZSpan.volume_fundamentalDomain, hmat,
      Matrix.det_transpose, hLdet, ENNReal.ofReal_one]
  let s : Set (Fin 3 → ℝ) :=
    (WithLp.toLp 2) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    change WithLp.toLp 2 (-x) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)
    have hx' : ‖WithLp.toLp 2 x‖ < Real.sqrt 2 := by simpa [s, Metric.mem_ball, dist_zero_right] using hx
    rw [Metric.mem_ball, dist_zero_right]
    have hneg : WithLp.toLp 2 (-x) = -WithLp.toLp 2 x := rfl
    rw [hneg, norm_neg]
    exact hx'
  have hs_conv : Convex ℝ s :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)).linear_preimage
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hs_vol : volume s = ENNReal.ofReal (Real.sqrt 2) ^ 3 *
      ENNReal.ofReal (Real.sqrt Real.pi ^ 3 / Real.Gamma (3 / 2 + 1)) := by
    have hmp := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2))
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
    rw [show s = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2) from rfl, hmp]
    simpa using EuclideanSpace.volume_ball (Fin 3) (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)
  have hvol_gt : volume F * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF_vol, one_mul, hs_vol, Module.finrank_pi, Fintype.card_fin]
    have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num)]
      have hhalf : ((3 : ℝ) / 2) = 1 / 2 + 1 := by norm_num
      rw [hhalf, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hball_val : Real.sqrt 2 ^ 3 * (Real.sqrt Real.pi ^ 3 / Real.Gamma (3 / 2 + 1)) =
        8 * Real.sqrt 2 * Real.pi / 3 := by
      rw [hgamma]
      have hpi2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
      have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [ne_of_gt hsqpi_pos]
      nlinarith
    have hgt_real : (8 : ℝ) < 8 * Real.sqrt 2 * Real.pi / 3 := by
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hsq2_gt : (1.4 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith
    rw [← ENNReal.ofReal_pow (le_of_lt hsq2_pos),
      ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hsq2_pos) 3), hball_val]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt_real
  have : Countable Λ := by
    have hsurj : Function.Surjective (fun v : Fin 3 → ℤ =>
        (⟨∑ i : Fin 3, v i • b i, Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ (v i) (Submodule.subset_span ⟨i, rfl⟩)⟩ : Λ)) := by
      rintro ⟨y, hy⟩
      have hy' : y ∈ Submodule.span ℤ (Set.range b) := hy
      rw [Submodule.mem_span_range_iff_exists_fun] at hy'
      obtain ⟨v, hv⟩ := hy'
      exact ⟨v, Subtype.ext hv⟩
    exact hsurj.countable
  obtain ⟨x, hx_ne, hx_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hs_symm hs_conv hvol_gt
  have hx_span : (x : Fin 3 → ℝ) ∈ Submodule.span ℤ (Set.range b) := x.property
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
  obtain ⟨v, hv_eq⟩ := hx_span
  have hLv_eq : L.mulVec (fun j => (v j : ℝ)) = (x : Fin 3 → ℝ) := by
    rw [← hv_eq]
    ext i
    simp [b, eL, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.basisFun_apply, mul_comm]
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hx_ne
    apply Subtype.ext
    change (x : Fin 3 → ℝ) = 0
    rw [← hv_eq, h0]
    simp
  have hnorm_lt : ∑ i : Fin 3, (L.mulVec (fun j => (v j : ℝ)) i) ^ 2 < 2 := by
    rw [hLv_eq]
    have hx_ball : ‖WithLp.toLp 2 (x : Fin 3 → ℝ)‖ < Real.sqrt 2 := by
      simpa [s, Metric.mem_ball, dist_zero_right] using hx_mem
    have hsq : ‖WithLp.toLp 2 (x : Fin 3 → ℝ)‖ ^ 2 < (Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ hx_ball (norm_nonneg _) (by norm_num)
    rw [Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hquad_pos : 0 < ∑ i : Fin 3, (L.mulVec (fun j => (v j : ℝ)) i) ^ 2 := by
    have hLv_ne : L.mulVec (fun j => (v j : ℝ)) ≠ 0 := by
      intro h0
      have hv_real : (fun j : Fin 3 => (v j : ℝ)) = 0 := by
        have hmul := congr_arg L⁻¹.mulVec h0
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hmul
      apply hv_ne
      ext j
      have hj : (v j : ℝ) = 0 := by simpa using congr_fun hv_real j
      exact_mod_cast hj
    obtain ⟨i, hi⟩ : ∃ i, L.mulVec (fun j => (v j : ℝ)) i ≠ 0 := Function.ne_iff.mp hLv_ne
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hlt2 : v ⬝ᵥ A.mulVec v < 2 := by
    have : ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) < (2 : ℝ) := by rw [hgram v]; exact hnorm_lt
    exact_mod_cast this
  have hgt0 : 0 < v ⬝ᵥ A.mulVec v := by
    have : (0 : ℝ) < ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) := by rw [hgram v]; exact hquad_pos
    exact_mod_cast this
  exact ⟨v, hv_ne, by omega⟩

/-! ### Part 3: Unimodular `3 × 3` symmetric forms are equivalent to `I₃` over `ℤ` -/

private lemma int_eq_one_or_neg_one_of_natAbs_eq_one {z : ℤ} (h : z.natAbs = 1) :
    z = 1 ∨ z = -1 := by omega

private lemma int_natAbs_eq_one_of_isUnit {z : ℤ} (h : IsUnit z) : z.natAbs = 1 := by
  rcases Int.isUnit_iff.mp h with rfl | rfl <;> rfl

theorem unimodular_three_represents_sq
    (A : Matrix (Fin 3) (Fin 3) ℤ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hsym : Aᵀ = A) (hAdet : A.det = 1) (hLdet : |L.det| = 1)
    (hgram : ∀ v : Fin 3 → ℤ,
      ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) = ∑ i : Fin 3, (L.mulVec (fun j => (v j : ℝ)) i) ^ 2)
    (w : Fin 3 → ℤ) :
    ∃ x y z : ℤ, w ⬝ᵥ A.mulVec w = x ^ 2 + y ^ 2 + z ^ 2 := by
  obtain ⟨v₁, _hv₁_ne, hv₁_one⟩ := unimodular_three_exists_unit A L hLdet hgram
  let φ : (Fin 3 → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun u => v₁ ⬝ᵥ A.mulVec u
      map_add' := fun u₁ u₂ => by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun r u => by
        change v₁ ⬝ᵥ A.mulVec (r • u) = r * (v₁ ⬝ᵥ A.mulVec u)
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] }
  have hφv₁ : φ v₁ = 1 := hv₁_one
  let K : Submodule ℤ (Fin 3 → ℤ) := LinearMap.ker φ
  let splitEquiv : (Fin 3 → ℤ) ≃ₗ[ℤ] ℤ × K :=
    { toFun := fun u => (φ u, ⟨u - φ u • v₁, by
        show φ (u - φ u • v₁) = 0
        rw [map_sub, map_smul, hφv₁, smul_eq_mul, mul_one, sub_self]⟩)
      invFun := fun p => p.1 • v₁ + (p.2 : Fin 3 → ℤ)
      map_add' := fun u₁ u₂ => by
        apply Prod.ext
        · exact map_add φ u₁ u₂
        · apply Subtype.ext
          change (u₁ + u₂) - φ (u₁ + u₂) • v₁ = (u₁ - φ u₁ • v₁) + (u₂ - φ u₂ • v₁)
          rw [map_add, add_smul]
          ext i; simp; ring
      map_smul' := fun r u => by
        apply Prod.ext
        · exact map_smul φ r u
        · apply Subtype.ext
          change (r • u) - φ (r • u) • v₁ = r • (u - φ u • v₁)
          rw [map_smul]
          ext i; simp; ring
      left_inv := fun u => by simp
      right_inv := fun ⟨k, ⟨u, hu⟩⟩ => by
        have hφu : φ u = 0 := hu
        apply Prod.ext
        · change φ (k • v₁ + u) = k
          rw [map_add, map_smul, hφv₁, hφu, smul_eq_mul, mul_one, add_zero]
        · apply Subtype.ext
          change (k • v₁ + u) - φ (k • v₁ + u) • v₁ = u
          rw [map_add, map_smul, hφv₁, hφu, smul_eq_mul, mul_one, add_zero]
          ext i; simp }
  have hK_finrank : Module.finrank ℤ K = 2 := by
    have hrank := LinearEquiv.finrank_eq splitEquiv
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrank
    omega
  let bK : Module.Basis (Fin 2) ℤ K := (Module.Free.chooseBasis ℤ K).reindex
    (Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hK_finrank]))
  let e₀ : Fin 3 → ℤ := (bK 0 : Fin 3 → ℤ)
  let e₁ : Fin 3 → ℤ := (bK 1 : Fin 3 → ℤ)
  -- Explicit 3×3 matrix U₀ with columns v₁, e₀, e₁
  let U₀ : Matrix (Fin 3) (Fin 3) ℤ := fun i j =>
    match j with
    | 0 => v₁ i
    | 1 => e₀ i
    | 2 => e₁ i
  -- Explicit inverse V₀ of U₀ using splitEquiv and bK.repr
  let V₀ : Matrix (Fin 3) (Fin 3) ℤ := fun i j =>
    let p := splitEquiv (Pi.single j 1)
    match i with
    | 0 => p.1
    | 1 => bK.repr p.2 0
    | 2 => bK.repr p.2 1
  have hU₀_mul_V₀ : U₀ * V₀ = 1 := by
    ext i j
    have hrep := splitEquiv.left_inv (Pi.single j (1 : ℤ))
    set p := splitEquiv (Pi.single j (1 : ℤ))
    have hsumK : (p.2 : Fin 3 → ℤ) = bK.repr p.2 0 • e₀ + bK.repr p.2 1 • e₁ := by
      have h := bK.sum_repr p.2
      rw [Fin.sum_univ_two] at h
      have hval := congr_arg Subtype.val h
      simpa [e₀, e₁] using hval.symm
    have hcomb : p.1 • v₁ + bK.repr p.2 0 • e₀ + bK.repr p.2 1 • e₁ = Pi.single j (1 : ℤ) := by
      rw [add_assoc, ← hsumK]
      exact hrep
    have hi := congr_fun hcomb i
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [U₀, V₀, Matrix.one_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hi
    linarith
  have hU₀_det : U₀.det.natAbs = 1 := by
    have hmul : U₀.det * V₀.det = 1 := by rw [← Matrix.det_mul, hU₀_mul_V₀, Matrix.det_one]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hU₀_col0 : ∀ i, U₀ i 0 = v₁ i := fun _ => rfl
  have hU₀_col1 : ∀ i, U₀ i 1 = e₀ i := fun _ => rfl
  have hU₀_col2 : ∀ i, U₀ i 2 = e₁ i := fun _ => rfl
  let G : Matrix (Fin 3) (Fin 3) ℤ := U₀ᵀ * A * U₀
  have hG_sym : Gᵀ = G := by
    simp [G, Matrix.transpose_mul, Matrix.mul_assoc, hsym]
  have hG00 : G 0 0 = 1 := by
    have : G 0 0 = v₁ ⬝ᵥ A.mulVec v₁ := by
      simp [G, Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₀_col0,
        Finset.mul_sum, mul_assoc]
    rw [this, hv₁_one]
  have hG01 : G 0 1 = 0 := by
    have : G 0 1 = φ e₀ := by
      simp [G, φ, Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₀_col0, hU₀_col1,
        Finset.mul_sum, mul_assoc]
    rw [this]; exact (bK 0).property
  have hG02 : G 0 2 = 0 := by
    have : G 0 2 = φ e₁ := by
      simp [G, φ, Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₀_col0, hU₀_col2,
        Finset.mul_sum, mul_assoc]
    rw [this]; exact (bK 1).property
  have hG10 : G 1 0 = 0 := by
    have := congr_fun (congr_fun hG_sym 0) 1; simpa [hG01] using this
  have hG20 : G 2 0 = 0 := by
    have := congr_fun (congr_fun hG_sym 0) 2; simpa [hG02] using this
  let B : Matrix (Fin 2) (Fin 2) ℤ := fun i j => G i.succ j.succ
  have hB_sym : Bᵀ = B := by
    ext i j
    change G j.succ i.succ = G i.succ j.succ
    have := congr_fun (congr_fun hG_sym i.succ) j.succ
    simpa [Matrix.transpose_apply] using this
  have hG_det : G.det = 1 := by
    rw [show G = U₀ᵀ * A * U₀ from rfl, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hAdet, mul_one]
    rcases int_eq_one_or_neg_one_of_natAbs_eq_one hU₀_det with h | h <;> simp [h]
  have hB_det : B.det = 1 := by
    have hdet_eq : G.det = B.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_two]
      simp [B, hG00, hG01, hG02, hG10, hG20]
    linarith
  have hpos_vec : ∀ u : Fin 3 → ℤ, u ≠ 0 → 0 < u ⬝ᵥ A.mulVec u := by
    intro u hu
    have hdet_ne : L.det ≠ 0 := fun h0 => by simp [h0] at hLdet
    have hunitL : IsUnit L.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hLu_ne : L.mulVec (fun j => (u j : ℝ)) ≠ 0 := by
      intro h0
      have hreal : (fun j : Fin 3 => (u j : ℝ)) = 0 := by
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunitL] using congr_arg L⁻¹.mulVec h0
      apply hu; ext j
      have hj : (u j : ℝ) = 0 := congr_fun hreal j
      exact_mod_cast hj
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hLu_ne
    have hreal_pos : (0 : ℝ) < ((u ⬝ᵥ A.mulVec u : ℤ) : ℝ) := by
      rw [hgram u]
      exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    exact_mod_cast hreal_pos
  have he₀_ne : e₀ ≠ 0 := fun h0 => (bK.ne_zero 0) (Subtype.ext h0)
  have he₁_ne : e₁ ≠ 0 := fun h0 => (bK.ne_zero 1) (Subtype.ext h0)
  have hB00_pos : 0 < B 0 0 := by
    have : B 0 0 = e₀ ⬝ᵥ A.mulVec e₀ := by
      simp [B, G, Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₀_col1,
        Finset.mul_sum, mul_assoc]
    rw [this]; exact hpos_vec e₀ he₀_ne
  have hB11_pos : 0 < B 1 1 := by
    have : B 1 1 = e₁ ⬝ᵥ A.mulVec e₁ := by
      simp [B, G, Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₀_col2,
        Finset.mul_sum, mul_assoc]
    rw [this]; exact hpos_vec e₁ he₁_ne
  obtain ⟨U₂, hU₂_det, hU₂_eq⟩ := unimodular_two_exists_orthonormal B hB_sym hB00_pos hB11_pos hB_det
  let U₁ : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0;
       0, U₂ 0 0, U₂ 0 1;
       0, U₂ 1 0, U₂ 1 1]
  have hU₁_det : U₁.det.natAbs = 1 := by
    have : U₁.det = U₂.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_two]
      simp [U₁]
    rw [this]; exact hU₂_det
  have hU₁_orth : U₁ᵀ * G * U₁ = 1 := by
    ext i j
    have h00 : (U₂ᵀ * B * U₂) 0 0 = 1 := congr_fun (congr_fun hU₂_eq 0) 0
    have h01 : (U₂ᵀ * B * U₂) 0 1 = 0 := congr_fun (congr_fun hU₂_eq 0) 1
    have h10 : (U₂ᵀ * B * U₂) 1 0 = 0 := congr_fun (congr_fun hU₂_eq 1) 0
    have h11 : (U₂ᵀ * B * U₂) 1 1 = 1 := congr_fun (congr_fun hU₂_eq 1) 1
    have exp : ∀ r c : Fin 2, (U₂ᵀ * B * U₂) r c =
        (U₂ 0 r * B 0 0 + U₂ 1 r * B 1 0) * U₂ 0 c +
        (U₂ 0 r * B 0 1 + U₂ 1 r * B 1 1) * U₂ 1 c := fun r c => by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      rfl
    rw [exp 0 0] at h00; rw [exp 0 1] at h01; rw [exp 1 0] at h10; rw [exp 1 1] at h11
    fin_cases i <;> fin_cases j <;>
      simp [U₁, Matrix.mul_apply, Fin.sum_univ_three,
        hG00, hG01, hG02, hG10, hG20]
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  let U : Matrix (Fin 3) (Fin 3) ℤ := U₀ * U₁
  have hU_det : U.det.natAbs = 1 := by
    rw [Matrix.det_mul, Int.natAbs_mul, hU₀_det, hU₁_det, mul_one]
  have hU_unit : IsUnit U.det := Int.isUnit_iff.mpr (int_eq_one_or_neg_one_of_natAbs_eq_one hU_det)
  have hU_orth : Uᵀ * A * U = 1 := by
    calc
      (U₀ * U₁)ᵀ * A * (U₀ * U₁) = U₁ᵀ * (U₀ᵀ * A * U₀) * U₁ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := hU₁_orth
  let y : Fin 3 → ℤ := U⁻¹.mulVec w
  have hw_eq : U.mulVec y = w := by
    simp [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU_unit]
  refine ⟨y 0, y 1, y 2, ?_⟩
  calc
    w ⬝ᵥ A.mulVec w = (U.mulVec y) ⬝ᵥ A.mulVec (U.mulVec y) := by rw [hw_eq]
    _ = y ⬝ᵥ (Uᵀ * A * U).mulVec y := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
      ring
    _ = y ⬝ᵥ y := by rw [hU_orth, Matrix.one_mulVec]
    _ = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]

/-! ### Part 4: Ankeny's 1957 auxiliary prime and Gram matrix for squarefree `m ≡ 3 (mod 8)` -/

private lemma modEq_coprime_left {a b n : ℕ} (h : a ≡ b [MOD n]) :
    a.Coprime n ↔ b.Coprime n := by
  have h1 : ∀ x y : ℕ, x ≡ y [MOD n] → x.Coprime n → y.Coprime n := by
    intro x y hxy hx
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hg_n : y.gcd n ∣ n := Nat.gcd_dvd_right y n
    have hg_y : y.gcd n ∣ y := Nat.gcd_dvd_left y n
    have hg_x : y.gcd n ∣ x := (Nat.ModEq.dvd_iff (hxy.of_dvd hg_n) (dvd_refl _)).mpr hg_y
    exact (Nat.dvd_gcd hg_x hg_n).trans (by rw [Nat.coprime_iff_gcd_eq_one.mp hx])
  exact ⟨h1 a b h, h1 b a h.symm⟩

private lemma chi4_one_or_neg_one {p : ℕ} (hp : p % 2 = 1) :
    ZMod.χ₄ p = 1 ∨ ZMod.χ₄ p = -1 := by
  have : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases this with h | h <;> rw [ZMod.χ₄_nat_mod_four, h] <;> decide

private lemma exists_nat_modEq_jacobi_neg_two :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime ∧ p % 2 = 1) → ps.Nodup →
      ∃ a : ℕ, a % 8 = 1 ∧ a.Coprime (8 * ps.prod) ∧
        ∀ p ∈ ps, jacobiSym (a : ℤ) p = jacobiSym (-2 : ℤ) p
  | [], _, _ => ⟨1, by norm_num, by norm_num, by simp⟩
  | p :: rest, hprimes, hnodup => by
    have ⟨hp_prime, hp_odd⟩ := hprimes p (by simp)
    have hrest_primes : ∀ q ∈ rest, q.Prime ∧ q % 2 = 1 :=
      fun q hq => hprimes q (by simp [hq])
    have ⟨hp_not_mem, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨a₀, ha₀_8, ha₀_cop, ha₀_jac⟩ :=
      exists_nat_modEq_jacobi_neg_two rest hrest_primes hrest_nodup
    have : Fact p.Prime := ⟨hp_prime⟩
    have hneg2_ne0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ (-2 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h0
      have hdvd2 : p ∣ 2 := Int.ofNat_dvd.mp (by simpa using hdvd.neg_right)
      have := Nat.le_of_dvd (by norm_num) hdvd2
      have := hp_prime.two_le
      omega
    have hleg_cases := legendreSym.eq_one_or_neg_one p hneg2_ne0
    have ⟨c, hc_cop, hc_jac⟩ :
        ∃ c : ℕ, c.Coprime p ∧ jacobiSym (c : ℤ) p = jacobiSym (-2 : ℤ) p := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      rcases hleg_cases with h1 | hm1
      · refine ⟨1, Nat.coprime_one_left p, ?_⟩
        rw [h1]; simp [jacobiSym.one_left]
      · have hnr : ∃ x : ZMod p, ¬ IsSquare x := by
          by_contra hall
          push Not at hall
          have hnot_inj : ¬ Function.Injective (fun x : ZMod p => x ^ 2) := by
            intro hinj
            have h1neg : (1 : ZMod p) ^ 2 = (-1 : ZMod p) ^ 2 := by ring
            have heq : (1 : ZMod p) = -1 := hinj h1neg
            have h20 : (2 : ZMod p) = 0 := by
              have := congr_arg (· + 1) heq
              simpa [one_add_one_eq_two] using this
            have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
            have := Nat.le_of_dvd (by norm_num) hdvd2
            have := hp_prime.two_le; omega
          have hlt : (Finset.univ.image (fun x : ZMod p => x ^ 2)).card <
              (Finset.univ : Finset (ZMod p)).card := by
            by_contra hge
            push Not at hge
            have hsurj_eq := Finset.card_image_le (s := Finset.univ) (f := fun x : ZMod p => x ^ 2)
            have heq_card : (Finset.univ.image (fun x : ZMod p => x ^ 2)).card =
                (Finset.univ : Finset (ZMod p)).card := le_antisymm hsurj_eq hge
            have hinj_on := Finset.injOn_of_card_image_eq heq_card
            exact hnot_inj (fun x y hxy => hinj_on (Finset.mem_univ x) (Finset.mem_univ y) hxy)
          have hge : (Finset.univ : Finset (ZMod p)).card ≤
              (Finset.univ.image (fun x : ZMod p => x ^ 2)).card := by
            refine Finset.card_le_card ?_
            intro y _
            obtain ⟨z, hz⟩ := hall y
            exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, by rw [sq]; exact hz.symm⟩
          omega
        obtain ⟨x, hx⟩ := hnr
        refine ⟨x.val, ?_, ?_⟩
        · have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ IsSquare.zero)
          have hnd : ¬ p ∣ x.val := fun hd => hx0 (by
            have := (ZMod.natCast_eq_zero_iff x.val p).mpr hd
            simpa using this)
          exact (hp_prime.coprime_iff_not_dvd.mpr hnd).symm
        · rw [hm1, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
          simpa using hx
    have hcop_mod : (8 * rest.prod).Coprime p := by
      refine Nat.Coprime.mul_left ?_ ?_
      · have h2p : Nat.Coprime 2 p :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by
            intro hd; have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
        simpa using h2p.pow_left 3
      · rw [Nat.coprime_list_prod_left_iff]
        intro q hq
        have hqp : q ≠ p := fun heq => hp_not_mem (heq ▸ hq)
        exact (Nat.coprime_primes (hrest_primes q hq).1 hp_prime).mpr hqp
    let crt := Nat.chineseRemainder hcop_mod a₀ c
    refine ⟨crt.val, ?_, ?_, ?_⟩
    · have hmod8 : crt.val % 8 = a₀ % 8 := crt.property.1.of_dvd ⟨rest.prod, rfl⟩
      omega
    · rw [List.prod_cons, show 8 * (p * rest.prod) = (8 * rest.prod) * p by ring]
      exact Nat.Coprime.mul_right
        ((modEq_coprime_left crt.property.1).mpr ha₀_cop)
        ((modEq_coprime_left crt.property.2).mpr hc_cop)
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq_rest
      · rw [← hc_jac]
        exact jacobiSym.mod_left' (by exact_mod_cast crt.property.2)
      · rw [← ha₀_jac q hq_rest]
        have hq_dvd : q ∣ 8 * rest.prod := dvd_mul_of_dvd_right (List.dvd_prod hq_rest) 8
        have hmod : crt.val ≡ a₀ [MOD q] := crt.property.1.of_dvd hq_dvd
        exact jacobiSym.mod_left' (by exact_mod_cast hmod)

private lemma exists_sq_modEq_neg_one_of_primes :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime ∧ p % 2 = 1) → ps.Nodup →
      ∀ (k : ℤ), (∀ p ∈ ps, jacobiSym k p = 1) →
        ∃ t : ℤ, (ps.prod : ℤ) ∣ (t ^ 2 - k)
  | [], _, _, _, _ => ⟨0, by simp⟩
  | p :: rest, hprimes, hnodup, k, hjac => by
    have ⟨hp_prime, _hp_odd⟩ := hprimes p (by simp)
    have ⟨hp_not_mem, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    have hrest_primes : ∀ q ∈ rest, q.Prime ∧ q % 2 = 1 :=
      fun q hq => hprimes q (by simp [hq])
    obtain ⟨t₀, ht₀⟩ := exists_sq_modEq_neg_one_of_primes rest hrest_primes hrest_nodup k
      (fun q hq => hjac q (by simp [hq]))
    have : Fact p.Prime := ⟨hp_prime⟩
    have hjp : jacobiSym k p = 1 := hjac p (by simp)
    have hne0 : (k : ZMod p) ≠ 0 := by
      intro h0
      have hj0 : jacobiSym k p = 0 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym]
        have : legendreSym p k = 0 := by simp [legendreSym, h0]
        exact this
      omega
    have hsq : IsSquare (k : ZMod p) := by
      rw [← jacobiSym.legendreSym.to_jacobiSym] at hjp
      exact (legendreSym.eq_one_iff p hne0).mp hjp
    obtain ⟨r, hr⟩ := hsq
    let r_nat : ℕ := r.val
    have hcop : rest.prod.Coprime p := by
      rw [Nat.coprime_list_prod_left_iff]
      intro q hq
      exact (Nat.coprime_primes (hrest_primes q hq).1 hp_prime).mpr
        (fun heq => hp_not_mem (heq ▸ hq))
    let t₀_nat : ℕ := (t₀ % (rest.prod : ℤ)).toNat
    let crt := Nat.chineseRemainder hcop t₀_nat r_nat
    refine ⟨(crt.val : ℤ), ?_⟩
    rw [List.prod_cons, Nat.cast_mul]
    have hcop_z : IsCoprime (p : ℤ) (rest.prod : ℤ) := by
      have := Nat.isCoprime_iff_coprime.mpr hcop.symm
      exact this
    refine hcop_z.mul_dvd ?_ ?_
    · have hmod_p : (crt.val : ZMod p) = r := by
        have h : crt.val ≡ r_nat [MOD p] := crt.property.2
        have hz : (crt.val : ZMod p) = (r_nat : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
        simpa [r_nat, ZMod.natCast_zmod_val] using hz
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((crt.val : ℤ) ^ 2 - k) p).mp ?_
      push_cast
      rw [hmod_p, sq, ← hr, sub_self]
    · have hrest_pos : 0 < rest.prod := List.prod_pos (fun q hq => (hrest_primes q hq).1.pos)
      have hmod_r : (crt.val : ℤ) ≡ t₀ [ZMOD (rest.prod : ℤ)] := by
        have h1 : (crt.val : ℤ) ≡ (t₀_nat : ℤ) [ZMOD (rest.prod : ℤ)] := by
          exact_mod_cast crt.property.1
        have h2 : (t₀_nat : ℤ) = t₀ % (rest.prod : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg t₀ (by positivity))
        rw [h2] at h1
        exact h1.trans (Int.mod_modEq t₀ (rest.prod : ℤ))
      have hdvd_diff : (rest.prod : ℤ) ∣ ((crt.val : ℤ) ^ 2 - t₀ ^ 2) := by
        have hsub : t₀ ^ 2 ≡ (crt.val : ℤ) ^ 2 [ZMOD (rest.prod : ℤ)] := (hmod_r.pow 2).symm
        exact Int.modEq_iff_dvd.mp hsub
      have hEq : (crt.val : ℤ) ^ 2 - k = ((crt.val : ℤ) ^ 2 - t₀ ^ 2) + (t₀ ^ 2 - k) := by ring
      rw [hEq]
      exact dvd_add hdvd_diff ht₀

theorem sum_three_squares_of_mod_eight_eq_three_squarefree
    (m : ℕ) (hsq : Squarefree m) (hm8 : m % 8 = 3) :
    ∃ x y z : ℤ, (m : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  by_cases hm3 : m = 3
  · subst hm3; exact ⟨1, 1, 1, by norm_num⟩
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  let ps : List ℕ := m.primeFactors.toList
  have hps_nodup : ps.Nodup := m.primeFactors.nodup_toList
  have hps_primes : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1 := by
    intro p hp
    have hpm : p ∈ m.primeFactors := Finset.mem_toList.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
    refine ⟨hpr, ?_⟩
    rcases hpr.eq_two_or_odd with rfl | hodd
    · have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd; omega
    · exact hodd
  have hps_prod : ps.prod = m := by
    change m.primeFactors.toList.prod = m
    rw [Finset.prod_toList]
    exact Nat.prod_primeFactors_of_squarefree hsq
  obtain ⟨a, ha8, ha_cop, ha_jac⟩ := exists_nat_modEq_jacobi_neg_two ps hps_primes hps_nodup
  rw [hps_prod] at ha_cop
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (8 * m) (by omega) ha_cop
  have hq8 : q % 8 = 1 := by
    have h : q % 8 = a % 8 := hq_mod.of_dvd (show 8 ∣ 8 * m from ⟨m, rfl⟩)
    omega
  have hq4 : q % 4 = 1 := by omega
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hcop_qm : q.Coprime m :=
    ((modEq_coprime_left hq_mod).mpr ha_cop).symm.coprime_mul_left.symm
  have hcop_2qm : (2 * q).Coprime m := by
    refine Nat.Coprime.mul_left ?_ hcop_qm
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega))
  have hj_neg_m_q : jacobiSym (-(m : ℤ)) q = 1 := by
    have hchi : ZMod.χ₄ q = 1 := by rw [ZMod.χ₄_nat_mod_four, hq4]; rfl
    rw [show (-(m : ℤ)) = (-1 : ℤ) * (m : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one hq_odd, hchi, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hq4]
    have hprod_jac : ∀ (a' : ℤ) (s' : Finset ℕ), (∀ p ∈ s', p ≠ 0) →
        jacobiSym a' (∏ p ∈ s', p) = ∏ p ∈ s', jacobiSym a' p := by
      intro a' s' hs'
      induction s' using Finset.cons_induction with
      | empty => simp [jacobiSym.one_right]
      | cons p s hp ih =>
        have hp0 : p ≠ 0 := hs' p (Finset.mem_cons_self p s)
        have hs0 : ∀ q ∈ s, q ≠ 0 := fun q hq => hs' q (Finset.mem_cons_of_mem hq)
        have hps0 : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
        rw [Finset.prod_cons, Finset.prod_cons]
        have : NeZero p := ⟨hp0⟩
        have : NeZero (∏ q ∈ s, q) := ⟨hps0⟩
        rw [jacobiSym.mul_right, ih hs0]
    have hm_pf_ne0 : ∀ p ∈ m.primeFactors, p ≠ 0 :=
      fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hprod_eq : jacobiSym (q : ℤ) m = ∏ p ∈ m.primeFactors, jacobiSym (q : ℤ) p := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact hprod_jac (q : ℤ) m.primeFactors hm_pf_ne0
    have hprod_neg2 : jacobiSym (-2 : ℤ) m = ∏ p ∈ m.primeFactors, jacobiSym (-2 : ℤ) p := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact hprod_jac (-2 : ℤ) m.primeFactors hm_pf_ne0
    rw [hprod_eq, Finset.prod_congr rfl (fun p hp => by
      have hp_mem : p ∈ ps := Finset.mem_toList.mpr hp
      have hp_dvd : p ∣ 8 * m := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 8
      have hmod_p : (q : ℤ) ≡ (a : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast (hq_mod.of_dvd hp_dvd)
      rw [jacobiSym.mod_left' hmod_p, ha_jac p hp_mem]), ← hprod_neg2,
      jacobiSym.at_neg_two hm_odd]
    have hm_zmod8 : (m : ZMod 8) = 3 := by
      rw [← ZMod.natCast_mod m 8, hm8]; rfl
    change (match (m : ZMod 8) with
      | 0 => 0 | 2 => 0 | 4 => 0 | 6 => 0
      | 1 => 1 | 3 => 1 | 5 => -1 | 7 => -1) = 1
    rw [hm_zmod8]
  have : Fact q.Prime := ⟨hq_prime⟩
  have hneg_m_ne0 : (-(m : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ (m : ℤ) :=
      dvd_neg.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (-(m : ℤ)) q).mp (by simpa using h0))
    have : q ∣ m := by exact_mod_cast hdvd
    have := Nat.le_of_dvd (by omega) this
    omega
  have hsq_neg_m : IsSquare ((-(m : ℤ) : ℤ) : ZMod q) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hj_neg_m_q
    have hne0' : (((-(m : ℤ) : ℤ)) : ZMod q) ≠ 0 := by simpa using hneg_m_ne0
    exact (legendreSym.eq_one_iff q hne0').mp hj_neg_m_q
  obtain ⟨b₀, hb₀⟩ := hsq_neg_m
  let b : ℤ := if b₀.val % 2 = 1 then (b₀.val : ℤ) else (b₀.val : ℤ) + (q : ℤ)
  have hb_odd : Odd b := by
    by_cases h : b₀.val % 2 = 1
    · exact ⟨(b₀.val / 2 : ℕ), by simp only [b, h, ↓reduceIte]; omega⟩
    · exact ⟨((b₀.val + q) / 2 : ℕ), by simp only [b, h, ↓reduceIte]; omega⟩
  have h2q_dvd : (2 * (q : ℤ)) ∣ (b ^ 2 + (m : ℤ)) := by
    have hcop_2q : IsCoprime (2 : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro hd; have : q % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega))
    refine hcop_2q.mul_dvd ?_ ?_
    · obtain ⟨j, hj⟩ := hb_odd
      have hm2 : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) + 1 := by omega
      refine ⟨2 * j ^ 2 + 2 * j + ((m / 2 : ℕ) : ℤ) + 1, ?_⟩
      rw [hj, hm2]; ring
    · refine (ZMod.intCast_zmod_eq_zero_iff_dvd (b ^ 2 + (m : ℤ)) q).mp ?_
      have hb_z : (b : ZMod q) = b₀ := by
        by_cases h : b₀.val % 2 = 1 <;> simp [b, h]
      push_cast
      rw [hb_z, sq, ← hb₀]
      simp
  obtain ⟨inv2q, hinv2q⟩ : ∃ inv2q : ℤ, (m : ℤ) ∣ ((2 * (q : ℤ)) * inv2q - 1) := by
    have hcop_z : IsCoprime (2 * (q : ℤ)) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_2qm
    obtain ⟨u, v, huv⟩ := hcop_z
    exact ⟨u, ⟨-v, by linarith⟩⟩
  have hinv_jac : ∀ p ∈ ps, jacobiSym (-inv2q) p = 1 := by
    intro p hp
    have hpm : p ∈ m.primeFactors := Finset.mem_toList.mp hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
    have hp_prime : p.Prime := (hps_primes p hp).1
    have hp_odd' : p ≠ 2 := by have := (hps_primes p hp).2; omega
    have : Fact p.Prime := ⟨hp_prime⟩
    have hj_2q_p : jacobiSym (2 * (q : ℤ)) p = jacobiSym (-1 : ℤ) p := by
      have hp_dvd_8m : p ∣ 8 * m := dvd_mul_of_dvd_right hp_dvd 8
      have hmod_p : (q : ℤ) ≡ (a : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast (hq_mod.of_dvd hp_dvd_8m)
      have h1 : jacobiSym (-2 * (q : ℤ)) p = 1 := by
        have hrew : (-2 * (q : ℤ)) = (-2 : ℤ) * (q : ℤ) := by ring
        rw [hrew, jacobiSym.mul_left, jacobiSym.mod_left' hmod_p, ha_jac p hp]
        have hneg2_ne : ((-2 : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          have hdvd2 : p ∣ 2 := by
            have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h0
            exact Int.ofNat_dvd.mp (by simpa using hd.neg_right)
          have := Nat.le_of_dvd (by norm_num) hdvd2
          have := hp_prime.two_le; omega
        rw [← jacobiSym.legendreSym.to_jacobiSym]
        rcases legendreSym.eq_one_or_neg_one p hneg2_ne with h | h <;> simp [h]
      have hmul : jacobiSym (-1 : ℤ) p * jacobiSym (2 * (q : ℤ)) p = jacobiSym (-2 * (q : ℤ)) p := by
        rw [← jacobiSym.mul_left]; congr 1; ring
      have hsq1 : jacobiSym (-1 : ℤ) p * jacobiSym (-1 : ℤ) p = 1 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.at_neg_one hp_odd']
        rcases chi4_one_or_neg_one (hps_primes p hp).2 with h | h <;> simp [h]
      calc jacobiSym (2 * (q : ℤ)) p
          = jacobiSym (-1 : ℤ) p * (jacobiSym (-1 : ℤ) p * jacobiSym (2 * (q : ℤ)) p) := by
            rw [← mul_assoc, hsq1, one_mul]
        _ = jacobiSym (-1 : ℤ) p * 1 := by rw [hmul, h1]
        _ = jacobiSym (-1 : ℤ) p := mul_one _
    have hdvd_p : (p : ℤ) ∣ ((2 * (q : ℤ)) * inv2q - 1) :=
      dvd_trans (by exact_mod_cast hp_dvd) hinv2q
    have hmod_1 : (2 * (q : ℤ)) * (-inv2q) ≡ -1 [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      rcases hdvd_p with ⟨w, hw⟩
      exact ⟨w, by linarith⟩
    have hprod_j : jacobiSym (2 * (q : ℤ)) p * jacobiSym (-inv2q) p = jacobiSym (-1 : ℤ) p := by
      rw [← jacobiSym.mul_left]; exact jacobiSym.mod_left' hmod_1
    have hsq1 : jacobiSym (-1 : ℤ) p * jacobiSym (-1 : ℤ) p = 1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.at_neg_one hp_odd']
      rcases chi4_one_or_neg_one (hps_primes p hp).2 with h | h <;> simp [h]
    rw [hj_2q_p] at hprod_j
    calc jacobiSym (-inv2q) p
        = jacobiSym (-1 : ℤ) p * (jacobiSym (-1 : ℤ) p * jacobiSym (-inv2q) p) := by
          rw [← mul_assoc, hsq1, one_mul]
      _ = jacobiSym (-1 : ℤ) p * jacobiSym (-1 : ℤ) p := by rw [hprod_j]
      _ = 1 := hsq1
  obtain ⟨t, ht_raw⟩ := exists_sq_modEq_neg_one_of_primes ps hps_primes hps_nodup (-inv2q) hinv_jac
  rw [hps_prod] at ht_raw
  have hm_dvd_t : (m : ℤ) ∣ (2 * (q : ℤ) * t ^ 2 + 1) := by
    have h1 : (m : ℤ) ∣ ((2 * (q : ℤ)) * (t ^ 2 - (-inv2q))) := dvd_mul_of_dvd_right ht_raw _
    have hEq : 2 * (q : ℤ) * t ^ 2 + 1 =
        (2 * (q : ℤ)) * (t ^ 2 - (-inv2q)) - ((2 * (q : ℤ)) * inv2q - 1) := by ring
    rw [hEq]
    exact dvd_sub h1 hinv2q
  obtain ⟨k, hk⟩ := hm_dvd_t
  obtain ⟨s, hs⟩ := h2q_dvd
  have h2q_dvd_A22 : (2 * (q : ℤ)) ∣ (b ^ 2 * k + 1) := by
    have hcop_z : IsCoprime (2 * (q : ℤ)) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_2qm
    refine hcop_z.dvd_of_dvd_mul_left ?_
    have hEq : (m : ℤ) * (b ^ 2 * k + 1) = b ^ 2 * ((m : ℤ) * k) + (m : ℤ) := by ring
    have hEq2 : b ^ 2 * (2 * (q : ℤ) * t ^ 2 + 1) + (m : ℤ) =
        2 * (q : ℤ) * (b ^ 2 * t ^ 2) + (b ^ 2 + m) := by ring
    rw [hEq, ← hk, hEq2, hs]
    exact ⟨b ^ 2 * t ^ 2 + s, by ring⟩
  obtain ⟨d, hd⟩ := h2q_dvd_A22
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    !![(m : ℤ), 2 * t * q, t * b;
       2 * t * q, 2 * q * k, b * k;
       t * b, b * k, d]
  have hA_sym : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_det : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hmk : (m : ℤ) * k = 2 * (q : ℤ) * t ^ 2 + 1 := hk.symm
    have hqd : 2 * (q : ℤ) * d = b ^ 2 * k + 1 := hd.symm
    linear_combination ((m : ℤ) * k - 2 * (q : ℤ) * t ^ 2) * hqd + hmk
  let sq2q : ℝ := Real.sqrt (2 * (q : ℝ))
  let sqm : ℝ := Real.sqrt (m : ℝ)
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
    linarith
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsq2q_sq : sq2q ^ 2 = 2 * (q : ℝ) := Real.sq_sqrt (le_of_lt h2q_pos)
  have hsqm_sq : sqm ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos_r)
  let L : Matrix (Fin 3) (Fin 3) ℝ :=
    !![sqm, 2 * (t : ℝ) * (q : ℝ) / sqm, (t : ℝ) * (b : ℝ) / sqm;
       0, sq2q / sqm, (b : ℝ) / (sq2q * sqm);
       0, 0, 1 / sq2q]
  have hsq2q_pos : 0 < sq2q := Real.sqrt_pos.mpr h2q_pos
  have hsqm_pos : 0 < sqm := Real.sqrt_pos.mpr hm_pos_r
  have hL_det : |L.det| = 1 := by
    have hdet_eq : L.det = sqm * (sq2q / sqm) * (1 / sq2q) := by
      rw [Matrix.det_fin_three]; simp [L]
    rw [hdet_eq]
    have hval : sqm * (sq2q / sqm) * (1 / sq2q) = 1 := by
      field_simp [ne_of_gt hsqm_pos, ne_of_gt hsq2q_pos]
    rw [hval, abs_one]
  have hgram : ∀ v : Fin 3 → ℤ,
      ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) = ∑ i : Fin 3, (L.mulVec (fun j => (v j : ℝ)) i) ^ 2 := by
    intro v
    have hkr : (m : ℝ) * (k : ℝ) = 2 * (q : ℝ) * (t : ℝ) ^ 2 + 1 := by
      have : ((m : ℤ) * k : ℤ) = 2 * (q : ℤ) * t ^ 2 + 1 := hk.symm
      exact_mod_cast this
    have hdr : 2 * (q : ℝ) * (d : ℝ) = (b : ℝ) ^ 2 * (k : ℝ) + 1 := by
      have : 2 * (q : ℤ) * d = b ^ 2 * k + 1 := hd.symm
      exact_mod_cast this
    simp only [A, L, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    field_simp [ne_of_gt hsqm_pos, ne_of_gt hsq2q_pos]
    rw [hsqm_sq, hsq2q_sq]
    have hkr' : (m : ℝ) * (k : ℝ) - 2 * (q : ℝ) * (t : ℝ) ^ 2 - 1 = 0 := by linarith
    have hdr' : 2 * (q : ℝ) * (d : ℝ) - (b : ℝ) ^ 2 * (k : ℝ) - 1 = 0 := by linarith
    have hsq2q_4 : sq2q ^ 4 = (2 * (q : ℝ)) ^ 2 := by
      rw [show sq2q ^ 4 = (sq2q ^ 2) ^ 2 by ring, hsq2q_sq]
    ring_nf
    rw [hsq2q_4, hsq2q_sq]
    linear_combination
      (m : ℝ) * (v 2 : ℝ) ^ 2 * hdr' +
      (2 * (q : ℝ) * (v 1 : ℝ) + (b : ℝ) * (v 2 : ℝ)) ^ 2 * hkr'
  obtain ⟨x, y, z, hxyz⟩ := unimodular_three_represents_sq A L hA_sym hA_det hL_det hgram ![1, 0, 0]
  have h00 : (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ A.mulVec ![1, 0, 0] = (m : ℤ) := by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨x, y, z, by rwa [h00] at hxyz⟩

/-! ### Part 5: General `N ≡ 3 (mod 8)` and Gauss's Eureka Theorem -/

theorem sum_three_squares_of_mod_eight_eq_three (N : ℕ) (hN : N % 8 = 3) :
    ∃ x y z : ℤ, (N : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hsq : Squarefree N
    · exact sum_three_squares_of_mod_eight_eq_three_squarefree N hsq hN
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hp_prime, hpp_dvd⟩ := hsq
      have hp_odd : p % 2 = 1 := by
        rcases hp_prime.eq_two_or_odd with rfl | hodd
        · have : 4 ∣ N := hpp_dvd; omega
        · exact hodd
      have hpp_mod8 : (p * p) % 8 = 1 := by
        have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
        rcases this with h | h | h | h <;> rw [Nat.mul_mod, h]
      obtain ⟨M, hM⟩ := hpp_dvd
      have hM_mod8 : M % 8 = 3 := by
        have := congr_arg (· % 8) hM
        rw [Nat.mul_mod, hpp_mod8, one_mul, Nat.mod_mod] at this
        omega
      have hM_lt : M < N := by
        have hp2 : 1 < p * p := by nlinarith [hp_prime.two_le]
        have hM_pos : 0 < M := by omega
        nlinarith
      obtain ⟨x, y, z, hxyz⟩ := ih M hM_lt hM_mod8
      refine ⟨p * x, p * y, p * z, ?_⟩
      have hcast : (N : ℤ) = (p : ℤ) ^ 2 * (M : ℤ) := by
        have : (N : ℤ) = ((p * p * M : ℕ) : ℤ) := by exact_mod_cast hM
        push_cast at this; linarith
      rw [hcast, hxyz]; ring

/-- **Gauss's Eureka Theorem**: Every natural number `Q` is a sum of three triangular numbers
`a * (a - 1) / 2 + b * (b - 1) / 2 + c * (c - 1) / 2`. -/
theorem gauss_eureka (Q : ℕ) :
    ∃ a b c : ℕ, Q = a * (a - 1) / 2 + b * (b - 1) / 2 + c * (c - 1) / 2 := by
  obtain ⟨x, y, z, hxyz⟩ := sum_three_squares_of_mod_eight_eq_three (8 * Q + 3) (by omega)
  let u := x.natAbs
  let v := y.natAbs
  let w := z.natAbs
  have huvw : 8 * Q + 3 = u ^ 2 + v ^ 2 + w ^ 2 := by
    have : ((8 * Q + 3 : ℕ) : ℤ) = ((u ^ 2 + v ^ 2 + w ^ 2 : ℕ) : ℤ) := by
      push_cast [u, v, w]; simpa [sq_abs] using hxyz
    exact_mod_cast this
  have hsq_mod8 : ∀ k : ℕ, k ^ 2 % 8 = 0 ∨ k ^ 2 % 8 = 1 ∨ k ^ 2 % 8 = 4 := by
    intro k
    have : k % 8 < 8 := Nat.mod_lt k (by omega)
    rw [sq, Nat.mul_mod]
    interval_cases (k % 8) <;> decide
  have hu_odd : u % 2 = 1 := by
    have h1 := hsq_mod8 u; have h2 := hsq_mod8 v; have h3 := hsq_mod8 w
    have hm : (u ^ 2 % 8 + v ^ 2 % 8 + w ^ 2 % 8) % 8 = 3 := by omega
    have hu1 : u ^ 2 % 8 = 1 := by omega
    by_contra hev
    have : u % 8 = 0 ∨ u % 8 = 2 ∨ u % 8 = 4 ∨ u % 8 = 6 := by omega
    rcases this with h | h | h | h <;> (rw [sq, Nat.mul_mod, h] at hu1; omega)
  have hv_odd : v % 2 = 1 := by
    have h1 := hsq_mod8 u; have h2 := hsq_mod8 v; have h3 := hsq_mod8 w
    have hm : (u ^ 2 % 8 + v ^ 2 % 8 + w ^ 2 % 8) % 8 = 3 := by omega
    have hv1 : v ^ 2 % 8 = 1 := by omega
    by_contra hev
    have : v % 8 = 0 ∨ v % 8 = 2 ∨ v % 8 = 4 ∨ v % 8 = 6 := by omega
    rcases this with h | h | h | h <;> (rw [sq, Nat.mul_mod, h] at hv1; omega)
  have hw_odd : w % 2 = 1 := by
    have h1 := hsq_mod8 u; have h2 := hsq_mod8 v; have h3 := hsq_mod8 w
    have hm : (u ^ 2 % 8 + v ^ 2 % 8 + w ^ 2 % 8) % 8 = 3 := by omega
    have hw1 : w ^ 2 % 8 = 1 := by omega
    by_contra hev
    have : w % 8 = 0 ∨ w % 8 = 2 ∨ w % 8 = 4 ∨ w % 8 = 6 := by omega
    rcases this with h | h | h | h <;> (rw [sq, Nat.mul_mod, h] at hw1; omega)
  let a := u / 2 + 1
  let b := v / 2 + 1
  let c := w / 2 + 1
  have htri_sq : ∀ k : ℕ, k % 2 = 1 → 8 * ((k / 2 + 1) * (k / 2) / 2) + 1 = k ^ 2 := by
    intro k hk
    have hdiv : (k / 2 + 1) * (k / 2) = 2 * ((k / 2 + 1) * (k / 2) / 2) := by
      have hev : 2 ∣ (k / 2 + 1) * (k / 2) := Nat.even_mul_pred_self (k / 2 + 1) |> even_iff_two_dvd.mp
      exact (Nat.mul_div_cancel' hev).symm
    have hkl : k = 2 * (k / 2) + 1 := by omega
    nlinarith
  have ha := htri_sq u hu_odd
  have hb := htri_sq v hv_odd
  have hc := htri_sq w hw_odd
  refine ⟨a, b, c, ?_⟩
  simp only [a, b, c, Nat.add_sub_cancel]
  omega

end GaussEureka
