module

public import OeisA160324_M5PositiveDensity
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Phase 7d — Complete Resolution of Sun's Conjecture 2 at `m = 5`, Pell & `m = 7` Spheres

Proves unconditionally across ALL natural numbers `n : ℕ` (zero exceptions from `0` to `∞`):
- `OeisA160324.poly9_add_poly10_surj_mod_89401`: smooth 1-step Hensel lifting (`13 → 169`,
  `23 → 529`) + CRT proving `p₉(x₃) + p₁₀(x₄)` hits every residue mod `89401 = 299²`.
- `OeisA160324.conjecture2_m5_all_nat (n : ℕ) : Conjecture2At 5 n`: combines
  `conjecture5_m5_pos_density_299` for `n ≥ 59,942,269,390`, two-stage polygonal buffer
  bootstrapping (`p₉` up to `3,871,125`, then `p₁₀` up to `9.36 × 10¹¹ > 15 * N₅`), and
  compact packed-witness pure-kernel certificates on `[6..15,000]` (plus `[0..5]`).
- `OeisA160324.pell_orthogonal_sphere_identity`: infinite Pell-family orthogonal sphere
  identity for `m = 2w² + v²` with `|2w² - v²| = 1` (`m ∈ {3, 17, 99, 577, ...}`).
- `OeisA160324.m7_orthogonal_sphere_int` and `OeisA160324.m7_sphere_exists`: exact `m = 7`
  sphere bijection `S₇² + T₇² + U₇² = 2(336(n - r) + 451)` seeded unconditionally by
  `sum_three_squares_of_two_mul_odd`.

All proofs use default heartbeats, pure kernel checking (`decide +kernel`), zero `sorry`,
zero `native_decide`, and standard Lean axioms only.
-/

@[expose] public section

namespace OeisA160324

/-! ### Part 1: Smooth Hensel Surjectivity of `p₉ + p₁₀` mod `89401` and Tail `n ≥ N₅` -/

private lemma poly9_two_mul_int (x : ℕ) :
    2 * (polygonalNumber 9 x : ℤ) = 7 * (x : ℤ) ^ 2 - 5 * (x : ℤ) := by
  have hdiv : 2 * (x * (x - 1) / 2) = x * (x - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd
  have h1 : 2 * polygonalNumber 9 x = 7 * (x * (x - 1)) + 2 * x := by
    unfold polygonalNumber
    calc 2 * (7 * (x * (x - 1) / 2) + x)
        = 7 * (2 * (x * (x - 1) / 2)) + 2 * x := by ring
      _ = 7 * (x * (x - 1)) + 2 * x := by rw [hdiv]
  have h1z : 2 * (polygonalNumber 9 x : ℤ) = ((7 * (x * (x - 1)) + 2 * x : ℕ) : ℤ) := by
    exact_mod_cast h1
  by_cases hx : x = 0
  · subst hx; simp [polygonalNumber]
  · push_cast at h1z
    rw [Int.ofNat_sub (by omega : 1 ≤ x)] at h1z
    push_cast at h1z
    linarith

private lemma poly10_int (x : ℕ) :
    (polygonalNumber 10 x : ℤ) = 4 * (x : ℤ) ^ 2 - 3 * (x : ℤ) := by
  have hdiv : 2 * (x * (x - 1) / 2) = x * (x - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd
  have h1 : polygonalNumber 10 x = 4 * (x * (x - 1)) + x := by
    unfold polygonalNumber
    calc 8 * (x * (x - 1) / 2) + x
        = 4 * (2 * (x * (x - 1) / 2)) + x := by ring
      _ = 4 * (x * (x - 1)) + x := by rw [hdiv]
  have h1z : (polygonalNumber 10 x : ℤ) = ((4 * (x * (x - 1)) + x : ℕ) : ℤ) := by
    exact_mod_cast h1
  by_cases hx : x = 0
  · subst hx; simp [polygonalNumber]
  · push_cast at h1z
    rw [Int.ofNat_sub (by omega : 1 ≤ x)] at h1z
    push_cast at h1z
    linarith

private lemma poly9_shift_int (x t q : ℕ) :
    2 * (polygonalNumber 9 (x + t * q) : ℤ) =
      2 * (polygonalNumber 9 x : ℤ) +
        (t : ℤ) * (q : ℤ) * (14 * (x : ℤ) - 5 + 7 * (t : ℤ) * (q : ℤ)) := by
  have h1 := poly9_two_mul_int (x + t * q)
  have h2 := poly9_two_mul_int x
  push_cast at h1
  linarith [h1, h2]

private lemma poly10_shift_int (x t q : ℕ) :
    (polygonalNumber 10 (x + t * q) : ℤ) =
      (polygonalNumber 10 x : ℤ) +
        (t : ℤ) * (q : ℤ) * (8 * (x : ℤ) - 3 + 4 * (t : ℤ) * (q : ℤ)) := by
  have h1 := poly10_int (x + t * q)
  have h2 := poly10_int x
  push_cast at h1
  linarith [h1, h2]

private def checkHenselSmooth (q : ℕ) : Bool :=
  (List.range q).all fun r =>
    (List.range q).any fun x3 =>
      let p9 := polygonalNumber 9 x3
      let d3 := !(Nat.beq ((14 * x3 + 5 * q - 5) % q) 0)
      (List.range q).any fun x4 =>
        let p10 := polygonalNumber 10 x4
        let d4 := !(Nat.beq ((8 * x4 + 3 * q - 3) % q) 0)
        Nat.beq ((p9 + p10) % q) r && (d3 || d4)

private lemma h_smooth_13 : checkHenselSmooth 13 = true := by decide +kernel
private lemma h_smooth_23 : checkHenselSmooth 23 = true := by decide +kernel

private lemma hensel_lift_sq (q : ℕ) (hq : Nat.Prime q) (hq2 : 2 < q)
    (hsmooth : checkHenselSmooth q = true) (r : ℕ) :
    ∃ x3 x4 : ℕ, x3 < q ^ 2 ∧ x4 < q ^ 2 ∧
      (polygonalNumber 9 x3 + polygonalNumber 10 x4) % q ^ 2 = r % q ^ 2 := by
  have hrq : r % q < q := Nat.mod_lt r (by omega)
  unfold checkHenselSmooth at hsmooth
  rw [List.all_eq_true] at hsmooth
  have h1 := hsmooth (r % q) (List.mem_range.mpr hrq)
  rw [List.any_eq_true] at h1
  obtain ⟨x3, hx3_mem, h2⟩ := h1
  have hx3 : x3 < q := List.mem_range.mp hx3_mem
  rw [List.any_eq_true] at h2
  obtain ⟨x4, hx4_mem, h3⟩ := h2
  have hx4 : x4 < q := List.mem_range.mp hx4_mem
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Bool.not_eq_true'] at h3
  obtain ⟨hmod_q, hd⟩ := h3
  have hq_pos : 0 < q := by omega
  set Q : ℕ := q ^ 2 with hQ_def
  have hQ_pos : 0 < Q := by positivity
  set s0 : ℕ := polygonalNumber 9 x3 + polygonalNumber 10 x4 with hs0_def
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
      have hd_Q : (q : ℤ) ∣ (Q : ℤ) := ⟨(q : ℤ), by exact_mod_cast (by rw [hQ_def]; ring : Q = q * q)⟩
      have heq_rs : ((r % q : ℕ) : ℤ) = ((s0 % q : ℕ) : ℤ) := by exact_mod_cast hmod_q.symm
      obtain ⟨mr, hmr⟩ := hd_r
      obtain ⟨ms, hms⟩ := hd_s
      obtain ⟨mq, hmq⟩ := hd_Q
      exact ⟨mr + mq - ms, by linarith⟩
    have hsub : q ∣ (r % Q + Q - s0 % Q) := by exact_mod_cast hsub_z
    rw [hdiff_def]
    exact (Nat.mod_mod_of_dvd _ hdvd).trans (Nat.mod_eq_zero_of_dvd hsub)
  let k : ℕ := diff / q
  have hqk : q * k = diff := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiff_mod_q)
  have hbase_div : (Q : ℤ) ∣ (s0 : ℤ) + (q : ℤ) * (k : ℤ) - (r : ℤ) := by
    have hkz : (q : ℤ) * (k : ℤ) = (diff : ℤ) := by exact_mod_cast hqk
    have hQ_dvd_s : (Q : ℤ) ∣ (s0 : ℤ) - ((s0 % Q : ℕ) : ℤ) :=
      ⟨(s0 / Q : ℕ), by
        have h := Nat.div_add_mod s0 Q
        have hz : (Q : ℤ) * (s0 / Q : ℕ) + ((s0 % Q : ℕ) : ℤ) = (s0 : ℤ) := by exact_mod_cast h
        linarith⟩
    have hQ_dvd_r : (Q : ℤ) ∣ (r : ℤ) - ((r % Q : ℕ) : ℤ) :=
      ⟨(r / Q : ℕ), by
        have h := Nat.div_add_mod r Q
        have hz : (Q : ℤ) * (r / Q : ℕ) + ((r % Q : ℕ) : ℤ) = (r : ℤ) := by exact_mod_cast h
        linarith⟩
    have hQ_dvd_d : (Q : ℤ) ∣ (diff : ℤ) - (((r % Q : ℕ) : ℤ) + (Q : ℤ) - ((s0 % Q : ℕ) : ℤ)) := by
      set u := r % Q + Q - s0 % Q
      have hu_z : (u : ℤ) = ((r % Q : ℕ) : ℤ) + (Q : ℤ) - ((s0 % Q : ℕ) : ℤ) := by omega
      have h := Nat.div_add_mod u Q
      have hz : (Q : ℤ) * (u / Q : ℕ) + (diff : ℤ) = (u : ℤ) := by
        rw [hdiff_def]; exact_mod_cast h
      exact ⟨-(u / Q : ℕ), by linarith⟩
    rw [hkz]
    obtain ⟨m1, hm1⟩ := hQ_dvd_s
    obtain ⟨m2, hm2⟩ := hQ_dvd_r
    obtain ⟨m3, hm3⟩ := hQ_dvd_d
    exact ⟨m1 - m2 + m3 + 1, by linarith⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcop_2_q2 : IsCoprime (2 : ℤ) (Q : ℤ) := by
    have h2q : (2 : ℕ).Coprime q := Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd => by
      rcases hq.eq_two_or_odd with rfl | hodd
      · omega
      · have h0 : q % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd; omega
    simpa [hQ_def] using Nat.isCoprime_iff_coprime.mpr (h2q.pow_right 2)
  rcases hd with hd3 | hd4
  · have hndvd : ¬ ((q : ℤ) ∣ 14 * (x3 : ℤ) - 5) := by
      rintro ⟨m, hm⟩
      have hcast : ((14 * x3 + 5 * q - 5 : ℕ) : ℤ) = (14 * (x3 : ℤ) - 5) + 5 * (q : ℤ) := by omega
      have h0z : ((14 * x3 + 5 * q - 5 : ℕ) : ℤ) % (q : ℤ) = 0 := by
        rw [hcast, hm, show (q : ℤ) * m + 5 * (q : ℤ) = (q : ℤ) * (m + 5) by ring, Int.mul_emod_right]
      have h0 : (14 * x3 + 5 * q - 5) % q = 0 := by exact_mod_cast h0z
      have : Nat.beq ((14 * x3 + 5 * q - 5) % q) 0 = true := by rw [h0]; rfl
      simp [this] at hd3
    let a : ZMod q := ((14 * (x3 : ℤ) - 5 : ℤ) : ZMod q)
    have ha_ne : a ≠ 0 := fun h0 => hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0)
    let t : ℕ := ((2 * (k : ZMod q)) * a⁻¹).val
    have ht_lt : t < q := ZMod.val_lt _
    have hlift_div : (q : ℤ) ∣ (t : ℤ) * (14 * (x3 : ℤ) - 5) - 2 * (k : ℤ) := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
      have ht_z : (t : ZMod q) = (2 * (k : ZMod q)) * a⁻¹ := by simp [t]
      have ha_eq : (14 * (x3 : ZMod q) - 5) = a := by
        dsimp [a]; push_cast; rfl
      push_cast
      rw [ht_z, ha_eq, mul_assoc, inv_mul_cancel₀ ha_ne, mul_one, sub_self]
    refine ⟨x3 + t * q, x4, by nlinarith, by nlinarith, ?_⟩
    have hsh := poly9_shift_int x3 t q
    have h2div : (Q : ℤ) ∣ 2 * ((polygonalNumber 9 (x3 + t * q) + polygonalNumber 10 x4 : ℤ) - (r : ℤ)) := by
      obtain ⟨m1, hm1⟩ := hbase_div
      obtain ⟨m2, hm2⟩ := hlift_div
      refine ⟨2 * m1 + m2 + 7 * (t : ℤ) ^ 2, ?_⟩
      have hs0_eq : (s0 : ℤ) = (polygonalNumber 9 x3 : ℤ) + (polygonalNumber 10 x4 : ℤ) := by
        simp [hs0_def]
      rw [hs0_eq] at hm1
      have hQz : (Q : ℤ) = (q : ℤ) ^ 2 := by exact_mod_cast hQ_def
      rw [hQz] at hm1 ⊢
      linear_combination hsh + 2 * hm1 + (q : ℤ) * hm2
    have hdiv : (Q : ℤ) ∣ ((polygonalNumber 9 (x3 + t * q) + polygonalNumber 10 x4 : ℕ) : ℤ) - (r : ℤ) := by
      refine hcop_2_q2.symm.dvd_of_dvd_mul_left ?_
      push_cast; exact h2div
    have hme : ((polygonalNumber 9 (x3 + t * q) + polygonalNumber 10 x4 : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (Q : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨m, hm⟩ := hdiv
      exact ⟨-m, by linarith⟩
    exact_mod_cast hme
  · have hndvd : ¬ ((q : ℤ) ∣ 8 * (x4 : ℤ) - 3) := by
      rintro ⟨m, hm⟩
      have hcast : ((8 * x4 + 3 * q - 3 : ℕ) : ℤ) = (8 * (x4 : ℤ) - 3) + 3 * (q : ℤ) := by omega
      have h0z : ((8 * x4 + 3 * q - 3 : ℕ) : ℤ) % (q : ℤ) = 0 := by
        rw [hcast, hm, show (q : ℤ) * m + 3 * (q : ℤ) = (q : ℤ) * (m + 3) by ring, Int.mul_emod_right]
      have h0 : (8 * x4 + 3 * q - 3) % q = 0 := by exact_mod_cast h0z
      have : Nat.beq ((8 * x4 + 3 * q - 3) % q) 0 = true := by rw [h0]; rfl
      simp [this] at hd4
    let a : ZMod q := ((8 * (x4 : ℤ) - 3 : ℤ) : ZMod q)
    have ha_ne : a ≠ 0 := fun h0 => hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0)
    let t : ℕ := ((k : ZMod q) * a⁻¹).val
    have ht_lt : t < q := ZMod.val_lt _
    have hlift_div : (q : ℤ) ∣ (t : ℤ) * (8 * (x4 : ℤ) - 3) - (k : ℤ) := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
      have ht_z : (t : ZMod q) = (k : ZMod q) * a⁻¹ := by simp [t]
      have ha_eq : (8 * (x4 : ZMod q) - 3) = a := by
        dsimp [a]; push_cast; rfl
      push_cast
      rw [ht_z, ha_eq, mul_assoc, inv_mul_cancel₀ ha_ne, mul_one, sub_self]
    refine ⟨x3, x4 + t * q, by nlinarith, by nlinarith, ?_⟩
    have hsh := poly10_shift_int x4 t q
    have hdiv : (Q : ℤ) ∣ ((polygonalNumber 9 x3 + polygonalNumber 10 (x4 + t * q) : ℕ) : ℤ) - (r : ℤ) := by
      obtain ⟨m1, hm1⟩ := hbase_div
      obtain ⟨m2, hm2⟩ := hlift_div
      refine ⟨m1 + m2 + 4 * (t : ℤ) ^ 2, ?_⟩
      have hs0_eq : (s0 : ℤ) = (polygonalNumber 9 x3 : ℤ) + (polygonalNumber 10 x4 : ℤ) := by
        simp [hs0_def]
      rw [hs0_eq] at hm1
      have hQz : (Q : ℤ) = (q : ℤ) ^ 2 := by exact_mod_cast hQ_def
      rw [hQz] at hm1 ⊢
      push_cast
      linear_combination hsh + hm1 + (q : ℤ) * hm2
    have hme : ((polygonalNumber 9 x3 + polygonalNumber 10 (x4 + t * q) : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (Q : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨m, hm⟩ := hdiv
      exact ⟨-m, by linarith⟩
    exact_mod_cast hme

private lemma poly9_modEq {m a b : ℕ} (hm : Odd m) (hab : a ≡ b [MOD m]) :
    polygonalNumber 9 a ≡ polygonalNumber 9 b [MOD m] := by
  have hz : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)] := Int.natCast_modEq_iff.mpr hab
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hz
  have h2 : ((m : ℤ)) ∣ 2 * ((polygonalNumber 9 b : ℤ) - (polygonalNumber 9 a : ℤ)) := by
    have h1 := poly9_two_mul_int a
    have h2 := poly9_two_mul_int b
    refine ⟨u * (7 * ((b : ℤ) + (a : ℤ)) - 5), ?_⟩
    linear_combination h2 - h1 + (7 * ((b : ℤ) + (a : ℤ)) - 5) * hu
  have hcop : IsCoprime ((m : ℤ)) (2 : ℤ) := by
    have hc : m.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
      have h0 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
      have h1 : m % 2 = 1 := Nat.odd_iff.mp hm; omega).symm
    simpa using Nat.isCoprime_iff_coprime.mpr hc
  have hd := hcop.dvd_of_dvd_mul_left h2
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)

private lemma poly10_modEq {m a b : ℕ} (hab : a ≡ b [MOD m]) :
    polygonalNumber 10 a ≡ polygonalNumber 10 b [MOD m] := by
  have hz : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)] := Int.natCast_modEq_iff.mpr hab
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hz
  have hd : ((m : ℤ)) ∣ (polygonalNumber 10 b : ℤ) - (polygonalNumber 10 a : ℤ) := by
    have h1 := poly10_int a
    have h2 := poly10_int b
    refine ⟨u * (4 * ((b : ℤ) + (a : ℤ)) - 3), ?_⟩
    linear_combination h2 - h1 + (4 * ((b : ℤ) + (a : ℤ)) - 3) * hu
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)

/-- **Smooth Hensel + CRT Surjectivity Theorem mod `89401 = 13² × 23²`**:
For every `r : ℕ`, there exist `x3, x4 < 89401` with
`(p₉(x₃) + p₁₀(x₄)) % 89401 = r % 89401`. -/
theorem poly9_add_poly10_surj_mod_89401 (r : ℕ) :
    ∃ x3 x4 : ℕ, x3 < 89401 ∧ x4 < 89401 ∧
      (polygonalNumber 9 x3 + polygonalNumber 10 x4) % 89401 = r % 89401 := by
  obtain ⟨a3, a4, _, _, ha⟩ := hensel_lift_sq 13 (by decide) (by norm_num) h_smooth_13 r
  obtain ⟨b3, b4, _, _, hb⟩ := hensel_lift_sq 23 (by decide) (by norm_num) h_smooth_23 r
  have hcop : Nat.Coprime 169 529 := by decide
  let crt3 := Nat.chineseRemainder hcop a3 b3
  let crt4 := Nat.chineseRemainder hcop a4 b4
  let x3 := crt3.val % 89401
  let x4 := crt4.val % 89401
  have hmul : 169 * 529 = 89401 := by norm_num
  have hmod169 : (polygonalNumber 9 x3 + polygonalNumber 10 x4) ≡ r [MOD 169] := by
    have hx3 : x3 ≡ a3 [MOD 169] := by
      have h1 : x3 ≡ crt3.val [MOD 169] := by
        rw [Nat.ModEq]; exact Nat.mod_mod_of_dvd crt3.val ⟨529, by norm_num⟩
      exact h1.trans crt3.property.1
    have hx4 : x4 ≡ a4 [MOD 169] := by
      have h1 : x4 ≡ crt4.val [MOD 169] := by
        rw [Nat.ModEq]; exact Nat.mod_mod_of_dvd crt4.val ⟨529, by norm_num⟩
      exact h1.trans crt4.property.1
    exact ((poly9_modEq (by decide : Odd 169) hx3).add (poly10_modEq hx4)).trans ha
  have hmod529 : (polygonalNumber 9 x3 + polygonalNumber 10 x4) ≡ r [MOD 529] := by
    have hx3 : x3 ≡ b3 [MOD 529] := by
      have h1 : x3 ≡ crt3.val [MOD 529] := by
        rw [Nat.ModEq]; exact Nat.mod_mod_of_dvd crt3.val ⟨169, by norm_num⟩
      exact h1.trans crt3.property.2
    have hx4 : x4 ≡ b4 [MOD 529] := by
      have h1 : x4 ≡ crt4.val [MOD 529] := by
        rw [Nat.ModEq]; exact Nat.mod_mod_of_dvd crt4.val ⟨169, by norm_num⟩
      exact h1.trans crt4.property.2
    exact ((poly9_modEq (by decide : Odd 529) hx3).add (poly10_modEq hx4)).trans hb
  have hmod89401 : (polygonalNumber 9 x3 + polygonalNumber 10 x4) ≡ r [MOD 89401] := by
    rw [← hmul]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod169, hmod529⟩
  exact ⟨x3, x4, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), hmod89401⟩

private lemma polygonalNumber_succ (k x : ℕ) (_hk : 2 ≤ k) :
    polygonalNumber k (x + 1) = polygonalNumber k x + (k - 2) * x + 1 := by
  have h1 := two_mul_tri (x + 1)
  have h2 := two_mul_tri x
  have htri : tri (x + 1) = tri x + x := by
    have : 2 * tri (x + 1) = 2 * (tri x + x) := by
      rw [h1, Nat.add_sub_cancel]
      rcases x with _ | y
      · simp [tri]
      · simp only [Nat.add_sub_cancel] at h2
        rw [show 2 * (tri (y + 1) + (y + 1)) = 2 * tri (y + 1) + 2 * (y + 1) by ring, h2]; ring
    omega
  simp only [polygonalNumber_eq_tri, htri]
  ring

private lemma polygonalNumber_mono (k : ℕ) (hk : 2 ≤ k) {a b : ℕ} (hab : a ≤ b) :
    polygonalNumber k a ≤ polygonalNumber k b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · have := ih h
      rw [polygonalNumber_succ k b hk]; omega
    · have : a = b + 1 := by omega
      subst this; exact le_refl _

private lemma conjecture2At5_of_five {n x0 x1 x2 x3 x4 : ℕ}
    (h : n = polygonalNumber 6 x0 + polygonalNumber 7 x1 + polygonalNumber 8 x2 +
      polygonalNumber 9 x3 + polygonalNumber 10 x4) :
    Conjecture2At 5 n := by
  refine ⟨![x0, x1, x2, x3, x4], ?_⟩
  rw [Fin.sum_univ_five]
  simpa [add_assoc] using h

private lemma conjecture2_m5_ge_N5 (n : ℕ) (hn : 59942269390 ≤ n) :
    Conjecture2At 5 n := by
  obtain ⟨x3, x4, hx3, hx4, hmod⟩ := poly9_add_poly10_surj_mod_89401 (n + 89401 - 61090)
  have hp9_le : polygonalNumber 9 x3 ≤ polygonalNumber 9 89400 :=
    polygonalNumber_mono 9 (by norm_num) (by omega)
  have hp10_le : polygonalNumber 10 x4 ≤ polygonalNumber 10 89400 :=
    polygonalNumber_mono 10 (by norm_num) (by omega)
  have hN5_eq : polygonalNumber 9 89400 + polygonalNumber 10 89400 + 61090 = 59942269390 := by
    norm_num [polygonalNumber]
  let rem := n - (polygonalNumber 9 x3 + polygonalNumber 10 x4)
  have hrem_mod : rem % 89401 = 61090 := by
    dsimp only [rem]
    have hm' : (polygonalNumber 9 x3 + polygonalNumber 10 x4) % 89401 = (n + 89401 - 61090) % 89401 := hmod
    omega
  have hrem_ge : 61090 ≤ rem := by omega
  let k := (rem - 61090) / 89401
  have hrem_eq : rem = 89401 * k + 61090 := by omega
  obtain ⟨x0, x1, x2, hx012⟩ := conjecture5_m5_pos_density_299 k
  rw [← hrem_eq] at hx012
  change rem = polygonalNumber 6 x0 + polygonalNumber 7 x1 + polygonalNumber 8 x2 at hx012
  exact conjecture2At5_of_five (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (by omega)

/-! ### Part 2: Pure-Kernel Finite Base `[0..15000]` and Two-Stage Polygonal Bootstrap -/

private def FourVarAt5 (n : ℕ) : Prop :=
  ∃ x0 x1 x2 x3 : ℕ,
    n = polygonalNumber 6 x0 + polygonalNumber 7 x1 + polygonalNumber 8 x2 + polygonalNumber 9 x3

private lemma conjecture2_m5_le_5 (n : ℕ) (hn : n ≤ 5) : Conjecture2At 5 n := by
  interval_cases n
  · exact conjecture2At5_of_five (x0 := 0) (x1 := 0) (x2 := 0) (x3 := 0) (x4 := 0) (by norm_num [polygonalNumber])
  · exact conjecture2At5_of_five (x0 := 1) (x1 := 0) (x2 := 0) (x3 := 0) (x4 := 0) (by norm_num [polygonalNumber])
  · exact conjecture2At5_of_five (x0 := 1) (x1 := 1) (x2 := 0) (x3 := 0) (x4 := 0) (by norm_num [polygonalNumber])
  · exact conjecture2At5_of_five (x0 := 1) (x1 := 1) (x2 := 1) (x3 := 0) (x4 := 0) (by norm_num [polygonalNumber])
  · exact conjecture2At5_of_five (x0 := 1) (x1 := 1) (x2 := 1) (x3 := 1) (x4 := 0) (by norm_num [polygonalNumber])
  · exact conjecture2At5_of_five (x0 := 1) (x1 := 1) (x2 := 1) (x3 := 1) (x4 := 1) (by norm_num [polygonalNumber])

private def check4VarList (cur : ℕ) : List ℕ → Bool
  | [] => true
  | w :: ws =>
    let x3 := w / 1000000
    let x0 := (w / 10000) % 100
    let x1 := (w / 100) % 100
    let x2 := w % 100
    Nat.beq (polygonalNumber 6 x0 + polygonalNumber 7 x1 + polygonalNumber 8 x2 + polygonalNumber 9 x3) cur &&
      check4VarList (cur + 1) ws

private def check3VarList (cur : ℕ) : List ℕ → Bool
  | [] => true
  | w :: ws =>
    let x0 := w / 10000
    let x1 := (w / 100) % 100
    let x2 := w % 100
    Nat.beq (polygonalNumber 6 x0 + polygonalNumber 7 x1 + polygonalNumber 8 x2) cur &&
      check3VarList (cur + 1) ws

private lemma fourVar_of_check4VarList : ∀ (ws : List ℕ) (cur n : ℕ),
    check4VarList cur ws = true → cur ≤ n → n < cur + ws.length → FourVarAt5 n
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | w :: ws, cur, n, hchk, h1, h2 => by
    simp only [check4VarList, Bool.and_eq_true, Nat.beq_eq] at hchk
    by_cases h : n = cur
    · subst h
      exact ⟨(w / 10000) % 100, (w / 100) % 100, w % 100, w / 1000000, hchk.1.symm⟩
    · exact fourVar_of_check4VarList ws (cur + 1) n hchk.2 (by omega) (by simp at h2; omega)

private lemma threeVar_of_check3VarList : ∀ (ws : List ℕ) (cur n : ℕ),
    check3VarList cur ws = true → cur ≤ n → n < cur + ws.length → Conjecture5At 5 n
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | w :: ws, cur, n, hchk, h1, h2 => by
    simp only [check3VarList, Bool.and_eq_true, Nat.beq_eq] at hchk
    by_cases h : n = cur
    · subst h
      exact ⟨w / 10000, (w / 100) % 100, w % 100, hchk.1.symm⟩
    · exact threeVar_of_check3VarList ws (cur + 1) n hchk.2 (by omega) (by simp at h2; omega)

private lemma poly_step_cover (P : ℕ → Prop) (k A B X : ℕ) (hk : 2 ≤ k) (hAB : A ≤ B)
    (hbase : ∀ m, A ≤ m → m ≤ B → P m)
    (hstep : ∀ x < X, (k - 2) * x + 1 ≤ B - A) :
    ∀ n, A ≤ n → n ≤ polygonalNumber k X + B →
      ∃ x ≤ X, polygonalNumber k x ≤ n ∧ P (n - polygonalNumber k x) := by
  induction X with
  | zero =>
    intro n h1 h2
    simp only [polygonalNumber_zero, zero_add] at h2
    exact ⟨0, le_refl 0, by simp [polygonalNumber], by simpa [polygonalNumber] using hbase n h1 h2⟩
  | succ X ih =>
    intro n h1 h2
    by_cases hle : n ≤ polygonalNumber k X + B
    · obtain ⟨x, hx, hpx, hP⟩ := ih (fun x hx' => hstep x (by omega)) n h1 hle
      exact ⟨x, by omega, hpx, hP⟩
    · have hsucc := polygonalNumber_succ k X hk
      have hst := hstep X (by omega)
      refine ⟨X + 1, le_refl _, by omega, hbase _ (by omega) (by omega)⟩

private def c4_0 : List ℕ :=
[
  20000, 200, 2, 102, 10102, 1010102, 2010101, 20200, 20002, 202, 10202, 30101, 300, 301, 10301, 3, 103, 10103, 20300, 20301,
  302, 10302, 203, 10203, 30202, 1030202, 20302, 30300, 400, 401, 10401, 30103, 1030103, 303, 4, 104, 402, 10402, 1010402, 20303,
  20004, 204, 10204, 30400, 30401, 1030401, 50200, 20204, 30303, 403, 501, 10501, 304, 10304, 50202, 20403, 20501, 502, 10502, 5,
  105, 10105, 40004, 20502, 30403, 20005, 205, 10205, 404, 10404, 503, 10503, 20205, 50400, 20404, 600, 601, 305, 10305, 50004,
  40304, 20600, 20601, 602, 10602, 30503, 50204, 40005, 40105, 504, 6, 106, 10106, 405, 10405, 20504, 603, 206, 10206, 20405,
  60004, 60104, 20603, 20206, 30504, 30006, 700, 701, 306, 10306, 1010306, 30603, 20700, 20701, 505, 604, 10604, 40504, 40006, 40106,
  20505, 20604, 30701, 30306, 406, 10406, 60105, 7, 107, 10107, 20406, 1020406, 60205, 20007, 207, 10207, 40306, 1040306, 50405, 30406,
  605, 10605, 800, 801, 10801, 307, 704, 10704, 20800, 20801, 802, 10802, 20704, 50306, 80004, 30605, 20802, 30800, 30801, 50505,
  30307, 407, 10407, 803, 10803, 30802, 70600, 20407, 40605, 20803, 8, 108, 10108, 40307, 40704, 90203, 20008, 208, 10208, 50207,
  60505, 60604, 507, 900, 901, 10901, 30108, 50800, 308, 10308, 20901, 902, 10902, 60007, 20308, 50802, 80601, 20902, 30900, 30901,
  60207, 1060207, 706, 10706, 408, 10408, 30902, 805, 607, 10607, 20408, 40900, 40901, 20805, 20607, 50008, 40308, 30706, 70007, 9,
  109, 10109, 30805, 904, 10904, 508, 209, 10209, 50900, 1000, 1001, 11001, 20209, 50308, 30009, 21000, 21001, 309, 806, 707,
  10707, 30209, 90504, 20309, 20806, 20707, 90405, 40009, 905, 10905, 1003, 608, 10608, 409, 10409, 1010409, 21003, 20608, 41001, 20409,
  80605, 70008, 70108, 30905, 50009, 31003, 30608, 40707, 30409, 1004, 11004, 50209, 110204, 60805, 10, 110, 10110, 90406, 41003, 906,
  1100, 210, 708, 10708, 31004, 20906, 21100, 20210, 1102, 11102, 30110, 60508, 310, 10310, 1005, 11005, 30210, 30708, 20310, 70607,
  609, 1103, 11103, 31102, 60806, 60707, 20609, 21103, 410, 10410, 40708, 70109, 120402, 1120402, 20410, 30609, 907, 10907, 808, 10808,
  1104, 11104, 20907, 30410, 20808, 1006, 11006, 50708, 40609, 510, 10510, 709, 10709, 30808, 130202, 11, 111, 1201, 11201, 51005,
  31006, 20011, 211, 10211, 1202, 1105, 11105, 60210, 20211, 81000, 21202, 21105, 31201, 311, 10311, 610, 10610, 1203, 11203, 908,
  10908, 20610, 1007, 11007, 40111, 20908, 60609, 809, 10809, 411, 10411, 71100, 31203, 20809, 30908, 20411, 1106, 11106, 90508, 71102,
  50011, 40311, 21106, 40610, 30411, 41203, 710, 10710, 1010710, 51202, 511, 10511, 20710, 130404, 80010, 40809, 20511, 1300, 1301, 11301,
  50610, 1205, 12, 112, 10112, 1008, 11008, 21205, 909, 212, 10212, 21008, 31300, 1107, 11107, 20212, 611, 10611, 1303, 11303,
  312, 10312, 810, 10810, 21303, 41300, 20312, 70111, 20810, 41205, 40012, 30611, 1206, 11206, 90210, 30312, 412, 1304, 11304, 110607,
  81104, 41107, 20412, 21304, 40611, 81006, 41303, 711, 10711, 80510, 40810, 30412, 31304, 20711, 1009, 11009, 1108, 512, 10512, 101004,
  21009, 50611, 1305, 910, 1401, 11401, 1011401, 50810, 21305, 1207, 11207, 1402, 11402, 80311, 60909, 13, 113, 10113, 30910, 31401,
  120408, 20013, 213, 612, 1403, 11403, 31402, 80809, 20213, 20612, 21403, 30113, 41401, 313, 10313, 90211, 71008, 30213, 30612, 20313,
  70212, 51108, 50512, 1404, 11404, 1109, 11109, 51305, 30313, 413, 10413, 21109, 1208, 11208, 712, 10712, 51402, 81300, 21208, 100510,
  20712, 40313, 61108, 60512, 911, 10911, 100111, 31208, 1405, 11405, 513, 10513, 100211, 41109, 1500, 1501, 11501, 40413, 50313, 30911,
  21500, 21501, 1502, 11502, 130009, 30513, 160501, 71108, 21502, 31500, 812, 10812, 40911, 71305, 14, 114, 613, 10613, 40513, 1406,
  1110, 214, 10214, 41501, 121102, 21406, 21110, 20214, 111201, 30014, 1011, 11011, 314, 1308, 1504, 11504, 21011, 80512, 20314, 21308,
  21504, 150704, 40014, 40114, 40613, 31011, 110610, 713, 414, 10414, 60911, 912, 10912, 20713, 20414, 50812, 1407, 11407, 41011, 1505,
  11505, 41308, 21407, 30414, 51406, 21505, 30912, 91009, 61502, 514, 1600, 1601, 11601, 80313, 31505, 20514, 1210, 11210, 1602, 11602,
  60014, 1111, 1309, 813, 10813, 31600, 31601, 21111, 21309, 20813, 1506, 1603, 11603, 31602, 80712, 614, 10614, 1012, 11012, 15,
  115, 10115, 150805, 21012, 41210, 20015, 215, 10215, 81405, 41111, 1604, 11604, 20215, 60713, 30015, 30115, 21604, 315, 10315, 41603,
  130011, 30215, 61407, 20315, 913, 10913, 714, 1507, 11507, 131202, 20913, 180204, 20714, 415, 10415, 1605, 11605, 1211, 11211, 20415,
  50614, 21605, 31507, 21211, 50015, 40315, 140410, 61111, 1112, 11112, 31605, 1700, 1701, 11701, 515, 10515, 61506, 21700, 21701, 1702,
  11702, 40415, 814, 10814, 100712, 21702, 1606, 11606, 20814, 30515, 1013, 11013, 1703, 11703, 31702, 111403, 21013, 30814, 21703, 41700,
  615, 10615, 40515, 60315, 101500, 31013, 20615, 31703, 71012, 80514, 16, 116, 10116, 51112, 41606, 30615, 20016, 216, 1311, 11311,
  41703, 61605, 81309, 914, 1212, 11212, 30116, 50814, 316, 10316, 21212, 715, 10715, 31311, 20316, 51013, 1705, 11705, 30914, 1509,
  11509, 1113, 11113, 30316, 416, 10416, 30715, 21113, 60814, 91210, 20416, 31705, 41212, 111502, 31509, 50016, 31113, 1800, 1801, 11801,
  140012, 100912, 50216, 21800, 21801, 516, 1608, 815, 10815, 1014, 11014, 20516, 21608, 20815, 131207, 21014, 50715, 60116, 1803, 11803,
  30516, 31608, 30815, 60216, 1411, 1312, 11312, 130213, 81112, 50416, 21411, 616, 10616, 31803, 1510, 11510, 161104, 1213, 11213, 31411,
  21510, 70016, 51800, 21213, 1707, 11707, 30616, 17, 117, 10117, 21707, 51608, 31213, 20017, 217, 1609, 11609, 120214, 150112, 31707,
  1114, 11114, 716, 10716, 61801, 317, 10317, 71705, 20716, 30217, 31609, 20317, 41707, 60815, 100913, 31114, 40117, 30716, 81311, 51510,
  30317, 417, 10417, 41609, 61803, 91703, 110614, 1708, 1900, 1901, 11901, 1412, 11412, 1806, 1015, 1511, 1902, 11902, 816, 10816,
  21015, 21511, 517, 10517, 20816, 51114, 31412, 50716, 20517, 1903, 1610, 11610, 100814, 30816, 60117, 21903, 1214, 11214, 81801, 41412,
  60217, 41806, 21214, 41511, 31903, 31610, 40816, 80815, 617, 10617, 1807, 11807, 51708, 51900, 20617, 71707, 1709, 11709, 41610, 916,
  10916, 51902, 21709, 30617, 41214, 1115, 11115, 50517, 101311, 190209, 18, 118, 10118, 1905, 11905, 51610, 20018, 218, 10218, 717,
  10717, 51214, 1512, 11512, 1413, 11413, 30118, 40916, 318, 10318, 21413, 1611, 11611, 1808, 11808, 51807, 61610, 1314, 11314, 21808,
  71901, 41905, 61214, 21314, 418, 1016, 11016, 40717, 31808, 70816, 20418, 1710, 2002, 12002, 60617, 817, 10817, 21710, 22002, 30418,
  31016, 1215, 11215, 170810, 50717, 518, 10518, 21215, 81900, 51413, 30817, 20518, 40418, 41016, 81015, 81511, 31215, 60118, 51808, 41710
]
private lemma hc4_0 : check4VarList 6 c4_0 = true := by decide +kernel
private lemma hl4_0 : c4_0.length = 1000 := by decide +kernel

private def c4_1 : List ℕ :=
[
  30518, 1907, 1809, 11809, 2004, 12004, 120016, 21907, 21809, 41215, 22004, 618, 10618, 40518, 60318, 1513, 917, 10917, 1612, 11612,
  50817, 21513, 20917, 1414, 11414, 101609, 30618, 91015, 70218, 2005, 12005, 30917, 1711, 11711, 151505, 22005, 81709, 61710, 21711, 19,
  119, 10119, 718, 10718, 1908, 11908, 219, 10219, 20718, 52004, 21908, 41414, 20219, 81905, 30019, 30119, 50618, 319, 10319, 31908,
  2006, 12006, 1017, 11017, 81413, 2100, 2101, 12101, 21017, 91709, 40718, 22100, 1216, 419, 10419, 32006, 70518, 31017, 818, 10818,
  32100, 32101, 60917, 90018, 20818, 40319, 2103, 12103, 30419, 51908, 41017, 1613, 11613, 1909, 519, 10519, 171501, 2007, 12007, 1712,
  11712, 32103, 50319, 22007, 91611, 2104, 12104, 51017, 1415, 11415, 52100, 22104, 32007, 1117, 11117, 101115, 121114, 51216, 1811, 918,
  619, 10619, 40519, 31415, 21811, 20918, 20619, 41712, 31117, 100717, 2105, 12105, 62101, 1316, 11316, 30619, 22105, 70219, 51909, 21316,
  2008, 12008, 52007, 81414, 51712, 32105, 22008, 40918, 1910, 11910, 52104, 719, 10719, 51415, 20, 120, 10120, 20719, 42105, 61909,
  20020, 220, 10220, 31910, 50918, 1018, 11018, 20220, 42008, 1217, 1614, 2200, 320, 10320, 61415, 21217, 21614, 22200, 20320, 1515,
  11515, 201205, 40020, 40120, 31217, 1812, 11812, 819, 420, 2009, 12009, 21812, 2203, 12203, 20420, 22009, 50719, 41217, 2107, 1416,
  11416, 100618, 30819, 30420, 22107, 21416, 50220, 32203, 101612, 520, 10520, 2204, 12204, 32107, 31416, 20520, 1118, 11118, 92100, 81712,
  42203, 60120, 21118, 140317, 30520, 82104, 32204, 41416, 919, 10919, 1317, 11317, 50819, 50420, 20919, 620, 2205, 12205, 60320, 42204,
  80619, 2108, 12108, 30919, 2010, 12010, 70120, 22108, 122002, 111612, 22010, 1714, 11714, 60819, 50520, 1615, 11615, 21714, 1813, 11813,
  71217, 21615, 72200, 40620, 21813, 61416, 720, 2206, 12206, 42108, 1516, 11516, 1218, 11218, 1019, 21, 121, 10121, 21218, 41714,
  21019, 20021, 221, 2301, 12301, 31516, 41813, 31218, 20221, 22301, 2109, 12109, 80320, 321, 10321, 42206, 1417, 11417, 32301, 20321,
  41218, 60620, 820, 2303, 2207, 2011, 12011, 62108, 20820, 421, 10421, 22011, 52206, 150816, 90220, 20421, 120119, 30820, 32303, 32207,
  32011, 40321, 2304, 12304, 30421, 1119, 11119, 50221, 22304, 80520, 521, 10521, 42207, 1318, 11318, 52109, 1715, 1814, 11814, 21318,
  31119, 51417, 21715, 920, 10920, 2110, 1616, 2208, 12208, 1913, 11913, 22110, 21616, 22208, 50421, 21913, 621, 10621, 30920, 60321,
  32110, 31616, 20621, 71218, 31913, 41814, 70021, 1517, 11517, 62303, 51119, 30621, 2012, 12012, 41616, 42208, 190415, 41913, 2306, 12306,
  141809, 1219, 11219, 91317, 22306, 110020, 80720, 721, 10721, 1020, 11020, 51616, 52208, 20721, 51913, 21020, 2209, 12209, 2400, 1418,
  11418, 50621, 22, 122, 10122, 21418, 2111, 12111, 20022, 222, 10222, 32209, 22111, 32400, 31418, 2307, 12307, 30022, 30122, 2403,
  322, 10322, 1815, 821, 10821, 22403, 20322, 1716, 1914, 11914, 32307, 40122, 50721, 21716, 21914, 30322, 422, 10422, 2404, 12404,
  1120, 11120, 1319, 1617, 11617, 2013, 12013, 42403, 21319, 21617, 41815, 2210, 12210, 32404, 50222, 31120, 41914, 522, 2308, 12308,
  32013, 111317, 62209, 2405, 921, 10921, 32210, 51815, 41120, 22405, 1518, 11518, 30522, 2112, 12112, 60222, 21518, 141712, 32405, 22112,
  71020, 50422, 111714, 622, 10622, 31518, 42308, 51319, 32112, 20622, 52013, 42405, 40921, 61716, 2406, 12406, 1220, 11220, 30622, 91616,
  22406, 42112, 21220, 52308, 62404, 111019, 61120, 2309, 1419, 11419, 1021, 11021, 2211, 1816, 722, 10722, 21021, 62210, 22211, 2500,
  2501, 12501, 32309, 31419, 1717, 11717, 22501, 2502, 12502, 30722, 21717, 2407, 12407, 22502, 32500, 23, 123, 10123, 41021, 31717,
  2503, 12503, 223, 10223, 200416, 190716, 1618, 11618, 20223, 60622, 822, 10822, 21618, 323, 10323, 32503, 20822, 1320, 11320, 2504,
  12504, 1121, 2310, 12310, 40123, 22504, 122109, 21121, 22310, 423, 10423, 82210, 31320, 62309, 2408, 12408, 31121, 32310, 40822, 1519,
  11519, 40323, 162103, 82405, 2505, 12505, 62501, 42504, 102400, 32408, 523, 922, 10922, 62502, 31519, 50822, 20523, 20922, 50323, 32505,
  130021, 60023, 42408, 72211, 1916, 11916, 30922, 41519, 60223, 2015, 1817, 11817, 42505, 100821, 50423, 2506, 623, 1221, 11221, 31916,
  111020, 22506, 20623, 1420, 11420, 2114, 12114, 1718, 11718, 21420, 32506, 22114, 31221, 21718, 80722, 50523, 50922, 1022, 11022, 82500,
  32114, 70822, 31718, 21022, 40623, 2600, 2601, 723, 10723, 51916, 62505, 22600, 2213, 2602, 12602, 1619, 11619, 60922, 22213, 22602,
  32600, 21619, 30723, 91021, 280406, 41022, 2603, 12603, 32602, 112404, 31619, 111120, 22603, 42600, 24, 124, 10124, 81320, 1321, 11321,
  20024, 224, 10224, 823, 10823, 2604, 12604, 20224, 1122, 11122, 2312, 12312, 324, 10324, 1520, 2508, 12508, 52213, 20324, 81519,
  2016, 1917, 11917, 31122, 82505, 32312, 22016, 21917, 424, 10424, 2115, 12115, 62601, 1818, 11818, 32016, 22115, 102502, 42312, 21818,
  40324, 61619, 41520, 30424, 923, 10923, 50224, 92408, 31818, 524, 10524, 2214, 12214, 51122, 122308, 20524, 1719, 11719, 42115, 2411,
  12411, 2606, 12606, 72213, 1222, 11222, 32214, 22606, 130821, 60823, 21222, 31719, 40923, 50424, 32411, 624, 10624, 40524, 51818, 31222,
  61520, 20624, 92015, 2313, 12313, 70024, 62016, 42411, 92506, 22313, 1023, 11023, 41222, 82602, 50524, 81619, 2700, 2701, 2607, 12607,
  91718, 51719, 22700, 22701, 2702, 12702, 724, 10724, 111320, 51222, 22702, 32700, 20724, 32607, 80024, 60524, 122501, 2017, 12017, 2510,
  12510, 2116, 12116, 22017, 1918, 1322, 2412, 12412, 52313, 181515, 21918, 21322, 22412, 101420, 32510, 1521, 2215, 12215, 120223, 25,
  125, 1123, 824, 10824, 151020, 20025, 225, 10225, 20824, 42116, 31521, 32215, 20225, 41322, 30025, 30125, 31123, 325, 10325, 130722,
  112015, 2705, 2314, 12314, 42215, 90324, 52116, 22705, 22314, 41123, 40824, 1720, 11720, 425, 10425, 121519, 32705, 21720, 111718, 20425,
  2511, 12511, 151716, 924, 10924, 40325, 22511, 50824, 30425, 20924, 2609, 1422, 2706, 12706, 525, 10525, 22609, 1223, 11223, 2413,
  12413, 40425, 50325, 21223, 92214, 22413, 31422, 32706, 42511, 30525, 72510, 1621, 11621, 121221, 32413, 71918, 51720, 21621, 2117, 12117,
  625, 10625, 40525, 60325, 22117, 41223, 20625, 2216, 12216, 1024, 11024, 70125, 2800, 1919, 11919, 21024, 51422, 52706, 22800, 21919,
  2802, 12802, 32216, 91023, 31024, 2610, 12610, 2315, 12315, 60924, 92701, 725, 10725, 2803, 12803, 32802, 51621, 1820, 1323, 11323,
  32610, 41919, 1522, 11522, 21323, 50625, 30725, 140423, 21522, 150722, 92017, 72511, 2708, 12708, 51024, 42315, 240117, 31522, 2414, 12414,
  1124, 11124, 71422, 72706, 22414, 41820, 21124, 825, 10825, 92215, 26, 126, 1721, 11721, 91123, 31124, 20026, 226, 10226, 61919,
  42708, 151618, 30825, 20226, 120424, 30026, 2611, 12611, 326, 10326, 82609, 62610, 22611, 62315, 20326, 40825, 102412, 52708, 40026, 40126
]
private lemma hc4_1 : check4VarList 1006 c4_1 = true := by decide +kernel
private lemma hl4_1 : c4_1.length = 1000 := by decide +kernel

private def c4_2 : List ℕ :=
[
  2513, 2118, 12118, 30326, 426, 10426, 22513, 22118, 925, 2019, 12019, 72802, 50825, 92511, 20925, 22019, 1224, 11224, 1622, 11622,
  80625, 202108, 21224, 30925, 21622, 526, 10526, 82216, 1920, 11920, 91223, 20526, 40426, 31622, 21920, 111918, 40925, 42019, 61721, 122313,
  30526, 101720, 161618, 2415, 12415, 2807, 12807, 82315, 192110, 22415, 102511, 626, 10626, 2612, 1025, 11025, 2710, 12710, 1821, 11821,
  21025, 2902, 12902, 51622, 21821, 92800, 30626, 22902, 32612, 31025, 50526, 32710, 82708, 31821, 2903, 1523, 11523, 1324, 11324, 2514,
  12514, 21523, 726, 10726, 42710, 22514, 41821, 80825, 2808, 12808, 31523, 60526, 31324, 2904, 12904, 70426, 50626, 30726, 52612, 1722,
  11722, 52710, 42903, 32808, 261801, 1125, 11125, 2218, 12218, 62415, 2119, 12119, 160623, 22218, 31722, 2317, 12317, 2711, 826, 10826,
  31125, 22317, 32218, 22711, 2020, 12020, 2613, 27, 127, 10127, 22020, 110625, 22613, 20027, 227, 10227, 72807, 2809, 12809, 32020,
  20227, 32613, 30027, 1424, 11424, 327, 10327, 72710, 60726, 1921, 11921, 1623, 11623, 92513, 42613, 21921, 40127, 21623, 31424, 926,
  10926, 427, 10427, 50826, 2515, 12515, 31623, 20427, 71324, 52020, 22515, 41424, 50027, 40327, 30926, 142017, 30427, 41921, 81821, 32515,
  180822, 62317, 527, 10527, 2712, 1822, 2907, 12907, 20527, 40427, 22712, 21822, 2810, 12810, 51921, 81523, 51623, 30527, 22810, 3000,
  3001, 13001, 80726, 62809, 50926, 1026, 11026, 3002, 627, 10627, 40527, 21026, 42712, 23002, 1524, 11524, 2219, 12219, 2318, 12318,
  3003, 13003, 1325, 11325, 22318, 2120, 12120, 43000, 21325, 2908, 12908, 2417, 1723, 11723, 71424, 22908, 40627, 22417, 21723, 727,
  10727, 92808, 41524, 102612, 32908, 2021, 12021, 31723, 43003, 111622, 41325, 22021, 53002, 2811, 12811, 2516, 1126, 2713, 12713, 22811,
  32021, 22516, 21126, 22713, 3005, 13005, 63001, 40727, 32811, 81921, 23005, 31126, 32713, 42021, 52908, 827, 1922, 11922, 2909, 12909,
  61524, 20827, 21922, 42516, 22909, 42713, 63003, 90227, 1425, 11425, 28, 128, 10128, 32909, 21425, 3006, 13006, 228, 10228, 70627,
  52516, 23006, 52713, 20228, 41922, 30028, 30128, 72219, 328, 10328, 33006, 62021, 1226, 11226, 20328, 141820, 927, 10927, 1823, 11823,
  2812, 12812, 20927, 30328, 428, 10428, 22812, 2319, 12319, 122612, 20428, 2220, 3007, 2910, 2418, 12418, 2714, 12714, 23007, 22910,
  22418, 60827, 22714, 131622, 40927, 528, 2121, 12121, 32910, 32418, 3100, 3101, 2517, 12517, 61425, 42319, 23100, 23101, 3102, 1525,
  11525, 32121, 1027, 11027, 23102, 21525, 33101, 32517, 21027, 50428, 132807, 628, 2022, 1326, 11326, 3008, 13008, 20628, 22022, 21326,
  42517, 2616, 12616, 122218, 61823, 91723, 30628, 22616, 31326, 103000, 3104, 13104, 90727, 2813, 2911, 12911, 23104, 52517, 63007, 22813,
  22911, 41326, 728, 10728, 51525, 33104, 92811, 51027, 20728, 1923, 11923, 60528, 62121, 1127, 11127, 3105, 13105, 30728, 43104, 21127,
  53008, 2715, 12715, 73007, 3009, 13009, 52616, 22715, 31127, 91922, 23009, 92909, 81226, 161820, 142710, 1625, 11625, 41923, 828, 1426,
  11426, 21625, 2320, 2419, 12419, 21426, 3106, 13106, 22320, 22419, 31625, 82220, 2221, 12221, 31426, 2518, 12518, 1824, 11824, 29,
  129, 2912, 12912, 21824, 71326, 20029, 229, 10229, 60728, 1227, 11227, 42419, 2814, 2122, 12122, 21227, 32912, 329, 2617, 928,
  10928, 30229, 81027, 3107, 13107, 20928, 92910, 32814, 32122, 23107, 63009, 53106, 30329, 429, 10429, 83008, 123003, 41227, 33107, 20429,
  42814, 42122, 51824, 93100, 50029, 2023, 3200, 3201, 13201, 62419, 1526, 11526, 2716, 12716, 529, 10529, 1725, 11725, 22716, 111425,
  20529, 33200, 21725, 52617, 50928, 1028, 3108, 3203, 13203, 30529, 1327, 11327, 23108, 23203, 2913, 12913, 21327, 73106, 41526, 62122,
  629, 10629, 33203, 60329, 41725, 31327, 3204, 13204, 1924, 11924, 52023, 53200, 23204, 41028, 21924, 30629, 132417, 2815, 2420, 12420,
  71227, 33204, 42913, 2321, 2519, 12519, 83106, 112714, 40629, 22321, 22519, 729, 10729, 32420, 43204, 3109, 1128, 11128, 32321, 2222,
  12222, 2618, 12618, 102813, 70429, 22222, 1626, 11626, 91625, 81227, 33109, 31128, 21626, 51924, 32222, 92320, 1427, 11427, 73201, 40729,
  62913, 31626, 1825, 11825, 41128, 70529, 2123, 829, 10829, 2717, 12717, 31427, 22123, 2914, 12914, 22717, 50729, 31825, 73203, 22914,
  53109, 32123, 30829, 62815, 32717, 72913, 52618, 83201, 32914, 62321, 3110, 13110, 1228, 11228, 30, 130, 10130, 42717, 21228, 3207,
  13207, 230, 10230, 131823, 2024, 12024, 83108, 20230, 929, 10929, 22024, 52123, 330, 10330, 20929, 72519, 30230, 122616, 20330, 32024,
  41228, 132714, 40030, 30929, 152908, 92716, 73109, 1527, 430, 10430, 72222, 132121, 42024, 21527, 20430, 3302, 13302, 51228, 82420, 2421,
  3013, 13013, 3208, 13208, 53207, 22421, 23013, 71427, 3303, 530, 2322, 3111, 13111, 1328, 1029, 11029, 22322, 23111, 2915, 12915,
  21029, 60130, 102716, 33303, 22915, 32322, 33111, 3304, 13304, 31029, 43208, 92420, 2223, 12223, 60929, 630, 10630, 40530, 22223, 43111,
  53302, 20630, 33304, 71228, 52421, 53013, 42915, 32223, 93109, 82717, 30630, 3209, 3305, 13305, 50530, 43304, 53111, 23209, 23305, 51029,
  42223, 63302, 120229, 1627, 11627, 1129, 730, 10730, 63208, 21627, 83110, 21129, 20730, 1826, 11826, 60530, 62322, 52223, 3112, 1428,
  11428, 30730, 92717, 3306, 13306, 21428, 73302, 132320, 31826, 23306, 72421, 41627, 80330, 33112, 31428, 171524, 53209, 53305, 33306, 73303,
  70530, 41826, 830, 10830, 71328, 71029, 3210, 13210, 20830, 2025, 12025, 43306, 23210, 143105, 90230, 22025, 102123, 30830, 51826, 82421,
  2521, 1229, 11229, 53112, 32025, 2620, 2422, 12422, 53306, 61627, 40830, 22620, 22422, 81328, 43210, 31, 131, 10131, 82915, 61826,
  32620, 2719, 231, 930, 1727, 11727, 1011727, 22719, 20231, 20930, 1528, 3113, 13113, 331, 3401, 13401, 21528, 23113, 30930, 20331,
  23401, 3402, 13402, 3308, 1926, 11926, 33113, 3211, 2818, 431, 10431, 2224, 12224, 23211, 3403, 13403, 33402, 22224, 33308, 31926,
  23403, 40331, 1329, 11329, 30431, 81129, 32224, 50231, 21329, 1030, 531, 10531, 41926, 3404, 13404, 21030, 20531, 31329, 50331, 23404,
  72025, 60031, 43403, 83306, 31030, 30531, 2917, 12917, 33404, 51926, 2125, 12125, 3309, 13309, 50431, 150129, 631, 10631, 3405, 13405,
  63401, 32917, 20631, 141028, 23405, 32125, 1628, 11628, 121228, 63308, 1827, 11827, 21628, 33405, 3212, 13212, 21827, 62224, 42125, 113303,
  1130, 11130, 73113, 171027, 40631, 31827, 2621, 731, 1429, 3406, 13406, 52917, 22621, 20731, 21429, 3016, 2720, 12720, 41827, 2423,
  2026, 12026, 22720, 31429, 33406, 22423, 22026, 3310, 13310, 101428, 33016, 32720, 62917, 23310, 32423, 32026, 41429, 2819, 12819, 53212,
  71030, 70531, 2324, 831, 10831, 51130, 3407, 13407, 22324, 20831, 121029, 52621, 23407, 51429, 53406, 43310, 1230, 11230, 30831, 102025,
  53016, 33407, 21230, 73309, 52423, 42819, 61130, 1728, 11728, 2918, 12918, 31230, 53310, 21728, 43407, 3115, 2225, 12225, 152321, 1529
]
private lemma hc4_2 : check4VarList 2006 c4_2 = true := by decide +kernel
private lemma hl4_2 : c4_2.length = 1000 := by decide +kernel

private def c4_3 : List ℕ :=
[
  11529, 1927, 32, 132, 931, 3501, 13501, 21927, 3311, 232, 10232, 23501, 3502, 13502, 23311, 20232, 31927, 30032, 23502, 30931,
  332, 10332, 91030, 33311, 30232, 3503, 13503, 33502, 62324, 41927, 40032, 23503, 3017, 13017, 52918, 30332, 432, 1330, 11330, 92917,
  33503, 2126, 12126, 21330, 3504, 13504, 51927, 22126, 40332, 50931, 1031, 11031, 31330, 2622, 12622, 62918, 21031, 532, 3409, 13409,
  2523, 12523, 62225, 20532, 23409, 31031, 3214, 13214, 32622, 3505, 13505, 63501, 2820, 1828, 11828, 1629, 11629, 53017, 2424, 12424,
  72918, 21629, 51330, 632, 10632, 40532, 3116, 13116, 31828, 20632, 31629, 63503, 23116, 32424, 43214, 51031, 73501, 2027, 2919, 12919,
  3506, 1131, 11131, 1430, 11430, 52523, 23506, 2325, 12325, 21430, 63504, 40632, 32027, 3410, 732, 10732, 31131, 52820, 31430, 23410,
  20732, 81927, 32325, 52424, 63409, 42027, 42919, 70432, 33410, 30732, 102026, 41430, 63214, 152915, 231722, 3018, 13018, 3507, 13507, 61828,
  80332, 23018, 40732, 23507, 62424, 53506, 51131, 2226, 3313, 13313, 832, 3215, 13215, 22226, 23313, 90032, 1729, 1231, 11231, 50732,
  73505, 82126, 21729, 21231, 1928, 11928, 33215, 61131, 123309, 61430, 21928, 31729, 31231, 62325, 1530, 11530, 43313, 73116, 40832, 31928,
  3508, 3601, 13601, 3117, 2722, 12722, 2623, 12623, 3602, 13602, 22722, 932, 10932, 2821, 12821, 33, 133, 10133, 2127, 2524,
  12524, 3603, 233, 10233, 22127, 22524, 30932, 23603, 20233, 43601, 30033, 30133, 42722, 333, 10333, 103503, 33603, 30233, 1331, 11331,
  3604, 13604, 61729, 2425, 12425, 53508, 23604, 3314, 13314, 433, 10433, 52623, 111927, 23314, 80732, 20433, 50932, 1032, 11032, 73313,
  50033, 3412, 1829, 11829, 3019, 3605, 13605, 23412, 21829, 63117, 533, 10533, 31032, 93506, 63602, 43314, 20533, 31829, 2326, 12326,
  2028, 12028, 60133, 51331, 22326, 30533, 22028, 63603, 52425, 43412, 41829, 73508, 43019, 32326, 50433, 32028, 633, 10633, 40533, 60333,
  120931, 111031, 20633, 152818, 1431, 11431, 3118, 13118, 1132, 11132, 21431, 30633, 23118, 63314, 21132, 50533, 120332, 102325, 141130, 31431,
  83508, 33118, 162422, 31132, 2227, 12227, 82623, 733, 10733, 71331, 22227, 63605, 3315, 3607, 3413, 13413, 41132, 2723, 12723, 23607,
  2822, 12822, 30733, 22723, 62326, 2624, 12624, 33315, 33607, 33413, 133501, 1730, 11730, 1929, 2921, 12921, 73605, 21730, 81331, 3217,
  13217, 43607, 43413, 833, 1232, 3511, 13511, 83314, 31929, 20833, 21232, 23511, 50733, 42624, 33217, 1531, 3608, 13608, 30833, 3020,
  13020, 2128, 3701, 13701, 83019, 23020, 90333, 22128, 23701, 3702, 13702, 33608, 41232, 43511, 2426, 12426, 32128, 33701, 51929, 52921,
  22426, 100932, 3703, 13703, 933, 10933, 62822, 43020, 23703, 32426, 20933, 62624, 100233, 3414, 34, 134, 10134, 33703, 70733, 23414,
  20034, 234, 10234, 3316, 13316, 1332, 11332, 20234, 33414, 23316, 30134, 21332, 334, 10334, 53702, 2327, 12327, 1830, 11830, 52426,
  31332, 22327, 40034, 21830, 71929, 63020, 3705, 13705, 434, 2029, 1033, 1631, 11631, 41332, 20434, 22029, 21033, 21631, 53414, 50034,
  40334, 33705, 3218, 13218, 32029, 31033, 31631, 73608, 23218, 534, 10534, 81730, 72128, 2823, 12823, 20534, 2724, 3706, 13706, 22823,
  3610, 2922, 12922, 23706, 30534, 72426, 23610, 2228, 12228, 63316, 2625, 1432, 11432, 22228, 52029, 634, 10634, 21432, 3415, 13415,
  3021, 1133, 11133, 61830, 23415, 3513, 13513, 21133, 43610, 42922, 30634, 23513, 63705, 33415, 3707, 2526, 12526, 61631, 42625, 41432,
  3317, 13317, 53706, 40634, 80933, 53610, 734, 10734, 1930, 11930, 3120, 13120, 1731, 11731, 21930, 33317, 23120, 73705, 21731, 62823,
  50634, 3611, 13611, 31930, 102921, 33120, 51133, 23611, 43317, 103217, 2129, 2427, 12427, 62228, 40734, 82327, 22129, 1233, 11233, 53707,
  41731, 60634, 834, 10834, 63415, 32129, 32427, 3800, 3801, 13801, 81033, 3219, 13219, 23800, 23801, 3802, 13802, 23219, 42129, 42427,
  63707, 23802, 33800, 33801, 3514, 13514, 33219, 131829, 3803, 3416, 13416, 73021, 60734, 82823, 23803, 23416, 43801, 83706, 2328, 12328,
  83610, 82922, 51233, 934, 10934, 73707, 3709, 3804, 3612, 13612, 82625, 73317, 2824, 12824, 2923, 12923, 43803, 43416, 1333, 35,
  135, 2725, 12725, 3318, 2030, 12030, 235, 3022, 13022, 23318, 22030, 40934, 3805, 13805, 30035, 30135, 32725, 335, 1632, 11632,
  42824, 2626, 12626, 20335, 21632, 110034, 41333, 22626, 40135, 1034, 11034, 3121, 13121, 435, 10435, 21034, 2229, 12229, 73800, 20435,
  43805, 3710, 13710, 3806, 13806, 40335, 33121, 23710, 30435, 3515, 13515, 32229, 2527, 12527, 535, 10535, 33710, 41034, 22527, 43121,
  20535, 3613, 13613, 51632, 1433, 11433, 3220, 13220, 83801, 30535, 21433, 43806, 23220, 63022, 51034, 83802, 33613, 43515, 50435, 31433,
  635, 10635, 40535, 60335, 61632, 72923, 20635, 62626, 53806, 1931, 11931, 70135, 41433, 121830, 2428, 12428, 100734, 52527, 73022, 1732,
  11732, 93801, 3711, 13711, 31931, 2130, 12130, 63710, 23711, 32428, 210431, 735, 3319, 13319, 31732, 63515, 113513, 20735, 23319, 80035,
  32130, 82725, 42428, 3808, 13808, 50635, 30735, 33319, 133316, 23808, 43711, 92328, 63220, 2924, 12924, 1533, 1234, 2825, 3900, 3901,
  3023, 13023, 21234, 22825, 23900, 23901, 3902, 835, 10835, 81034, 31533, 31234, 2726, 12726, 33901, 33023, 50735, 53319, 3122, 3903,
  13903, 33902, 30835, 41533, 23122, 23903, 43900, 32726, 43023, 3418, 13418, 62130, 3809, 13809, 33903, 23418, 103709, 60735, 2627, 12627,
  42726, 51234, 52825, 53900, 22627, 1832, 11832, 3221, 935, 10935, 71732, 21832, 50835, 23221, 20935, 113514, 72130, 1334, 11334, 62924,
  31832, 61533, 33221, 3905, 13905, 63901, 42627, 90535, 101632, 23905, 36, 136, 10136, 41832, 53418, 2528, 12528, 236, 10236, 81732,
  132526, 22528, 83711, 20236, 63122, 3615, 13615, 3320, 336, 10336, 32528, 23615, 30236, 23320, 1035, 11035, 150234, 3517, 13517, 40136,
  21035, 163511, 3713, 13713, 436, 10436, 133611, 92428, 23713, 31035, 20436, 61832, 33517, 43615, 60935, 43320, 40336, 33713, 83900, 30436,
  52528, 153705, 41035, 1434, 11434, 536, 10536, 80835, 122824, 21434, 43713, 3907, 13907, 50336, 113806, 120035, 1932, 11932, 2925, 3024,
  13024, 62528, 21932, 60236, 22925, 1135, 2131, 12131, 2826, 12826, 92825, 636, 1733, 11733, 22826, 102130, 152922, 20636, 21733, 43907,
  31135, 32131, 70136, 32826, 41932, 81832, 30636, 31733, 51434, 2727, 12727, 93122, 93903, 41135, 3222, 13222, 3616, 13616, 73320, 40636,
  23222, 3714, 736, 10736, 32727, 71035, 101234, 23714, 20736, 33222, 51135, 33616, 133022, 52826, 1534, 4001, 14001, 30736, 91832, 212424,
  3518, 1235, 4002, 14002, 43616, 63024, 23518, 21235, 3321, 13321, 34001, 61135, 62131, 163706, 23321, 3812, 13812, 34002, 836, 10836,
  203508, 23812, 41534, 3909, 13909, 121931, 53714, 50736, 43518, 23909, 33812, 113023, 2032, 12032, 4004, 14004, 43321, 72131, 1833, 11833,
  24004, 90336, 63616, 43812, 2529, 12529, 40836, 32032, 60736, 34004, 22529, 43909, 2231, 3420, 13420, 93713, 81932, 90436, 22231, 936
]
private lemma hc4_3 : check4VarList 3006 c4_3 = true := by decide +kernel
private lemma hl4_3 : c4_3.length = 1000 := by decide +kernel

private def c4_4 : List ℕ :=
[
  10936, 64001, 1335, 11335, 153416, 20936, 3715, 13715, 21335, 112627, 1634, 11634, 23715, 3617, 13617, 103615, 21634, 31335, 3910, 13910,
  42231, 33715, 123902, 51833, 3025, 13025, 74001, 37, 137, 2926, 3124, 13124, 71235, 20037, 237, 10237, 23124, 52231, 2430, 12430,
  20237, 43617, 30037, 30137, 22430, 337, 10337, 3223, 13223, 3519, 13519, 20337, 43025, 23223, 73909, 23519, 40137, 42926, 43124, 63420,
  30337, 437, 10437, 53910, 33519, 60936, 42430, 4007, 1435, 1933, 11933, 133902, 2728, 2132, 12132, 3322, 13322, 43519, 22728, 3911,
  13911, 23322, 537, 10537, 31933, 23911, 120036, 32728, 20537, 40437, 33322, 1734, 11734, 60037, 33911, 44007, 1136, 3716, 13716, 102727,
  42728, 42132, 21136, 2331, 12331, 180634, 31734, 3814, 637, 10637, 2629, 12629, 33716, 23814, 3421, 13421, 3618, 13618, 32331, 41734,
  23421, 73124, 23618, 30637, 41136, 32629, 83715, 50537, 133905, 33421, 81634, 33618, 104002, 64007, 61435, 4100, 4101, 14101, 42629, 737,
  10737, 24100, 24101, 4102, 14102, 20737, 3912, 13912, 52331, 24102, 34100, 34101, 1236, 11236, 30737, 52629, 4103, 14103, 21236, 2530,
  12530, 33912, 24103, 44100, 3520, 2033, 12033, 31236, 101833, 62331, 23520, 22033, 111235, 63814, 32530, 837, 10837, 1834, 11834, 2232,
  12232, 20837, 63618, 21834, 44103, 22232, 2927, 12927, 54102, 81933, 30837, 53912, 3815, 13815, 3717, 13717, 103715, 51236, 23815, 70637,
  4105, 14105, 64101, 40837, 52530, 41834, 24105, 33815, 2828, 12828, 52033, 81734, 63912, 1336, 4010, 1635, 937, 10937, 61236, 2431,
  12431, 21635, 20937, 32828, 52232, 3619, 13619, 74101, 31336, 34010, 31635, 4106, 14106, 111335, 32431, 90537, 42828, 24106, 153905, 53717,
  33619, 2729, 12729, 41635, 40937, 54105, 34106, 22729, 122032, 91136, 38, 138, 10138, 43619, 121833, 73520, 20038, 238, 10238, 44106,
  51635, 50937, 1037, 11037, 52431, 30038, 2133, 12133, 338, 10338, 53619, 183710, 22133, 133321, 20338, 4011, 14011, 31037, 40038, 1436,
  11436, 24011, 60937, 3816, 438, 2630, 12630, 103716, 94100, 23816, 2332, 12332, 90737, 102331, 31436, 50038, 1735, 3718, 3914, 13914,
  32630, 173023, 21735, 23718, 23914, 538, 10538, 41436, 170835, 94103, 72431, 4108, 14108, 1137, 11137, 193805, 60038, 24108, 42332, 21137,
  30538, 120337, 74106, 60238, 41735, 43718, 3126, 13126, 31137, 50438, 52630, 638, 3027, 13027, 60338, 52332, 80937, 20638, 23027, 44108,
  2531, 4200, 4012, 14012, 121435, 61436, 22531, 3324, 13324, 2928, 1536, 11536, 130037, 23324, 43126, 22928, 21536, 34012, 51137, 40638,
  4109, 14109, 738, 10738, 2034, 12034, 24109, 94010, 20738, 1237, 11237, 53126, 2233, 12233, 3423, 13423, 50638, 2829, 12829, 32034,
  3817, 4204, 1835, 3915, 13915, 52531, 23817, 24204, 21835, 23915, 40738, 143617, 32829, 131435, 52928, 33817, 34204, 31835, 838, 10838,
  42233, 202626, 43423, 83816, 20838, 42829, 2432, 12432, 43817, 44204, 41835, 43915, 3522, 13522, 51237, 4013, 2730, 12730, 23522, 53423,
  250033, 24013, 22730, 73027, 171434, 53817, 1636, 11636, 53915, 203515, 1337, 11337, 21636, 74012, 42432, 61237, 21337, 4206, 14206, 938,
  10938, 31636, 193901, 24206, 42730, 20938, 63817, 64204, 61835, 63915, 93718, 52432, 34206, 70738, 30938, 72034, 102133, 53522, 41337, 153025,
  54013, 3621, 13621, 72233, 60838, 2134, 2631, 12631, 72829, 82928, 81536, 22134, 22631, 1935, 3916, 13916, 4111, 14111, 63522, 39,
  139, 10139, 3226, 2333, 12333, 1038, 239, 10239, 23226, 22333, 124010, 21038, 3325, 13325, 4014, 3028, 1437, 339, 10339, 110338,
  24014, 23028, 21437, 20339, 44111, 60938, 53621, 1736, 11736, 34014, 33028, 31437, 30339, 439, 10439, 90738, 103126, 4208, 2929, 12929,
  43325, 3720, 13720, 24208, 22929, 40339, 82432, 2532, 12532, 113914, 51038, 50239, 34208, 22532, 539, 10539, 1138, 11138, 121037, 54014,
  20539, 40439, 21138, 4112, 14112, 3523, 13523, 190436, 63226, 24112, 81337, 23523, 2830, 4301, 14301, 42532, 72134, 72631, 22830, 24301,
  639, 10639, 40539, 52929, 41138, 73916, 4209, 1537, 11537, 2035, 12035, 2234, 12234, 4303, 14303, 22035, 71038, 22234, 113324, 4015,
  14015, 34209, 31537, 64208, 32035, 24015, 32234, 63720, 3622, 13622, 53523, 739, 1238, 1836, 11836, 41537, 84111, 2731, 12731, 2433,
  12433, 44303, 61138, 22731, 70439, 22433, 30739, 31238, 31836, 64112, 132630, 54209, 32731, 111835, 32433, 83028, 4113, 4305, 14305, 40739,
  41238, 4210, 14210, 24305, 54015, 42731, 60639, 839, 10839, 94111, 130538, 34113, 34305, 20839, 74112, 62035, 34210, 51238, 51836, 3227,
  13227, 83720, 3721, 1637, 11637, 23227, 3128, 13128, 4306, 14306, 90339, 70639, 23128, 1338, 11338, 40839, 81138, 33721, 3425, 13425,
  72035, 33128, 54305, 34306, 3029, 13029, 54210, 43227, 939, 10939, 2135, 12135, 50839, 33425, 3918, 13918, 22135, 173618, 210236, 33029,
  23918, 41338, 2334, 12334, 1936, 4307, 14307, 53721, 22334, 33918, 21936, 24307, 43029, 2930, 12930, 4114, 14114, 32334, 42135, 22930,
  34307, 24114, 43918, 53425, 111935, 63227, 94301, 3820, 13820, 53029, 34114, 80739, 41936, 23820, 40, 140, 10140, 82731, 70839, 1438,
  2533, 240, 10240, 44114, 1737, 11737, 22533, 20240, 4308, 14308, 21737, 132432, 340, 2831, 12831, 32533, 30240, 73128, 20340, 22831,
  54114, 84210, 40040, 34308, 71338, 91238, 91836, 30340, 440, 4212, 14212, 64307, 41737, 160238, 20440, 24212, 44308, 101537, 112532, 50040,
  40340, 42831, 83721, 30440, 34212, 1139, 11139, 4017, 4400, 540, 10540, 21139, 121437, 24017, 24400, 20540, 2235, 4309, 14309, 163816,
  2036, 12036, 22235, 3919, 2732, 12732, 22036, 60240, 80939, 4403, 1538, 11538, 34309, 41139, 54212, 640, 10640, 40540, 2434, 12434,
  3327, 13327, 3228, 13228, 22434, 31538, 23327, 104305, 4404, 3426, 1837, 11837, 42732, 32434, 24404, 3129, 13129, 33228, 41538, 74308,
  133028, 1239, 4213, 14213, 33426, 31837, 740, 10740, 3821, 3525, 13525, 61139, 4310, 4405, 14405, 23525, 31239, 34213, 24310, 3030,
  13030, 30740, 62235, 33821, 33525, 23030, 2633, 12633, 34405, 41239, 44213, 141935, 22633, 54404, 33030, 51837, 43821, 43525, 74017, 74400,
  3624, 13624, 840, 10840, 4406, 14406, 1638, 11638, 20840, 84212, 4018, 4116, 14116, 53821, 2931, 12931, 24018, 24116, 54405, 34406,
  22931, 2136, 1339, 11339, 53030, 34018, 34116, 2335, 12335, 32931, 40840, 52633, 44406, 4311, 14311, 63525, 32136, 31339, 3920, 13920,
  73426, 1937, 3723, 940, 10940, 53624, 73129, 21937, 23723, 20940, 41339, 51638, 62633, 33920, 101737, 42335, 31937, 33723, 30940, 2534,
  2832, 12832, 83228, 74310, 74405, 22534, 22832, 51339, 60840, 41937, 43723, 40940, 52335, 92036, 32534, 32832, 64018, 64116, 54311, 104212,
  62931, 81239, 84213, 53920, 4408, 14408, 51937, 1738, 1439, 1040, 11040, 73624, 84310, 21738, 21439, 41, 141, 10141, 104400, 34408,
  4312, 14312, 241, 3328, 13328, 52832, 3427, 13427, 4117, 14117, 30041, 3229, 13229, 341, 10341, 34312, 41439, 2733, 12733, 4019,
  3526, 13526, 80840, 22733, 40141, 24019, 4215, 2236, 12236, 441, 3130, 13130, 24215, 4409, 14409, 20441, 23130, 2037, 12037, 24409
]
private lemma hc4_4 : check4VarList 4006 c4_4 = true := by decide +kernel
private lemma hl4_4 : c4_4.length = 1000 := by decide +kernel

private def c4_5 : List ℕ :=
[
  1140, 11140, 32236, 2435, 12435, 3625, 13625, 44019, 34409, 22435, 541, 10541, 32037, 54117, 44215, 31140, 20541, 40441, 32435, 1539,
  3031, 13031, 52733, 80940, 54019, 21539, 23031, 92931, 41140, 4504, 14504, 42435, 52236, 1838, 11838, 24504, 641, 10641, 40541, 21838,
  71040, 3724, 13724, 62733, 34504, 2634, 12634, 23724, 4410, 14410, 53625, 22634, 64215, 62236, 4505, 14505, 1240, 11240, 132831, 64409,
  24505, 2932, 12932, 34410, 40641, 53031, 61140, 741, 10741, 34505, 74019, 4118, 14118, 20741, 54504, 80041, 32932, 4216, 14216, 172929,
  70441, 50641, 30741, 24216, 41240, 4506, 14506, 160739, 3823, 13823, 52634, 24506, 34216, 54410, 4020, 1639, 11639, 82733, 2137, 12137,
  24020, 21639, 60641, 841, 10841, 44216, 52932, 63724, 90041, 4411, 14411, 62634, 4314, 2833, 12833, 24411, 43823, 1340, 11340, 22833,
  64505, 94117, 4507, 14507, 1938, 11938, 42137, 34314, 24507, 3428, 13428, 40841, 3329, 13329, 104408, 23428, 72634, 3527, 13527, 31938,
  44314, 42833, 90441, 23527, 941, 10941, 3230, 13230, 50841, 84504, 20941, 64506, 23230, 81838, 54411, 144309, 3626, 13626, 52833, 30941,
  43329, 33230, 23626, 90541, 62137, 4508, 14508, 54507, 74216, 51938, 103526, 3131, 13131, 93031, 4217, 14217, 1739, 11739, 64314, 62833,
  4119, 14119, 21739, 1440, 11440, 74020, 3725, 13725, 64507, 21440, 1041, 11041, 23725, 44508, 70841, 34119, 21041, 4315, 14315, 43131,
  74411, 33725, 42, 142, 2237, 12237, 132136, 3032, 13032, 242, 10242, 41440, 34315, 23032, 2436, 4021, 4601, 14601, 30142, 32237,
  342, 10342, 24601, 4602, 14602, 44315, 20342, 3824, 13824, 24602, 34021, 34601, 42237, 23824, 112435, 30342, 442, 10442, 34602, 123328,
  64217, 1141, 11141, 44021, 44601, 132832, 64119, 21141, 40342, 4413, 2635, 12635, 53032, 122733, 1540, 4604, 14604, 542, 10542, 52436,
  21540, 24604, 1839, 11839, 34413, 32635, 83230, 71739, 21839, 4510, 14510, 74119, 30542, 63032, 71440, 24510, 83626, 4218, 14218, 3923,
  4605, 14605, 41540, 642, 10642, 23923, 24605, 111240, 4316, 14316, 41839, 83131, 34218, 63824, 24316, 4120, 14120, 1241, 3429, 13429,
  3528, 13528, 50542, 21241, 23429, 44218, 23528, 3330, 13330, 93626, 34120, 4606, 2834, 3627, 742, 2337, 12337, 24606, 22834, 23627,
  20742, 2138, 12138, 44120, 53923, 41241, 34606, 3231, 4414, 14414, 1640, 11640, 71141, 23231, 24414, 2536, 12536, 3726, 13726, 44606,
  42834, 22536, 4022, 14022, 112833, 31640, 64605, 83824, 4607, 14607, 842, 10842, 33726, 1939, 11939, 43231, 20842, 34022, 1341, 11341,
  52337, 64120, 90242, 34607, 21341, 30842, 52138, 92436, 31939, 84413, 44022, 74605, 3825, 13825, 70642, 51640, 44607, 64606, 23825, 63627,
  52536, 2735, 12735, 143625, 151040, 4317, 4219, 14219, 71241, 73429, 150041, 942, 10942, 54607, 64414, 50842, 32735, 4512, 14512, 83923,
  3033, 13033, 74606, 24512, 73627, 70742, 23033, 91540, 64022, 42735, 90542, 1740, 11740, 4415, 14415, 33033, 4121, 14121, 3924, 13924,
  83528, 71640, 24121, 132137, 1441, 11441, 31740, 2238, 12238, 222333, 21441, 2437, 12437, 22238, 80742, 82337, 50942, 1042, 11042, 31441,
  4609, 14609, 32238, 21042, 44121, 53033, 4700, 4701, 14701, 2039, 12039, 64317, 24700, 2934, 4702, 43, 143, 10143, 54415, 22934,
  24702, 2636, 243, 10243, 32039, 41042, 63033, 4703, 14703, 3529, 4513, 14513, 52238, 343, 10343, 4023, 3628, 13628, 81341, 20343,
  93231, 24023, 23628, 40043, 33529, 34513, 4704, 14704, 1142, 443, 10443, 33628, 24704, 62238, 3727, 1541, 11541, 1840, 11840, 54702,
  23727, 4220, 14220, 21840, 4416, 14416, 52636, 24220, 114218, 33727, 543, 4705, 14705, 64701, 3232, 13232, 20543, 2835, 12835, 34416,
  23232, 53628, 43727, 3826, 13826, 30543, 34705, 62636, 60243, 23826, 121540, 54704, 32835, 51142, 50443, 63529, 643, 10643, 2338, 12338,
  51541, 64023, 4706, 4122, 1242, 11242, 54220, 70143, 24706, 4514, 2139, 3133, 2537, 12537, 61142, 24514, 4611, 14611, 22537, 31242,
  63727, 61541, 24611, 3925, 13925, 32139, 33133, 743, 10743, 23925, 44706, 1641, 11641, 20743, 84702, 80043, 60543, 21641, 33925, 4707,
  14707, 50643, 30743, 52338, 44611, 24707, 31641, 54706, 1940, 11940, 84513, 43925, 2736, 12736, 21940, 40743, 53133, 4319, 14319, 3034,
  13034, 4417, 14417, 843, 10843, 1342, 11342, 24417, 53925, 20843, 61242, 21342, 34319, 123726, 4024, 14024, 34417, 63133, 30843, 141141,
  24024, 84220, 4221, 4612, 14612, 44319, 90343, 43034, 24221, 24612, 80543, 40843, 133330, 41342, 4515, 14515, 104700, 34221, 34612, 94704,
  24515, 72139, 44024, 72537, 943, 3629, 13629, 74611, 50843, 34515, 20943, 23629, 1741, 11741, 2438, 12438, 2239, 3728, 2935, 12935,
  22438, 124317, 22239, 23728, 22935, 63034, 103628, 31741, 54612, 32438, 74707, 1442, 11442, 32935, 172833, 3332, 4123, 14123, 2637, 12637,
  3827, 13827, 4800, 4801, 2040, 12040, 23827, 80743, 24800, 24801, 1043, 11043, 74417, 32637, 70843, 33827, 4613, 14613, 34801, 32040,
  64515, 52239, 24613, 4803, 4418, 14418, 42637, 3233, 13233, 24803, 24418, 34613, 4320, 14320, 44, 144, 10144, 84319, 24320, 34418,
  20044, 244, 4804, 14804, 44613, 4516, 4710, 14710, 2836, 12836, 30144, 24516, 344, 10344, 22836, 43233, 30244, 34804, 1841, 11841,
  34516, 1143, 1542, 11542, 21841, 72438, 63827, 4805, 444, 4222, 3134, 13134, 53233, 24805, 20444, 24222, 23134, 31542, 91342, 4025,
  14025, 101641, 34805, 30444, 34222, 24025, 41841, 2339, 12339, 544, 10544, 54710, 81741, 22339, 34025, 2538, 12538, 44222, 4806, 14806,
  60044, 22538, 32339, 51841, 24806, 2140, 12140, 4711, 14711, 103034, 32538, 22140, 54805, 24711, 54222, 644, 10644, 1243, 11243, 123826,
  32140, 20644, 34711, 21243, 3035, 13035, 44806, 61143, 61542, 2737, 12737, 92935, 31243, 4419, 14419, 4124, 14124, 74710, 1642, 11642,
  3630, 13630, 4517, 14517, 21642, 3531, 744, 10744, 24517, 1941, 11941, 23531, 20744, 4321, 14321, 21941, 94801, 34517, 74805, 24321,
  33531, 3432, 13432, 3828, 13828, 84516, 41642, 23432, 34321, 23828, 44517, 62140, 80344, 43531, 4712, 14712, 33432, 41941, 1343, 11343,
  4615, 14615, 844, 10844, 21343, 53630, 24615, 54517, 3333, 2936, 12936, 3927, 13927, 31343, 23333, 22936, 72140, 23927, 54321, 64419,
  101043, 64124, 4223, 2439, 12439, 90344, 33927, 82339, 24223, 22439, 40844, 2240, 12240, 104803, 91143, 61941, 43333, 22240, 32439, 1742,
  11742, 2638, 12638, 944, 10944, 21742, 3234, 4809, 14809, 20944, 4026, 14026, 23234, 24809, 31742, 80644, 24026, 70744, 30944, 42240,
  64712, 33234, 34809, 4900, 1443, 2041, 12041, 4713, 4420, 14420, 21443, 4902, 14902, 24713, 24420, 44809, 52240, 24902, 34900, 31443,
  32041, 143925, 34713, 34420, 4903, 2837, 12837, 121442, 50944, 1044, 11044, 4616, 14616, 42041, 122637, 3135, 13135, 24616, 124800, 34903,
  4125, 14125, 4810, 4904, 14904, 61742, 24125, 62638, 24810, 24904, 33135, 91642, 44903, 42837, 72439, 34125, 54902, 34810, 34904, 45,
  145, 10145, 72240, 43135, 154514, 1842, 245, 10245, 4905, 14905, 44810, 21842, 20245, 64713, 24905, 1543, 11543, 345, 10345, 102737
]
private lemma hc4_5 : check4VarList 5006 c4_5 = true := by decide +kernel
private lemma hl4_5 : c4_5.length = 1000 := by decide +kernel

private def c4_6 : List ℕ :=
[
  1144, 3631, 2340, 12340, 2539, 12539, 4714, 14714, 22340, 114806, 22539, 62837, 3532, 445, 10445, 3036, 13036, 32340, 23532, 4906,
  14906, 4224, 14224, 4811, 14811, 24906, 2141, 12141, 30445, 24811, 33036, 50245, 2738, 12738, 545, 10545, 34224, 134320, 22738, 130044,
  20545, 32141, 50345, 43036, 81443, 51144, 53631, 32738, 4617, 4421, 14421, 44811, 60245, 74810, 24617, 24421, 1244, 11244, 50445, 93234,
  645, 10645, 21244, 34617, 34421, 82837, 20645, 3334, 13334, 81044, 62539, 1643, 11643, 23334, 113828, 30645, 1942, 11942, 63532, 50545,
  84125, 63036, 21942, 84904, 41244, 64906, 2937, 12937, 40645, 64811, 4812, 745, 10745, 4323, 14323, 43334, 24812, 20745, 62738, 4908,
  14908, 32937, 91044, 73532, 41942, 24908, 30745, 203231, 34323, 124321, 74906, 3235, 13235, 94125, 34908, 64421, 51643, 1344, 2440, 12440,
  81144, 44323, 61244, 21344, 22440, 70545, 33235, 845, 10845, 133035, 2639, 12639, 2241, 12241, 104903, 54812, 22639, 61643, 22241, 43235,
  74421, 84224, 30845, 84811, 54908, 32639, 42440, 32241, 4909, 4520, 14520, 4618, 1743, 11743, 24909, 24520, 53235, 24618, 21743, 64323,
  42241, 154710, 51344, 4813, 14813, 64908, 3136, 13136, 945, 5000, 5001, 15001, 2042, 12042, 20945, 25000, 4422, 5002, 15002, 44618,
  41743, 33136, 3731, 1444, 11444, 35001, 113135, 3830, 3632, 13632, 5003, 15003, 35002, 23830, 23632, 174515, 25003, 33731, 31444, 124900,
  42042, 94617, 33830, 3929, 13929, 3533, 13533, 124902, 54813, 5004, 15004, 23533, 252236, 50945, 1045, 11045, 43632, 52042, 33929, 84908,
  21045, 54422, 55002, 72241, 35004, 121044, 111543, 53731, 51444, 31045, 4028, 14028, 3037, 3434, 5005, 15005, 24028, 45004, 1843, 2540,
  12540, 173827, 4814, 2341, 12341, 22540, 94323, 33037, 24814, 22341, 46, 146, 10146, 31843, 1544, 11544, 20046, 246, 10246, 51045,
  4619, 2739, 12739, 20246, 4911, 1145, 11145, 22739, 346, 10346, 4521, 14521, 3335, 2142, 12142, 34619, 24521, 53037, 23335, 4717,
  14717, 75003, 41544, 30346, 446, 10446, 83136, 33335, 32142, 42739, 20446, 110645, 44911, 41145, 34717, 50046, 40346, 85002, 44521, 30446,
  43335, 42142, 5007, 15007, 61843, 546, 10546, 44717, 25007, 2938, 12938, 20546, 40446, 50346, 161642, 22938, 60046, 4226, 14226, 93136,
  30546, 1245, 3236, 13236, 32938, 75005, 64619, 4815, 14815, 1943, 1644, 646, 10646, 24815, 60346, 21943, 21644, 20646, 63335, 62142,
  93830, 70046, 34815, 95003, 31943, 5008, 15008, 55007, 70246, 41245, 43236, 25008, 72739, 83434, 52938, 44815, 71145, 41943, 41644, 2441,
  12441, 74521, 746, 10746, 72142, 2640, 12640, 53236, 3831, 3732, 13732, 22640, 54815, 45008, 23831, 4620, 14620, 4325, 3930, 2242,
  12242, 3633, 1345, 3137, 13137, 22242, 93434, 23633, 21345, 23137, 34620, 91843, 34325, 33930, 5009, 15009, 33633, 2839, 846, 4029,
  14029, 115001, 163234, 22839, 3534, 13534, 43930, 42242, 74226, 35009, 23534, 1744, 11744, 30846, 34029, 134812, 130745, 21744, 4816, 14816,
  5100, 5101, 15101, 53930, 24816, 2043, 12043, 25101, 5102, 15102, 151543, 4128, 14128, 34816, 25102, 35100, 35101, 24128, 3435, 946,
  10946, 5103, 15103, 35102, 23435, 20946, 34128, 25103, 1445, 5010, 15010, 80646, 124422, 33435, 21445, 3038, 13038, 132241, 90546, 44128,
  5104, 15104, 92938, 31445, 35010, 55100, 25104, 40946, 74325, 45103, 33038, 144323, 73633, 55102, 4227, 14227, 41445, 45010, 192538, 82441,
  2541, 12541, 80746, 3336, 13336, 1046, 11046, 65101, 45104, 23336, 2342, 4719, 14719, 51445, 55010, 32541, 2740, 1844, 11844, 82242,
  31046, 83633, 22740, 21844, 63435, 32342, 34719, 65103, 42541, 74816, 5011, 15011, 31844, 41046, 61445, 4817, 5106, 15106, 42342, 1545,
  11545, 24817, 25106, 174810, 42740, 21545, 2143, 47, 147, 10147, 4523, 14523, 22143, 20047, 247, 10247, 1146, 11146, 2939, 3237,
  13237, 32143, 21146, 30147, 22939, 347, 10347, 41545, 85102, 30247, 92839, 20347, 94029, 5107, 15107, 3832, 13832, 64719, 44523, 3931,
  13931, 447, 3733, 13733, 41146, 23931, 42939, 20447, 4915, 14915, 33832, 52143, 50047, 40347, 4030, 14030, 30447, 5012, 15012, 50247,
  3634, 13634, 547, 10547, 53237, 61545, 23634, 43931, 1944, 11944, 43733, 93435, 1246, 4425, 14425, 1645, 5108, 15108, 21246, 24425,
  4129, 14129, 25108, 31944, 53931, 45012, 2442, 12442, 647, 3535, 13535, 35108, 22442, 54915, 20647, 23535, 41944, 72143, 4818, 14818,
  41246, 32442, 55012, 4622, 14622, 53634, 162639, 50547, 44129, 24622, 73237, 105103, 2243, 12243, 42442, 84817, 40647, 4228, 14228, 747,
  10747, 55108, 111744, 24228, 75107, 5109, 15109, 32243, 60547, 3436, 5013, 15013, 34228, 1346, 11346, 23436, 25013, 123633, 61246, 4916,
  14916, 61645, 65108, 54818, 33436, 24916, 64129, 40747, 31346, 4524, 14524, 73634, 62442, 45109, 34916, 847, 1745, 5201, 15201, 71944,
  90047, 20847, 21745, 25201, 2044, 4327, 14327, 44916, 84915, 64622, 22044, 24327, 35201, 133831, 53436, 55013, 125100, 5203, 15203, 32044,
  3337, 13337, 80547, 25203, 41745, 45201, 23337, 124128, 81944, 74818, 161045, 65109, 35203, 44327, 54524, 33337, 947, 10947, 100147, 1446,
  11446, 51745, 20947, 72243, 100247, 21446, 82442, 2542, 12542, 5014, 15014, 30947, 213927, 22542, 31446, 25014, 75109, 2741, 12741, 162341,
  73436, 5205, 15205, 2343, 4426, 14426, 3932, 13932, 3833, 13833, 24426, 64327, 23932, 94129, 23833, 4031, 4623, 14623, 32343, 34426,
  74524, 3734, 1047, 11047, 51446, 42741, 63337, 23734, 21047, 45205, 34031, 34623, 5206, 2940, 12940, 4130, 14130, 31047, 25206, 22940,
  133038, 24130, 52741, 44031, 44623, 2144, 12144, 35206, 32940, 43734, 1546, 11546, 90747, 53833, 152441, 65014, 21546, 85201, 95109, 103535,
  32144, 42940, 93436, 44130, 82044, 31546, 4229, 14229, 104818, 5207, 48, 148, 10148, 1147, 4525, 14525, 20048, 248, 10248, 21147,
  3536, 13536, 64623, 20248, 35207, 30048, 23536, 63734, 348, 10348, 52144, 114129, 30248, 143038, 20348, 3139, 13139, 45207, 40048, 40148,
  105013, 23139, 4820, 14820, 448, 10448, 74031, 74623, 4328, 14328, 20448, 54229, 5208, 1945, 4722, 14722, 40348, 34820, 25208, 2443,
  12443, 85205, 50248, 34328, 72940, 548, 1646, 11646, 31945, 1247, 11247, 20548, 21646, 2841, 12841, 21247, 44328, 60148, 135107, 22841,
  30548, 31646, 44722, 60248, 31247, 123535, 63536, 42443, 32841, 50448, 92741, 648, 10648, 40548, 41646, 4624, 14624, 20648, 51945, 54722,
  75207, 4427, 14427, 182142, 52443, 5016, 15016, 24427, 64820, 94623, 34624, 25016, 140247, 124228, 51247, 91047, 34427, 102542, 52841, 3040,
  13040, 125109, 748, 3338, 13338, 23040, 73139, 102741, 20748, 23338, 1347, 11347, 61646, 45016, 33040, 61247, 21347, 5300, 5301, 3933,
  13933, 191843, 4032, 14032, 25301, 5302, 15302, 1746, 11746, 2045, 12045, 25302, 35300, 21746, 33933, 22045, 4131, 14131, 848, 10848,
  35302, 64624, 24131, 4821, 14821, 4526, 3735, 13735, 4919, 14919, 44032, 24526, 23735, 30848, 24919, 41746, 123337, 5304, 15304, 82443,
  2543, 4230, 14230, 25304, 2742, 12742, 22543, 4723, 14723, 63338, 22742, 3239, 13239, 24723, 43735, 32543, 1447, 11447, 183831, 948
]
private lemma hc4_6 : check4VarList 6006 c4_6 = true := by decide +kernel
private lemma hl4_6 : c4_6.length = 1000 := by decide +kernel

private def c4_7 : List ℕ :=
[
  10948, 54131, 2344, 12344, 65301, 20948, 33239, 94722, 22344, 44230, 54526, 31447, 42742, 54919, 2941, 12941, 112144, 4329, 14329, 43239,
  22941, 71347, 55304, 24329, 41447, 52543, 54230, 40948, 75300, 32941, 42344, 64526, 34329, 1846, 11846, 154129, 53239, 3537, 13537, 21846,
  4625, 14625, 42941, 23537, 50948, 1048, 11048, 52344, 31846, 70848, 2145, 12145, 33537, 64723, 74821, 34625, 22145, 63239, 85301, 52941,
  31048, 41846, 54329, 102841, 4428, 5115, 15115, 1547, 11547, 82045, 3140, 13140, 74230, 21547, 150747, 72742, 23140, 175106, 42145, 34428,
  35115, 100648, 31547, 4920, 5212, 15212, 83735, 71447, 84919, 3438, 4822, 14822, 44428, 45115, 140947, 23438, 1148, 11148, 34920, 49,
  149, 10149, 21148, 63537, 33438, 5018, 249, 10249, 74329, 54428, 55115, 25018, 20249, 5308, 15308, 30149, 62145, 349, 2444, 12444,
  2842, 12842, 4527, 14527, 1946, 11946, 4724, 14724, 24527, 55212, 21946, 65115, 24724, 449, 10449, 4033, 14033, 34527, 3934, 13934,
  94723, 24033, 121646, 1647, 11647, 40349, 42444, 244906, 30449, 21647, 34033, 50249, 1248, 11248, 549, 10549, 2245, 5213, 15213, 202242,
  3041, 13041, 4231, 14231, 155014, 52842, 23041, 31248, 24231, 30549, 82145, 32245, 35213, 114032, 74920, 33041, 115302, 3736, 13736, 65308,
  649, 10649, 40549, 23736, 42245, 45213, 20649, 71148, 43041, 100948, 44231, 4626, 4330, 14330, 114821, 30649, 75018, 24626, 24330, 50549,
  170747, 52245, 55213, 5400, 4921, 14921, 34626, 34330, 40649, 25400, 24921, 749, 10749, 1348, 5019, 15019, 81148, 5310, 15310, 21348,
  2046, 12046, 53736, 4823, 1747, 11747, 3240, 13240, 31348, 24823, 21747, 45400, 23240, 4429, 14429, 32046, 5214, 2743, 12743, 2544,
  12544, 33240, 25214, 5404, 15404, 22544, 60649, 849, 10849, 25404, 261443, 35214, 32743, 5117, 15117, 84033, 50749, 64626, 35404, 25117,
  3538, 2942, 12942, 81647, 45214, 42743, 23538, 2345, 5405, 15405, 64921, 4725, 14725, 22345, 25405, 33538, 32942, 24725, 5311, 1448,
  11448, 45117, 32345, 35405, 25311, 4528, 14528, 155208, 949, 10949, 61747, 24528, 50849, 35311, 20949, 42345, 45405, 83736, 55117, 5406,
  15406, 113140, 65214, 30949, 71348, 25406, 45311, 41448, 75310, 65404, 1847, 3141, 13141, 44528, 35406, 71747, 21847, 23141, 3439, 13439,
  113438, 2146, 12146, 55311, 23439, 31847, 33141, 22146, 72743, 5020, 15020, 4922, 14922, 33439, 1049, 11049, 4133, 14133, 41847, 43141,
  21049, 125115, 24133, 3935, 13935, 5312, 15312, 105213, 4627, 4232, 1548, 11548, 72942, 84429, 24627, 24232, 5118, 15118, 33935, 44922,
  35312, 160548, 4824, 3836, 13836, 2644, 12644, 80849, 24824, 23836, 71448, 22644, 121148, 2843, 12843, 120049, 44627, 34824, 33836, 5408,
  15408, 54133, 104330, 2445, 12445, 1149, 11149, 3340, 13340, 22445, 44824, 21149, 92544, 23340, 50, 150, 10150, 64922, 32445, 81448,
  20050, 250, 10250, 101348, 105019, 84528, 95117, 3042, 4430, 14430, 30150, 42445, 350, 10350, 24430, 43340, 30250, 204228, 5313, 15313,
  75020, 95405, 4726, 14726, 25313, 71049, 1648, 2246, 450, 10450, 51149, 62644, 21648, 22246, 20450, 43042, 3638, 13638, 83439, 50050,
  40350, 1249, 11249, 30450, 111348, 65408, 45313, 21249, 115310, 550, 5021, 15021, 53042, 54430, 4529, 14529, 25021, 50350, 105405, 164821,
  24529, 60150, 145212, 55313, 4923, 5119, 15119, 3241, 13241, 34529, 24923, 25119, 52246, 23241, 5500, 650, 10650, 40550, 45021, 34923,
  25500, 20650, 5502, 5410, 15410, 70050, 51249, 91049, 25502, 3539, 13539, 113538, 44923, 45119, 50550, 5503, 2744, 2047, 12047, 54529,
  101847, 25503, 1349, 11349, 2545, 12545, 750, 1748, 11748, 5217, 15217, 4628, 14628, 21748, 2943, 12943, 65021, 24628, 72246, 32545,
  22943, 30750, 31748, 45503, 35217, 42047, 34628, 55502, 55410, 32943, 41349, 65119, 42545, 63241, 40750, 4134, 14134, 45217, 2346, 4035,
  14035, 24134, 850, 10850, 5411, 15411, 81648, 51349, 20850, 52545, 25411, 50750, 51748, 3440, 3936, 13936, 54628, 30850, 3142, 13142,
  4332, 14332, 62744, 44134, 23142, 75500, 24332, 44035, 1449, 11449, 5506, 15506, 45411, 33142, 21449, 34332, 25506, 5022, 15022, 4727,
  3837, 13837, 5315, 950, 10950, 24727, 23837, 50850, 25315, 4431, 14431, 100250, 35022, 1848, 11848, 24431, 41449, 35315, 2147, 12147,
  75217, 64134, 74628, 4924, 14924, 45022, 171048, 5507, 15507, 24924, 45315, 5412, 5218, 15218, 112445, 55506, 82744, 3738, 13738, 63440,
  63936, 41848, 35507, 23738, 54727, 53837, 35412, 35218, 3341, 1050, 2645, 12645, 2844, 12844, 23341, 21050, 22645, 1022645
]
private lemma hc4_7 : check4VarList 7006 c4_7 = true := by decide +kernel
private lemma hl4_7 : c4_7.length = 638 := by decide +kernel

private def c3_0 : List ℕ :=
[
  22844, 1549, 11549, 122644, 93539, 33341, 31050, 21549, 63837, 32844, 54924, 60950, 5508, 15508, 55507, 114726, 2446, 12446, 25508, 41050,
  4826, 14826, 3043, 13043, 53738, 123340, 24826, 3639, 13639, 41549, 75022, 32446, 74727, 23639, 105502, 5316, 15316, 33043, 160649, 52844,
  45508, 25316, 1150, 11150, 42446, 63738, 1948, 11948, 21150, 102047, 35316, 72147, 21948, 92346, 94035, 43639, 63341, 51, 151, 10151,
  62844, 5509, 15509, 5121, 251, 10251, 2247, 12247, 93440, 25121, 20251, 84431, 5023, 15023, 41948, 351, 3242, 1649, 11649, 30251,
  55316, 20351, 23242, 5219, 15219, 40051, 3540, 13540, 63043, 25219, 30351, 451, 10451, 63639, 42247, 93837, 105411, 20451, 1250, 11250,
  45023, 33540, 4135, 4234, 4728, 14728, 30451, 72446, 24135, 24234, 4925, 14925, 551, 5601, 15601, 4333, 5510, 15510, 20551, 25601,
  5602, 15602, 25510, 2745, 12745, 5414, 15414, 30551, 35601, 22745, 34333, 25414, 5317, 3937, 13937, 2944, 12944, 2546, 651, 10651,
  35414, 22944, 2048, 12048, 20651, 92645, 113440, 35317, 22048, 54728, 32944, 42745, 5604, 15604, 75121, 54925, 3441, 13441, 1749, 1350,
  11350, 43937, 23441, 42944, 21749, 3838, 13838, 35604, 52745, 751, 10751, 23838, 4531, 3143, 13143, 20751, 64925, 2347, 12347, 23143,
  33838, 64333, 52546, 22347, 30751, 192842, 41749, 34531, 33143, 62745, 5122, 15122, 32347, 43838, 74234, 74728, 25122, 40751, 5220, 15220,
  44531, 43143, 105508, 51749, 25220, 851, 10851, 75510, 3739, 13739, 5415, 5024, 15024, 35220, 23739, 125022, 25415, 4630, 14630, 92247,
  30851, 113341, 52347, 24630, 61749, 1450, 11450, 124431, 72546, 70651, 84925, 21450, 34630, 40851, 173141, 5318, 15318, 3342, 13342, 45024,
  31450, 25318, 141349, 2148, 1849, 5607, 951, 10951, 100151, 22148, 21849, 25607, 20951, 41450, 100251, 55415, 55024, 82546, 32148, 2845,
  12845, 4926, 3640, 2646, 12646, 22845, 95601, 24926, 23640, 22646, 51450, 42148, 41849, 4729, 14729, 144134, 34926, 33640, 32646, 24729,
  55318, 3044, 13044, 64630, 145411, 83838, 93937, 23044, 5608, 15608, 43640, 42646, 1051, 2447, 12447, 92048, 1550, 11550, 21051, 22447,
  104925, 5416, 15416, 35608, 52845, 95604, 54926, 25416, 4235, 14235, 61849, 31550, 60951, 4136, 4334, 14334, 35416, 5513, 15513, 5221,
  15221, 42447, 90751, 5123, 15123, 25221, 53044, 3541, 13541, 3243, 13243, 4433, 14433, 23541, 35221, 1949, 11949, 5609, 15609, 64729,
  4828, 14828, 33541, 1151, 5319, 15319, 24828, 45221, 101749, 2248, 12248, 45123, 35609, 54235, 65608, 22248, 3938, 13938, 31151, 4532,
  14532, 93739, 23938, 41949, 52, 152, 10152, 65416, 44828, 110651, 20052, 252, 1650, 11650, 34532, 182445, 54433, 20252, 21650, 30052,
  30152, 84926, 352, 10352, 43938, 54828, 30252, 31650, 20352, 55319, 93342, 124333, 5610, 5700, 2746, 12746, 5514, 15514, 452, 1251,
  2945, 5702, 15702, 3442, 13442, 21251, 22945, 25702, 35700, 23442, 40352, 35514, 81051, 30452, 2547, 12547, 35702, 51650, 4927, 552,
  10552, 45700, 42746, 131250, 24927, 20552, 40452, 41251, 42945, 32547, 60052, 2049, 3144, 5704, 15704, 75319, 100951, 22049, 23144, 25704,
  72248, 55514, 42547, 3740, 13740, 652, 5222, 15222, 4730, 14730, 74532, 20652, 25222, 1750, 11750, 70052, 70152, 85609, 5705, 5320,
  1351, 11351, 5124, 15124, 25705, 25320, 21351, 65702, 25124, 63442, 95513, 43740, 95221, 35705, 35320, 31351, 752, 10752, 55704, 84532,
  62547, 5515, 15515, 75610, 64927, 60552, 45705, 25515, 41351, 5706, 3343, 13343, 75702, 54730, 73442, 25706, 23343, 62049, 51750, 65704,
  175022, 5418, 15418, 3641, 13641, 33343, 170950, 5026, 15026, 4829, 14829, 60652, 852, 10852, 64730, 24829, 35418, 45706, 20852, 4236,
  5612, 15612, 35026, 73144, 34829, 24236, 1451, 11451, 65124, 45418, 2846, 12846, 2149, 12149, 34236, 35612, 22846, 44829, 22149, 1850,
  2647, 12647, 60752, 143838, 71750, 21850, 3045, 13045, 45612, 75705, 75320, 71351, 4038, 952, 10952, 32647, 63343, 50852, 24038, 20952,
  42149, 33045, 101650, 83740, 54236, 55612, 85222, 34038, 30952, 5708, 15708, 51451, 5516, 15516, 3542, 13542, 2448, 12448, 25516, 5223,
  5321, 4928, 14928, 105700, 35708, 3939, 13939, 24928, 3244, 13244, 102945, 23939, 61451, 5613, 15613, 35321, 34928, 1551, 11551, 1052,
  11052, 85515, 43542, 21551, 42448, 21052, 62647, 5125, 15125, 44928, 5419, 15419, 31551, 25125, 31052, 95124, 25419, 55516, 5709, 15709,
  125319, 45613, 35125, 72149, 25709, 35419, 54928, 41052, 165317, 3840, 1950, 11950, 80852, 35709, 95515, 23840, 21950, 73045, 2249, 12249,
  63542, 120152, 51551, 74038, 22249, 31950, 45709, 64928, 105705, 105320, 1152, 11152, 55125, 32249, 63244, 55419, 3443, 13443, 41950, 65613,
  75708, 163838, 23443, 55709, 5027, 15027, 42249, 72448, 125610, 5517, 15517, 2747, 5614, 1651, 11651, 25517, 65419, 53, 153, 5800,
  5801, 15801, 193738, 20053, 253, 10253, 25801, 5802, 15802, 85708, 20253, 105418, 30053, 25802, 35800, 353, 10353, 2548, 12548, 30253,
  5803, 15803, 35802, 22548, 62249, 40053, 1252, 5322, 15322, 55027, 30353, 453, 10453, 25322, 55517, 35803, 52747, 20453, 5224, 5804,
  15804, 31252, 35322, 40353, 25224, 5420, 2050, 12050, 45803, 50253, 4336, 14336, 553, 10553, 5711, 4435, 4237, 14237, 20553, 40453,
  25711, 24435, 24237, 60053, 5805, 15805, 45224, 30553, 154136, 2349, 3642, 4534, 14534, 4138, 1751, 11751, 23642, 5615, 653, 10653,
  21751, 60353, 45711, 25615, 20653, 33642, 34534, 1352, 11352, 31751, 55420, 52050, 5518, 15518, 145514, 5806, 15806, 42349, 4633, 14633,
  54435, 4039, 14039, 91950, 24633, 45615, 40653, 24039, 72548, 753, 10753, 65420, 62050, 34633, 52349, 20753, 34039, 71252, 54138, 51751,
  45518, 5712, 15712, 45806, 30753, 113542, 44633, 2847, 12847, 44039, 65805, 115321, 5807, 15807, 135706, 62349, 4732, 3046, 13046, 64138,
  3940, 13940, 24732, 2648, 12648, 853, 10853, 2150, 12150, 22648, 90053, 20853, 33046, 1452, 11452, 33940, 145705, 90253, 32648, 21452,
  1851, 11851, 32150, 205121, 44732, 43046, 5421, 15421, 5616, 15616, 84336, 42648, 25421, 3245, 13245, 5808, 15808, 55807, 71352, 23245,
  95322, 25808, 53046, 5225, 15225, 2449, 953, 10953, 33245, 25225, 3841, 13841, 20953, 62847, 5713, 15713, 23841, 85615, 35225, 92050,
  25713, 5519, 15519, 45808, 175123, 33841, 63940, 25519, 94435, 35713, 105803, 45225, 75712, 42449, 40953, 85806, 35519, 95805, 43841, 61452,
  55808, 84039, 45713, 75807, 1552, 11552, 61851, 74732, 55225, 45519, 21552, 50953, 1053, 11053, 65616, 3444, 13444, 141850, 21053, 31552,
  91352, 23444, 100553, 182447, 71452, 4930, 14930, 31053, 95806, 65225, 33444, 1951, 11951, 2250, 12250, 135419, 63841, 21951, 115322, 22250,
  34930, 104534, 90753, 43444, 73245, 5617, 4436, 4337, 2947, 12947, 115804, 25617, 24436, 5714, 2748, 12748, 4535, 14535, 145321, 4238,
  14238, 34436, 24535, 1153, 11153, 24238, 85421, 114237, 3146, 13146, 5900, 5901, 15901, 5422, 15422, 44337, 25900, 4634, 5902, 5324,
  1652, 11652, 4139, 14139, 25902, 25324, 2549, 12549, 24139, 110653, 55617, 5903, 15903, 35902, 35324, 31652, 54, 154, 10154, 45901
]
private lemma hc3_0 : check3VarList 7644 c3_0 = true := by decide +kernel
private lemma hl3_0 : c3_0.length = 1000 := by decide +kernel

private def c3_1 : List ℕ :=
[
  234924, 32549, 20054, 254, 10254, 44634, 35903, 45324, 41652, 4733, 5904, 15904, 30154, 53146, 354, 10354, 4040, 14040, 30254, 1253,
  5811, 15811, 24040, 55902, 34733, 21253, 25811, 2051, 12051, 30354, 454, 10454, 81053, 22051, 31253, 5905, 15905, 44733, 5715, 15715,
  195609, 25905, 32051, 64634, 2350, 12350, 61652, 41253, 5618, 15618, 22350, 554, 4832, 14832, 25618, 42051, 100953, 20554, 24832, 32350,
  103841, 1752, 11752, 35618, 51253, 55811, 5906, 15906, 74634, 60254, 75324, 71652, 25906, 74139, 82748, 50454, 31752, 654, 5128, 15128,
  1353, 11353, 64040, 20654, 25128, 61253, 3544, 5812, 15812, 41752, 2848, 12848, 23544, 25812, 3047, 13047, 22848, 54832, 85902, 85324,
  23047, 33544, 35812, 5907, 15907, 32848, 4931, 14931, 754, 10754, 62350, 55906, 2649, 12649, 20754, 45812, 80054, 3842, 13842, 150253,
  183343, 34931, 43047, 23842, 3246, 13246, 75905, 32649, 2151, 5716, 15716, 45907, 33842, 91652, 22151, 25716, 40754, 104337, 102947, 33246,
  42649, 122449, 70554, 32151, 854, 10854, 1453, 1852, 11852, 90054, 20854, 54931, 21453, 21852, 155804, 85905, 42151, 5619, 15619, 30854,
  2450, 12450, 31852, 4437, 14437, 131851, 22450, 4536, 14536, 24437, 4338, 5030, 15030, 24536, 41453, 32450, 24338, 25030, 34437, 112947,
  3445, 13445, 4635, 14635, 3743, 954, 10954, 100154, 4239, 14239, 23743, 20954, 51852, 100254, 24239, 5909, 15909, 34635, 44338, 33743,
  30954, 25909, 55619, 34239, 90554, 52450, 83544, 85812, 4734, 14734, 35909, 111652, 43743, 40954, 24734, 54338, 44239, 1553, 11553, 72151,
  75716, 125617, 115903, 21553, 122947, 53445, 5717, 15717, 80754, 53743, 50954, 1054, 11054, 54239, 2251, 12251, 44734, 21054, 1952, 5814,
  15814, 35717, 104832, 2749, 5522, 3147, 13147, 5129, 15129, 22749, 5910, 15910, 145713, 25129, 35814, 125324, 25910, 4041, 14041, 35522,
  33147, 65909, 3644, 13644, 80854, 35910, 6000, 6001, 16001, 115715, 93842, 42749, 5620, 15620, 6002, 5326, 15326, 33644, 25620, 52251,
  26002, 2550, 1154, 11154, 55814, 3346, 13346, 6003, 16003, 36002, 35326, 23346, 55129, 1653, 11653, 46001, 32550, 31154, 100754, 21653,
  33346, 150953, 36003, 45326, 61952, 65814, 6004, 16004, 3942, 13942, 41154, 5911, 15911, 43346, 23942, 46003, 65910, 25911, 102151, 56002,
  55326, 55, 155, 10155, 5815, 15815, 35911, 20055, 255, 5718, 15718, 6005, 16005, 66001, 2052, 12052, 30055, 26005, 1254, 355,
  10355, 65326, 125906, 30255, 21254, 2351, 12351, 62550, 61154, 32052, 40155, 3545, 5031, 15031, 30355, 455, 10455, 23545, 25031, 46005,
  32351, 20455, 6006, 16006, 85522, 76002, 33545, 35031, 26006, 55815, 3843, 13843, 66004, 42351, 1753, 11753, 555, 3048, 5912, 2849,
  12849, 140254, 20555, 23048, 4537, 14537, 4438, 14438, 60155, 31753, 5425, 15425, 24438, 4636, 14636, 65718, 25425, 55031, 43843, 1354,
  11354, 3247, 655, 10655, 40555, 21354, 45912, 2650, 12650, 175616, 94041, 62351, 44537, 4735, 14735, 5816, 15816, 30655, 45425, 24735,
  75718, 25816, 5130, 4240, 14240, 72052, 86004, 41354, 25130, 24240, 35816, 54438, 5327, 755, 10755, 2152, 12152, 35130, 5719, 15719,
  61753, 22152, 6008, 3744, 4834, 14834, 53247, 35327, 26008, 23744, 24834, 3446, 13446, 35719, 82052, 140654, 65425, 23446, 4141, 14141,
  1853, 2451, 12451, 42152, 24141, 1454, 11454, 22451, 54240, 855, 10855, 21454, 44834, 34141, 90055, 20855, 32451, 55327, 50755, 43446,
  31454, 65816, 86006, 55719, 30855, 132450, 4933, 14933, 41853, 42451, 71354, 6009, 16009, 41454, 81753, 134338, 53446, 26009, 65327, 60755,
  183841, 34933, 125717, 5229, 4042, 14042, 36009, 121054, 66008, 25229, 955, 10955, 5817, 15817, 44933, 96006, 5524, 15524, 25817, 34042,
  2949, 12949, 25524, 75327, 64141, 30955, 22949, 3645, 3148, 13148, 5914, 15914, 44042, 23645, 23148, 32949, 1554, 11554, 2750, 5032,
  15032, 2252, 12252, 33148, 22750, 25032, 6010, 16010, 42949, 54042, 126002, 1953, 11953, 5720, 15720, 43645, 1055, 11055, 45914, 25720,
  70855, 3943, 3347, 13347, 41554, 52949, 31953, 6100, 6101, 16101, 64042, 31055, 53645, 26100, 26101, 6102, 16102, 33347, 65817, 41953,
  81853, 26102, 2551, 12551, 41055, 81454, 52252, 125911, 6103, 16103, 36102, 56010, 100655, 63645, 26103, 5328, 15328, 32551, 55720, 136002,
  125815, 25328, 61554, 5131, 15131, 65032, 53943, 1155, 11155, 25131, 4637, 14637, 1654, 11654, 92451, 4439, 14439, 61953, 21654, 65720,
  56102, 24439, 3546, 13546, 4736, 14736, 180054, 31654, 23546, 3844, 13844, 45131, 6105, 16105, 4340, 14340, 85524, 33546, 26105, 34736,
  24340, 66102, 71953, 44439, 33844, 146001, 115816, 2053, 12053, 4835, 14835, 102451, 56, 156, 10156, 24835, 81554, 43844, 20056, 256,
  10256, 5525, 15525, 1255, 4241, 14241, 3049, 13049, 30156, 21255, 356, 10356, 23049, 61155, 2850, 12850, 20356, 44835, 5230, 15230,
  22850, 33049, 83347, 95914, 3248, 4934, 456, 10456, 63546, 32850, 23248, 24934, 20456, 1754, 11754, 63844, 111454, 50056, 5427, 15427,
  6107, 16107, 42850, 71654, 25427, 4142, 5916, 556, 2651, 12651, 102949, 24142, 25916, 20556, 22651, 36107, 141254, 103645, 60056, 52850,
  34142, 35916, 30556, 32651, 1355, 11355, 45427, 65525, 3447, 13447, 21355, 50456, 5033, 656, 10656, 40556, 42651, 122451, 25033, 20656,
  62850, 96103, 83546, 6108, 16108, 56107, 101055, 6013, 2153, 12153, 54142, 55916, 41355, 26013, 22153, 74241, 43447, 4043, 14043, 61754,
  45033, 40656, 36013, 24043, 756, 10756, 66107, 82053, 2452, 12452, 20756, 46108, 34043, 53447, 22452, 46013, 42153, 55033, 50656, 1854,
  11854, 85525, 93844, 32452, 71754, 21854, 83049, 94340, 56108, 75427, 1455, 11455, 5624, 15624, 31854, 172251, 21455, 75916, 3646, 13646,
  856, 5722, 15722, 5917, 15917, 31455, 20856, 25722, 175129, 25917, 145327, 134933, 5526, 15526, 62153, 2950, 12950, 3149, 13149, 73447,
  3944, 13944, 106105, 23149, 51854, 84142, 6014, 16014, 40856, 45722, 32950, 45917, 26014, 4638, 14638, 33944, 4539, 14539, 76013, 2751,
  12751, 956, 10956, 42950, 81355, 3348, 13348, 6110, 16110, 100256, 4440, 14440, 85033, 26110, 2253, 12253, 24440, 55526, 65624, 5231,
  4836, 1555, 11555, 86108, 44539, 25231, 24836, 21555, 82153, 32253, 1954, 11954, 160555, 6200, 6201, 4341, 14341, 84043, 44440, 26200,
  26201, 6202, 16202, 63149, 52751, 31954, 50956, 1056, 11056, 2552, 4935, 14935, 56110, 21056, 3845, 13845, 24935, 100556, 41954, 3547,
  13547, 46200, 31056, 44341, 32552, 23547, 5918, 15918, 6111, 16111, 81455, 4242, 14242, 6204, 16204, 41056, 64440, 24242, 44935, 26204,
  54341, 35918, 43845, 36111, 74638, 65231, 34242, 43547, 36204, 115427, 72751, 5034, 15034, 106108, 5723, 15723, 46111, 1655, 1156, 5330,
  15330, 46204, 123049, 21655, 21156, 25330, 35034, 66202, 193147, 35723, 75231, 55918, 31655, 31156, 35330, 62552, 54242, 136105, 4143, 14143,
  5821, 3050, 13050, 115033, 24143, 2353, 2054, 12054, 92950, 5527, 15527, 22353, 22054, 3249, 13249, 2851, 12851, 64242, 71056, 3746,
  13746, 22851, 51655, 5133, 15133, 23746, 44143, 166009, 33249, 57, 157, 10157, 92751, 42353, 1256, 11256, 257, 10257, 35133, 76111
]
private lemma hc3_1 : check3VarList 8644 c3_1 = true := by decide +kernel
private lemma hl3_1 : c3_1.length = 1000 := by decide +kernel

private def c3_2 : List ℕ :=
[
  21256, 43249, 6016, 16016, 30057, 30157, 6207, 357, 10357, 31256, 52353, 3448, 13448, 20357, 55527, 2652, 4044, 14044, 1755, 11755,
  52851, 22652, 24044, 457, 10457, 75723, 33448, 63050, 55133, 20457, 5429, 15429, 62054, 31755, 46207, 40357, 25429, 106110, 30457, 43448,
  91056, 50257, 92552, 42652, 557, 10557, 5232, 15232, 6113, 6208, 16208, 40457, 25232, 133447, 26113, 1356, 11356, 72054, 45429, 30557,
  52652, 21356, 4639, 14639, 4738, 14738, 72851, 2154, 12154, 154340, 657, 4540, 14540, 5724, 15724, 3647, 13647, 4837, 14837, 25724,
  70057, 2453, 12453, 24837, 61755, 3945, 13945, 5822, 5626, 15626, 33647, 4441, 14441, 25822, 25626, 42154, 32453, 24441, 6209, 6017,
  16017, 757, 10757, 35626, 1855, 11855, 34441, 20757, 161654, 42453, 21855, 94143, 3150, 13150, 36017, 45822, 2951, 12951, 23150, 31855,
  5331, 1456, 4342, 14342, 105723, 113845, 25331, 6114, 16114, 40757, 5920, 15920, 5528, 15528, 3349, 13349, 5035, 857, 10857, 65724,
  23349, 63647, 25035, 20857, 42951, 35920, 2752, 12752, 45331, 33349, 44342, 35035, 22752, 6210, 16210, 46114, 102054, 53150, 45920, 26210,
  45528, 32752, 43349, 103249, 4243, 3846, 13846, 54342, 36210, 86208, 24243, 23846, 56114, 2254, 12254, 55920, 73945, 55528, 957, 10957,
  33846, 46210, 3548, 13548, 6300, 6301, 16301, 61456, 23548, 76209, 26300, 26301, 1556, 11556, 165427, 1955, 11955, 33548, 21556, 36300,
  36301, 21955, 2553, 12553, 113249, 5430, 15430, 31556, 22553, 54243, 31955, 25430, 6115, 16115, 6211, 16211, 210455, 4144, 5725, 15725,
  5823, 15823, 175525, 24144, 1057, 11057, 25823, 36115, 70857, 36211, 21057, 63846, 34144, 35725, 92453, 35823, 82951, 51556, 93945, 5233,
  15233, 81456, 46211, 166013, 60957, 5627, 15627, 52553, 45823, 6305, 16305, 5921, 15921, 144341, 35233, 26305, 3747, 13747, 61556, 56211,
  35627, 61955, 3051, 13051, 36305, 55823, 35921, 45233, 1656, 11656, 121256, 33747, 120257, 45627, 21656, 1157, 11157, 33051, 66115, 45921,
  6306, 4045, 2852, 12852, 2354, 12354, 26306, 24045, 22852, 95035, 22354, 2055, 12055, 4739, 14739, 36306, 34045, 4640, 14640, 24739,
  3449, 5529, 15529, 6116, 16116, 65233, 23449, 5332, 15332, 26116, 42852, 6019, 4541, 14541, 130057, 33449, 35529, 6307, 4937, 14937,
  51157, 44739, 35332, 26307, 24937, 44640, 36019, 34541, 2653, 12653, 75233, 1257, 58, 158, 10158, 45332, 52055, 21257, 4442, 258,
  10258, 61157, 54640, 32653, 24442, 20258, 31257, 5036, 15036, 1756, 358, 10358, 55332, 25036, 6213, 16213, 3946, 13946, 3648, 5824,
  6308, 16308, 23946, 54937, 23648, 25824, 458, 10458, 100957, 5726, 15726, 33946, 20458, 33648, 35824, 4343, 14343, 41756, 5922, 15922,
  121855, 24343, 46213, 54442, 25922, 101955, 5431, 558, 10558, 134738, 34343, 73449, 1357, 11357, 40458, 50358, 113846, 45726, 21357, 56213,
  2454, 12454, 30558, 44343, 55824, 56308, 22454, 31357, 5628, 6309, 16309, 50458, 125035, 658, 10658, 26309, 60358, 84640, 155133, 20658,
  41357, 85529, 63946, 2952, 12952, 65824, 6020, 16020, 30658, 3350, 13350, 55431, 26020, 6214, 16214, 1856, 11856, 46309, 5234, 15234,
  71756, 21856, 3847, 13847, 758, 10758, 94739, 73946, 23847, 73648, 20758, 42952, 65431, 35234, 46020, 111057, 96116, 33847, 1457, 2753,
  12753, 46214, 130857, 41856, 6310, 16310, 45234, 85036, 52952, 75922, 26310, 3549, 13549, 31457, 32753, 66309, 5530, 15530, 56214, 36310,
  858, 10858, 4145, 14145, 91257, 90058, 20858, 42753, 24145, 50758, 103449, 35530, 46310, 106116, 125725, 30858, 125823, 34145, 2255, 12255,
  5333, 6401, 16401, 6118, 5825, 15825, 25333, 26401, 6402, 16402, 25825, 5923, 15923, 32255, 26402, 35333, 36401, 25923, 6215, 16215,
  73350, 958, 10958, 36402, 26215, 6311, 1956, 11956, 4740, 1557, 11557, 26311, 21956, 36215, 24740, 21557, 30958, 63549, 4641, 3748,
  6404, 4938, 14938, 34740, 24641, 23748, 26404, 6021, 16021, 40958, 72753, 121157, 4046, 14046, 33748, 36404, 34938, 41557, 24046, 4542,
  14542, 95628, 36021, 56215, 5037, 6405, 16405, 1058, 11058, 3052, 13052, 26405, 150857, 5432, 15432, 23052, 92952, 5629, 15629, 25432,
  36405, 110358, 31058, 25629, 33052, 56404, 54938, 44542, 35432, 72255, 102454, 4443, 6312, 16312, 64740, 2853, 6406, 16406, 5136, 15136,
  80858, 22853, 26406, 100658, 25136, 1657, 11657, 36312, 120058, 2355, 12355, 21657, 6119, 16119, 53052, 22355, 76311, 71956, 1158, 11158,
  31657, 86401, 2056, 12056, 21158, 64542, 45136, 36119, 22056, 74641, 65037, 66405, 74938, 3947, 4344, 14344, 54443, 32056, 76021, 23947,
  24344, 56406, 120458, 5235, 15235, 86311, 41158, 2654, 12654, 25235, 5924, 15924, 154144, 22654, 52355, 5826, 15826, 5531, 15531, 83748,
  73052, 25826, 32654, 25531, 65136, 6313, 16313, 52056, 75629, 115234, 35826, 26313, 35531, 113847, 1258, 11258, 6408, 16408, 45924, 54344,
  21258, 59, 159, 10159, 61158, 45531, 1757, 11757, 259, 5728, 15728, 36408, 21757, 46313, 20259, 25728, 30059, 30159, 106402, 359,
  10359, 31757, 41258, 30259, 35728, 20359, 6217, 16217, 106215, 40059, 40159, 84443, 26217, 62654, 30359, 459, 10459, 45728, 85136, 51258,
  3152, 13152, 93052, 2156, 12156, 2455, 12455, 6120, 16120, 22156, 3351, 13351, 86119, 26120, 46217, 1358, 559, 10559, 32156, 116402,
  32455, 21358, 20559, 40459, 6314, 16314, 75826, 60059, 43152, 96406, 26314, 30559, 5630, 4146, 14146, 46120, 76313, 101058, 25630, 24146,
  50459, 222950, 659, 10659, 4840, 14840, 3550, 13550, 20659, 4741, 4939, 14939, 1857, 11857, 122255, 24741, 24939, 30659, 2754, 12754,
  6410, 16410, 106312, 114046, 22754, 4642, 14642, 5038, 15038, 56314, 40659, 24642, 44840, 759, 10759, 5925, 15925, 44741, 44939, 20759,
  34642, 1458, 11458, 95924, 115432, 121557, 42754, 6023, 16023, 6218, 16218, 53550, 4543, 14543, 54741, 5137, 15137, 51857, 24543, 64146,
  143847, 6500, 6501, 16501, 36218, 56410, 71358, 26500, 3749, 859, 10859, 301752, 55038, 105235, 23749, 20859, 36500, 36501, 50759, 91757,
  44543, 6411, 6503, 16503, 5532, 15532, 2555, 12555, 6121, 16121, 4444, 14444, 22555, 65038, 5236, 15236, 24444, 36503, 5729, 15729,
  25236, 6504, 16504, 1957, 11957, 34444, 56500, 26504, 90459, 21957, 959, 10959, 1558, 11558, 42555, 66218, 3252, 13252, 21558, 105728,
  96120, 65137, 3053, 13053, 70759, 30959, 6505, 16505, 23053, 46504, 84939, 33252, 26505, 56121, 63749, 54444, 3451, 13451, 40959, 4345,
  14345, 36505, 23451, 55729, 5335, 15335, 56504, 66411, 6412, 16412, 25335, 33451, 62555, 76501, 2854, 12854, 1059, 6506, 6219, 16219,
  6316, 16316, 21059, 26506, 26219, 91857, 26316, 44345, 212154, 32854, 110359, 31059, 36506, 5631, 15631, 36316, 46412, 72555, 61558, 25631,
  2356, 12356, 3650, 13650, 41059, 46506, 5926, 15926, 1658, 11658, 121258, 113152, 25926, 56412, 6507, 16507, 103550, 33650, 116120, 2057,
  12057, 35926, 56506, 31658, 85532, 5434, 15434, 1159, 11159, 36507, 43650, 25434, 2655, 12655, 32057, 5828, 15828, 76505, 22655, 181756,
  35434, 6413, 16413, 66506, 66219, 52356, 66316, 26413, 183648, 185824, 35828, 55926, 81558, 45434, 96411, 41159, 36413, 6508, 16508, 56507
]
private lemma hc3_2 : check3VarList 9644 c3_2 = true := by decide +kernel
private lemma hl3_2 : c3_2.length = 1000 := by decide +kernel

private def c3_3 : List ℕ :=
[
  42655, 96121, 83053, 26508, 52057, 4841, 14841, 71059, 63650, 46413, 55434, 24841, 36508, 130259, 3849, 13849, 4742, 6317, 16317, 84345,
  23849, 145235, 24742, 1259, 11259, 46508, 56413, 156312, 86412, 1758, 4147, 14147, 36317, 3153, 13153, 21758, 60, 160, 4643, 14643,
  86316, 65828, 20060, 260, 10260, 34147, 6509, 16509, 33153, 20260, 54841, 30060, 26509, 34643, 360, 2954, 2456, 12456, 30260, 53849,
  2157, 12157, 22456, 66508, 40060, 40160, 22157, 3551, 13551, 30360, 460, 4544, 14544, 23551, 46509, 32157, 20460, 24544, 53153, 82057,
  63849, 50060, 33551, 42954, 1359, 11359, 34544, 81159, 42157, 61259, 21359, 560, 10560, 92356, 105335, 43551, 64147, 20560, 40460, 31359,
  52954, 6510, 16510, 2755, 12755, 52157, 30560, 26510, 6123, 16123, 106316, 156408, 4048, 14048, 26123, 1858, 11858, 660, 10660, 40560,
  5632, 15632, 62456, 3750, 13750, 84841, 25632, 34048, 70160, 23750, 31858, 42755, 30660, 63551, 70260, 35632, 46123, 64544, 33750, 116412,
  44048, 156217, 144840, 41858, 5829, 6415, 16415, 6600, 760, 10760, 1459, 11459, 123252, 26600, 6221, 6602, 16602, 54048, 73551, 35829,
  26221, 26602, 6511, 16511, 115631, 31459, 2257, 12257, 6603, 16603, 4346, 14346, 22257, 46415, 26603, 46600, 24346, 2556, 12556, 111658,
  82157, 32257, 46221, 22556, 860, 10860, 65632, 6604, 16604, 3253, 13253, 84544, 32556, 26604, 42257, 23253, 46603, 131558, 44346, 30860,
  56602, 3054, 13054, 3452, 13452, 3949, 1958, 11958, 70660, 23452, 65829, 23949, 6605, 16605, 5731, 15731, 33054, 43253, 26605, 101758,
  25731, 1559, 11559, 82755, 94544, 960, 10960, 21559, 66511, 6319, 16319, 20960, 56604, 43949, 41958, 26319, 4247, 14247, 76600, 2855,
  12855, 71459, 6026, 3651, 13651, 22855, 4941, 6124, 16124, 23651, 53949, 5040, 4842, 14842, 32855, 63253, 92755, 25040, 24842, 55731,
  100460, 34941, 36124, 153749, 44247, 86415, 5928, 5139, 15139, 4743, 14743, 1060, 11060, 25139, 44941, 24743, 93750, 2357, 12357, 45040,
  6607, 6222, 16222, 22357, 34743, 110360, 26607, 26222, 53651, 155236, 84346, 54941, 32357, 102755, 5238, 15238, 36222, 1659, 11659, 41060,
  25238, 90760, 2058, 2656, 12656, 42357, 124147, 86604, 22058, 3850, 13850, 55928, 31659, 4148, 14148, 23850, 51060, 32058, 32656, 5830,
  15830, 83054, 1160, 6608, 16608, 25830, 56222, 74247, 21160, 26608, 42058, 42656, 5337, 6417, 16417, 64743, 4545, 14545, 25337, 26417,
  96604, 44148, 24545, 62357, 6320, 16320, 66607, 35337, 36417, 86319, 3353, 13353, 3154, 13154, 53850, 134147, 23353, 75928, 23154, 36320,
  45337, 46417, 71060, 61659, 44545, 33353, 84941, 33154, 56608, 62656, 176218, 76607, 6609, 16609, 3552, 13552, 116415, 55337, 1260, 11260,
  2955, 5436, 15436, 144841, 21260, 65830, 4446, 14446, 61160, 33552, 170859, 81060, 6125, 2457, 12457, 32955, 35436, 61, 161, 6027,
  16027, 4049, 14049, 2158, 261, 10261, 41260, 24049, 32457, 22158, 20261, 101559, 30061, 30161, 6223, 361, 10361, 56609, 32158, 30261,
  26223, 20361, 82058, 51260, 3751, 13751, 40161, 6610, 16610, 36223, 23751, 461, 10461, 26610, 2756, 5929, 6418, 16418, 52457, 1360,
  11360, 5535, 15535, 40361, 56027, 21360, 30461, 4347, 14347, 32756, 35929, 36418, 561, 10561, 31360, 46610, 35535, 105139, 20561, 40461,
  50361, 101060, 34347, 45929, 1859, 6321, 6515, 16515, 153153, 45535, 21859, 26321, 26515, 116026, 113651, 44347, 50461, 74446, 661, 6701,
  16701, 36515, 115040, 76125, 20661, 26701, 6702, 16702, 6611, 16611, 63751, 132257, 5041, 4942, 14942, 70261, 190759, 50561, 25041, 6703,
  3950, 13950, 5140, 15140, 191458, 1460, 11460, 35041, 3254, 761, 10761, 21460, 5634, 15634, 2557, 12557, 3453, 13453, 6704, 4248,
  14248, 44942, 23453, 5239, 15239, 24248, 3055, 13055, 4744, 14744, 45140, 33453, 23055, 36704, 24744, 80361, 43254, 40761, 35239, 94446,
  45634, 33055, 42557, 6126, 16126, 861, 10861, 44248, 144346, 26126, 3652, 13652, 66702, 6224, 16224, 1959, 11959, 6516, 16516, 26224,
  30861, 21959, 4645, 14645, 54248, 33652, 63950, 84347, 24645, 70661, 2856, 12856, 36516, 40861, 6706, 16706, 1560, 11560, 43652, 76611,
  26706, 46224, 21560, 41959, 66704, 32856, 961, 10961, 56126, 36706, 44645, 31560, 6322, 16322, 5733, 15733, 71460, 156511, 5437, 15437,
  25733, 30961, 4149, 14149, 25437, 72557, 86702, 4546, 14546, 35733, 3851, 6707, 16707, 24546, 40961, 52856, 23851, 26707, 96321, 56706,
  2358, 12358, 34546, 66516, 102756, 33851, 22358, 132058, 6613, 16613, 44149, 50961, 1061, 11061, 26613, 32358, 62856, 56322, 21061, 46707,
  2657, 12657, 61560, 36613, 76224, 95041, 22657, 31061, 42358, 141060, 123552, 2059, 1660, 11660, 6517, 16517, 46613, 22059, 21660, 146222,
  6420, 16420, 90761, 4447, 14447, 52358, 26420, 31660, 42657, 3354, 13354, 96704, 94248, 56613, 120161, 23354, 63851, 3155, 13155, 42059,
  41660, 94744, 46517, 1161, 11161, 52657, 62358, 3553, 13553, 21161, 82856, 44447, 33155, 23553, 66613, 101460, 4050, 14050, 6225, 16225,
  6127, 16127, 24050, 6709, 16709, 43155, 26127, 6614, 16614, 26709, 96516, 2956, 12956, 26614, 53354, 36127, 103055, 5635, 15635, 76613,
  66517, 160960, 36614, 25635, 44050, 6323, 16323, 84546, 46127, 64447, 4348, 3752, 13752, 1760, 11760, 46614, 2458, 12458, 152656, 1261,
  11261, 54050, 22458, 5141, 15141, 21261, 4943, 14943, 31760, 25141, 114248, 32458, 2159, 12159, 31261, 94149, 52956, 6518, 5240, 15240,
  73354, 34943, 55635, 26518, 62, 162, 10162, 32159, 73155, 66709, 20062, 262, 10262, 35240, 44943, 54348, 53752, 20262, 51760, 30062,
  30162, 6421, 362, 10362, 5339, 15339, 30262, 26421, 20362, 76225, 25339, 5931, 6615, 4745, 14745, 124248, 36421, 25931, 462, 10462,
  1361, 3951, 13951, 55240, 20462, 61261, 21361, 23951, 4249, 14249, 40362, 136702, 45339, 30462, 6800, 6801, 16801, 110961, 62159, 562,
  10562, 5438, 6802, 16802, 65240, 20562, 40462, 25438, 26802, 36800, 36801, 60162, 150061, 3255, 13255, 3454, 13454, 36802, 54745, 23255,
  93553, 23454, 46800, 46801, 106517, 662, 10662, 40562, 33255, 6226, 16226, 20662, 121560, 54249, 6804, 16804, 70162, 2558, 2259, 12259,
  26804, 43255, 70262, 3653, 6324, 16324, 1461, 11461, 126322, 5537, 15537, 112657, 21461, 32259, 64249, 25537, 762, 10762, 33653, 6805,
  5833, 15833, 20762, 6616, 4547, 14547, 6712, 16712, 66802, 26616, 24547, 30762, 26712, 106709, 36805, 35833, 95141, 4150, 14150, 34547,
  113354, 36712, 52558, 24150, 40762, 76800, 6030, 2857, 6422, 16422, 1960, 11960, 862, 10862, 26422, 66226, 21960, 3852, 13852, 135733,
  66804, 36030, 32857, 23852, 56805, 31960, 73454, 30862, 5636, 15636, 66324, 56712, 33852, 105141, 25636, 42857, 46422, 1561, 11561, 80562,
  40862, 85438, 54150, 21561, 95931, 43852, 4448, 6807, 16807, 66616, 64547, 56030, 24448, 962, 10962, 51960, 45636, 50862, 155239, 6713,
  16713, 34448, 36807, 64150, 111760, 26713, 184545, 70762, 30962, 2359, 12359, 75833, 66030, 55636, 36713, 22359, 61960, 76712, 5932, 15932,
  6617, 6520, 16520, 2658, 12658, 136420, 26617, 26520, 74150, 22658, 5142, 15142, 5043, 15043, 3355, 13355, 25142, 4051, 5735, 1062
]
private lemma hc3_3 : check3VarList 10644 c3_3 = true := by decide +kernel
private lemma hl3_3 : c3_3.length = 1000 := by decide +kernel

private def c3_4 : List ℕ :=
[
  11062, 71960, 96226, 24051, 25735, 4944, 2060, 12060, 3156, 6325, 16325, 24944, 22060, 1661, 11661, 26325, 93653, 84150, 45142, 4349,
  14349, 32060, 43355, 33156, 36325, 24349, 45735, 41062, 31661, 4845, 14845, 111361, 6129, 16129, 34349, 24845, 43156, 46325, 6714, 6809,
  16809, 6423, 16423, 55735, 3753, 13753, 66617, 26423, 2957, 12957, 1162, 11162, 115438, 36714, 22957, 134348, 21162, 44845, 51661, 33753,
  46129, 96422, 213054, 32957, 4746, 14746, 46714, 46809, 126615, 46423, 24746, 64944, 43753, 80962, 54845, 66325, 42957, 56129, 41162, 5834,
  15834, 75142, 136518, 6618, 16618, 2459, 12459, 6031, 16031, 26618, 71062, 22459, 5538, 15538, 1761, 11761, 74944, 72060, 25538, 73156,
  21761, 86520, 6521, 4250, 14250, 66809, 1262, 2160, 3952, 13952, 4647, 14647, 21262, 22160, 2758, 12758, 24647, 36521, 34250, 81062,
  22758, 31262, 32160, 6715, 16715, 34647, 82060, 101561, 56618, 26715, 46521, 44250, 56031, 81661, 41262, 42160, 43952, 63, 163, 10163,
  126324, 71162, 42758, 20063, 263, 5637, 15637, 56521, 54250, 66618, 20263, 25637, 30063, 30163, 203552, 363, 6901, 16901, 65538, 30263,
  3455, 13455, 26901, 6902, 3256, 13256, 23455, 1362, 11362, 6228, 16228, 463, 10463, 21362, 63952, 26228, 6903, 16903, 36902, 33256,
  1861, 11861, 3654, 13654, 36228, 71761, 21861, 104051, 23654, 50263, 55637, 36903, 563, 10563, 3057, 6904, 16904, 33654, 4151, 14151,
  23057, 26904, 196703, 60063, 24151, 53455, 2559, 6130, 16130, 5736, 15736, 65637, 22559, 2260, 6716, 16716, 50463, 94746, 663, 10663,
  6905, 16905, 6812, 16812, 20663, 51861, 26905, 53654, 26812, 6522, 3853, 13853, 95834, 1462, 11462, 4449, 14449, 36812, 92459, 21462,
  56904, 24449, 46716, 5143, 15143, 33853, 5242, 15242, 31462, 763, 2858, 5044, 15044, 135636, 55736, 20763, 22858, 25044, 35143, 56716,
  5341, 15341, 70463, 44449, 30763, 32858, 25341, 56812, 125043, 105834, 4945, 1961, 11961, 66130, 6032, 16032, 24945, 21961, 42858, 45044,
  26032, 111162, 105538, 70563, 5835, 863, 10863, 81362, 6907, 16907, 25835, 20863, 106521, 104250, 26907, 6813, 16813, 72559, 44945, 35835,
  4846, 14846, 46032, 36907, 1562, 11562, 24846, 6620, 16620, 65143, 21562, 6717, 16717, 26620, 4350, 14350, 46907, 6327, 16327, 31562,
  24350, 5539, 15539, 26327, 2360, 3356, 963, 10963, 44846, 34350, 22360, 3555, 2659, 12659, 75143, 46620, 35539, 23555, 6229, 16229,
  33356, 4747, 14747, 156422, 26229, 3157, 13157, 24747, 96904, 45539, 65835, 23157, 42360, 36229, 40963, 84449, 34747, 101362, 146617, 43555,
  33157, 66813, 6523, 3754, 13754, 76032, 46229, 2061, 5638, 15638, 5934, 15934, 1063, 11063, 6814, 16814, 25934, 36523, 21063, 76907,
  1662, 11662, 32061, 35638, 103057, 35934, 21662, 31063, 6131, 16131, 46523, 2958, 12958, 4648, 14648, 31662, 45638, 22958, 45934, 24648,
  41063, 180262, 46814, 36131, 4251, 14251, 32958, 56523, 34648, 233552, 24251, 63157, 52061, 55638, 6718, 16718, 46131, 51063, 152658, 34251,
  26718, 3953, 13953, 1163, 11163, 51662, 5737, 15737, 6621, 16621, 175537, 86717, 25737, 56131, 26621, 6910, 16910, 86327, 31163, 100763,
  2460, 12460, 46718, 36621, 82360, 83356, 22460, 120463, 96813, 43953, 36910, 41163, 82659, 76523, 45737, 32460, 4549, 14549, 72061, 6815,
  16815, 1762, 11762, 2759, 12759, 26815, 53953, 6033, 2161, 12161, 64251, 34549, 141761, 26033, 22161, 100863, 6426, 16426, 32759, 1263,
  6328, 16328, 26426, 32161, 44549, 21263, 26328, 46815, 85638, 41762, 85934, 3456, 13456, 164051, 31263, 5836, 6911, 16911, 93157, 5243,
  15243, 3257, 5144, 15144, 46426, 4152, 14152, 3655, 13655, 7002, 17002, 24152, 56033, 6230, 16230, 27002, 64, 164, 10164, 26230,
  34152, 56426, 7003, 264, 10264, 56328, 5441, 15441, 27003, 20264, 4450, 14450, 25441, 44152, 364, 10364, 24450, 3058, 13058, 136716,
  1363, 4946, 14946, 23058, 40064, 34450, 21363, 1862, 11862, 3854, 464, 10464, 33058, 21862, 45441, 6622, 5540, 15540, 44450, 72161,
  82460, 2560, 12560, 6912, 16912, 30464, 7005, 17005, 41363, 26912, 36622, 564, 10564, 63655, 2261, 5935, 15935, 4847, 14847, 50364,
  22261, 25935, 53058, 24847, 45540, 51363, 30564, 76911, 67003, 32261, 35935, 46912, 34847, 75144, 47005, 50464, 64450, 664, 10664, 2859,
  12859, 55540, 42261, 20664, 76230, 22859, 1463, 11463, 56912, 94549, 130863, 57005, 21463, 61862, 32859, 4351, 14351, 4053, 14053, 52261,
  55935, 24351, 54847, 24053, 4748, 14748, 210162, 42859, 764, 10764, 24748, 71363, 34053, 6427, 7007, 17007, 6913, 16913, 1962, 11962,
  27007, 65935, 26913, 30764, 21962, 44053, 6525, 6817, 16817, 5738, 15738, 36913, 26525, 26817, 76912, 25738, 40764, 77005, 94152, 116621,
  54351, 36525, 3357, 13357, 864, 10864, 6034, 16034, 23357, 54748, 20864, 112460, 26034, 50764, 46525, 46817, 85540, 1563, 11563, 30864,
  124251, 36034, 4649, 14649, 150763, 2361, 12361, 2660, 3158, 13158, 43357, 22361, 31563, 22660, 6231, 16231, 213454, 34649, 116033, 66427,
  26231, 195735, 32660, 33158, 61962, 964, 10964, 53357, 74053, 36231, 44649, 4252, 5837, 15837, 92560, 6914, 16914, 24252, 25837, 70764,
  30964, 26914, 46231, 143157, 76427, 77007, 7009, 17009, 63357, 71962, 36914, 104946, 27009, 40964, 2062, 12062, 114152, 76525, 76817, 44252,
  2959, 12959, 156620, 46914, 84748, 106622, 22959, 110064, 64649, 32062, 6818, 1064, 11064, 1663, 11663, 32959, 26818, 21064, 5244, 6721,
  5343, 15343, 42062, 202658, 25244, 26721, 25343, 5145, 6133, 16133, 94053, 57009, 114946, 5442, 15442, 35343, 72361, 64252, 46818, 25442,
  113854, 7010, 17010, 36133, 80864, 52959, 5936, 5046, 15046, 96913, 176522, 91962, 25936, 25046, 116912, 45145, 6428, 5541, 15541, 96525,
  6915, 2461, 1164, 11164, 56721, 55343, 26915, 22461, 21164, 47010, 120364, 36428, 35541, 56133, 45936, 36915, 32461, 31164, 2760, 12760,
  135836, 136911, 160963, 106427, 6330, 16330, 57010, 6624, 3457, 13457, 26330, 4451, 5640, 15640, 1763, 2162, 12162, 24451, 3656, 13656,
  21763, 22162, 7011, 17011, 3258, 13258, 34451, 35640, 27011, 31763, 23258, 75343, 7100, 7101, 17101, 46624, 43457, 37011, 1264, 6819,
  4848, 14848, 41763, 42162, 21264, 26819, 24848, 37100, 37101, 56330, 47011, 6035, 16035, 7103, 3855, 13855, 54451, 26035, 5739, 15739,
  23855, 6232, 16232, 53656, 25739, 143655, 3059, 13059, 37103, 33855, 66330, 6916, 7104, 17104, 63457, 100964, 36232, 26916, 27104, 46035,
  61763, 65, 165, 10165, 56819, 54848, 36916, 20065, 265, 7012, 17012, 95244, 96721, 4749, 14749, 27012, 30065, 7105, 17105, 365,
  1863, 11863, 2561, 12561, 37012, 20365, 21863, 143854, 22561, 40065, 40165, 53059, 37105, 77011, 30365, 465, 4054, 14054, 82760, 67103,
  63855, 2262, 12262, 77100, 65739, 47105, 50065, 22262, 7106, 17106, 30465, 34054, 63059, 50265, 2860, 12860, 565, 10565, 54749, 137007,
  22860, 122361, 20565, 37106, 44054, 6429, 16429, 6134, 16134, 32860, 126231, 26429, 6625, 16625, 6820, 16820, 47106, 4650, 14650, 64749,
  26820, 54054, 665, 10665, 40565, 1464, 11464, 36625, 6917, 16917, 106915, 21464, 34650, 46429, 26917, 46134, 152560, 30665, 85739, 3557
]
private lemma hc3_4 : check3VarList 11644 c3_4 = true := by decide +kernel
private lemma hl3_4 : c3_4.length = 1000 := by decide +kernel

private def c3_5 : List ℕ :=
[
  13557, 50565, 46820, 5937, 15937, 3358, 13358, 62262, 77105, 25937, 40665, 1963, 11963, 765, 10765, 204449, 46917, 21963, 35937, 3756,
  13756, 80065, 54650, 5245, 4253, 14253, 5443, 15443, 7108, 17108, 24253, 45937, 25443, 43358, 27108, 126721, 125343, 3159, 5146, 15146,
  66820, 35443, 82561, 23159, 5542, 15542, 160464, 43756, 2661, 865, 10865, 45245, 2362, 12362, 22661, 20865, 1564, 11564, 22362, 35542,
  144649, 7014, 17014, 32661, 5047, 3955, 13955, 27014, 55245, 54253, 25047, 23955, 45542, 5641, 6233, 16233, 37014, 7109, 17109, 25641,
  26233, 106916, 6036, 16036, 41564, 63756, 184549, 86134, 26036, 36233, 965, 6918, 16918, 43955, 50865, 2960, 12960, 26918, 100265, 107012,
  126330, 4948, 14948, 63159, 65146, 30965, 36918, 2063, 12063, 55047, 32960, 122162, 102561, 5740, 15740, 60865, 34948, 6528, 16528, 25740,
  96134, 136428, 32063, 6626, 16626, 83358, 104054, 56036, 35740, 26626, 65047, 63955, 1664, 11664, 121264, 42063, 1065, 4154, 4452, 14452,
  6430, 16430, 21065, 24154, 24452, 46528, 7015, 17015, 66036, 4849, 14849, 31065, 27015, 34452, 125739, 24849, 60965, 66918, 6724, 16724,
  41664, 37015, 56528, 133656, 5839, 15839, 44452, 64948, 2462, 12462, 25839, 3458, 6135, 16135, 22462, 3657, 13657, 23458, 26135, 2761,
  12761, 23657, 54154, 32462, 85047, 22761, 33458, 1165, 11165, 66626, 33657, 57015, 6332, 3259, 13259, 103358, 42462, 87109, 26332, 23259,
  6919, 16919, 31165, 43657, 64452, 3856, 13856, 36332, 2163, 7201, 17201, 23856, 67015, 1764, 11764, 27201, 7202, 17202, 93955, 21764,
  33856, 43259, 6822, 16822, 37201, 170864, 5938, 15938, 26822, 7203, 17203, 37202, 25938, 43856, 62462, 4353, 14353, 7016, 17016, 100865,
  74849, 3060, 13060, 1265, 11265, 56919, 101564, 23060, 7204, 17204, 34353, 107014, 37016, 52163, 27204, 75839, 33060, 47203, 31265, 63259,
  7112, 4055, 14055, 37204, 106233, 47016, 27112, 24055, 113159, 43060, 72761, 41265, 106036, 6234, 16234, 37112, 34055, 157011, 4651, 14651,
  6627, 16627, 57016, 76332, 5345, 5444, 6529, 16529, 36234, 2562, 12562, 25444, 66, 166, 5246, 15246, 73856, 5543, 15543, 266,
  10266, 36529, 94849, 6725, 1365, 11365, 44651, 30066, 30166, 26725, 366, 10366, 35543, 45444, 2263, 2861, 12861, 42562, 36725, 31365,
  5642, 6431, 16431, 54651, 93458, 30366, 466, 10466, 77016, 32263, 32861, 46725, 20466, 7113, 7017, 17017, 36431, 50066, 40366, 27113,
  27017, 7207, 3558, 4254, 14254, 96332, 66627, 566, 10566, 24254, 65345, 65444, 66529, 20566, 3359, 6823, 3757, 13757, 34254, 4552,
  14552, 26823, 23757, 65543, 76234, 24552, 56431, 111065, 87204, 33359, 1465, 11465, 225737, 666, 10666, 40566, 21465, 76529, 57113, 20666,
  62263, 62861, 43359, 6136, 7208, 6333, 16333, 44552, 30666, 26136, 1964, 11964, 3160, 13160, 76725, 71365, 3956, 13956, 23160, 5840,
  15840, 40666, 23956, 101764, 766, 10766, 72861, 33160, 63558, 64254, 20766, 33956, 7114, 17114, 35840, 2662, 12662, 70466, 27114, 30766,
  43160, 22662, 63757, 86725, 43956, 2363, 12363, 37114, 56136, 57208, 32662, 22363, 40766, 7209, 17209, 51964, 6921, 7018, 17018, 27209,
  866, 1565, 11565, 6628, 4850, 14850, 20866, 21565, 37209, 26628, 24850, 4453, 14453, 42363, 6726, 5939, 2961, 12961, 36628, 34850,
  26726, 6530, 4155, 14155, 46921, 47018, 34453, 26530, 24155, 36726, 35939, 32961, 44850, 95642, 76136, 77208, 36530, 34155, 6235, 16235,
  170365, 966, 10966, 45939, 26235, 50866, 2064, 12064, 7210, 17210, 44155, 62363, 22064, 36235, 6824, 16824, 30966, 7115, 17115, 56726,
  26824, 32064, 66921, 27115, 87208, 86333, 46235, 54155, 6432, 4751, 14751, 106431, 37115, 127016, 26432, 24751, 47210, 1665, 3658, 13658,
  3459, 13459, 6038, 16038, 23658, 47115, 23459, 1066, 11066, 251562, 110266, 52064, 31665, 21066, 76628, 33459, 46432, 36038, 96333, 56824,
  165542, 2463, 3857, 13857, 66235, 41665, 2762, 12762, 3260, 7211, 5445, 15445, 22762, 56432, 4354, 5346, 5544, 15544, 156626, 261462,
  24354, 25346, 25544, 6922, 16922, 35445, 133060, 56038, 92662, 7300, 7301, 5247, 15247, 5643, 15643, 27300, 27301, 7302, 1166, 11166,
  101964, 86530, 44354, 27302, 6334, 4652, 14652, 2164, 7116, 17116, 7303, 17303, 4056, 14056, 27116, 55445, 27303, 47300, 1765, 11765,
  6137, 5742, 3061, 13061, 21765, 37303, 26137, 25742, 23061, 7304, 17304, 6727, 6629, 16629, 57300, 27304, 7212, 17212, 26629, 124254,
  44056, 65346, 27212, 51166, 37304, 175047, 36727, 36629, 46137, 45742, 43061, 37212, 52164, 57116, 1266, 11266, 5049, 15049, 83658, 6825,
  5841, 15841, 6531, 16531, 47212, 26825, 25841, 53061, 26531, 31266, 66334, 35049, 104155, 62164, 36825, 35841, 56727, 36531, 64056, 126136,
  77300, 7020, 2563, 12563, 45049, 7306, 17306, 27020, 4255, 14255, 46531, 27306, 4553, 14553, 24255, 67304, 37020, 32563, 24553, 51266,
  37306, 55049, 2862, 12862, 1865, 4950, 14950, 34553, 22862, 67, 167, 3559, 13559, 2264, 12264, 1366, 267, 10267, 81166, 3758,
  13758, 6433, 7307, 17307, 30067, 23758, 33559, 367, 10367, 3360, 13360, 30267, 41865, 20367, 33758, 23360, 36433, 37307, 40167, 43559,
  86137, 42264, 30367, 467, 10467, 71266, 95643, 43758, 62563, 20467, 47307, 67306, 86629, 3957, 13957, 40367, 53559, 43360, 30467, 23957,
  51366, 50267, 216232, 97303, 567, 4851, 14851, 57307, 33957, 113658, 20567, 6039, 16039, 3161, 13161, 60067, 60167, 26039, 111066, 23161,
  34851, 1466, 11466, 74553, 96727, 63758, 36039, 21466, 7214, 17214, 667, 10667, 40567, 44851, 6728, 1965, 11965, 102164, 53957, 46039,
  26728, 21965, 7021, 17021, 72264, 30667, 71366, 6630, 2663, 6335, 6826, 16826, 76433, 4156, 7309, 17309, 26826, 37021, 40667, 24156,
  27309, 767, 10767, 32663, 2364, 12364, 51466, 20767, 34156, 37309, 22364, 64851, 350061, 57214, 70467, 46630, 4752, 14752, 46826, 32364,
  51965, 5446, 15446, 2962, 12962, 94553, 105049, 25446, 202661, 6532, 16532, 34752, 1566, 11566, 56335, 6924, 16924, 867, 10867, 57309,
  66728, 26924, 76039, 20867, 36532, 127300, 50767, 31566, 67021, 7310, 17310, 42962, 30867, 7215, 5248, 15248, 66826, 46532, 104255, 27215,
  25248, 54752, 93360, 46924, 37310, 40867, 55446, 3659, 13659, 35248, 62364, 2065, 12065, 23659, 56532, 3460, 13460, 22065, 967, 4355,
  14355, 23460, 33659, 102264, 20967, 3858, 13858, 5149, 15149, 62962, 33460, 23858, 70767, 25149, 34355, 43659, 117306, 7119, 4653, 14653,
  6434, 16434, 35149, 27119, 24653, 141066, 6237, 16237, 1666, 3261, 7311, 17311, 26237, 34653, 21666, 23261, 27311, 134056, 126531, 2763,
  2464, 12464, 113559, 31666, 1067, 11067, 22464, 96728, 46434, 4057, 14057, 5050, 15050, 63659, 32763, 7400, 7401, 17401, 47311, 31067,
  77310, 27400, 27401, 6729, 7216, 17216, 35050, 6827, 16827, 26729, 27216, 37401, 41067, 26827, 53261, 57311, 7403, 17403, 36729, 37216,
  100667, 124950, 27403, 47400, 47401, 52464, 66434, 123559, 6631, 3062, 13062, 37403, 2165, 12165, 26631, 1167, 11167, 7312, 17312, 106335,
  6925, 16925, 96532, 27312, 33062, 62763, 4951, 14951, 56729, 1766, 11766, 4554, 14554, 134255, 102364, 21766, 46631, 24554, 80967, 4256
]
private lemma hc3_5 : check3VarList 12644 c3_5 = true := by decide +kernel
private lemma hl3_5 : c3_5.length = 1000 := by decide +kernel

private def c3_6 : List ℕ :=
[
  6336, 16336, 67401, 41167, 31766, 24256, 26336, 85149, 46925, 66729, 67216, 72464, 7120, 17120, 34256, 36336, 133559, 41766, 27120, 44554,
  51167, 116826, 6533, 16533, 92065, 56925, 77400, 37120, 26533, 83261, 87311, 1267, 11267, 151765, 51766, 63062, 54554, 21267, 62165, 82763,
  47120, 2564, 7023, 17023, 54256, 56336, 3560, 13560, 3759, 13759, 7313, 17313, 4852, 14852, 23759, 2863, 12863, 37023, 24852, 41267,
  73062, 22863, 93261, 33759, 87216, 37313, 66336, 34852, 7407, 17407, 3361, 13361, 92763, 92464, 27407, 1866, 3958, 13958, 2265, 12265,
  44852, 21866, 23958, 37407, 22265, 33361, 52564, 57023, 66533, 83062, 31866, 33958, 68, 168, 10168, 4455, 14455, 5645, 5447, 268,
  10268, 24455, 112065, 25645, 25447, 6435, 16435, 30068, 30168, 81766, 368, 7408, 17408, 5744, 15744, 5348, 15348, 27408, 6730, 16730,
  3162, 13162, 71267, 44455, 26730, 30368, 468, 10468, 35744, 4753, 4157, 6926, 16926, 7121, 17121, 24753, 24157, 26926, 40368, 27121,
  5843, 15843, 55645, 5249, 7218, 17218, 25843, 568, 10568, 25249, 27218, 81267, 94256, 20568, 40468, 6632, 16632, 44753, 1467, 11467,
  7409, 17409, 30568, 56730, 21467, 53162, 1966, 2664, 12664, 72265, 36632, 45249, 21966, 668, 10668, 37409, 56926, 67408, 5942, 15942,
  154851, 7024, 5150, 15150, 25942, 55843, 41467, 27024, 25150, 2365, 12365, 161366, 50568, 35942, 41966, 22365, 2963, 12963, 82265, 67121,
  56632, 40668, 22963, 51467, 768, 10768, 45942, 125050, 92863, 47024, 4356, 14356, 52664, 60568, 7315, 7410, 17410, 4654, 14654, 30768,
  27315, 6534, 3660, 13660, 42963, 34356, 57024, 6041, 16041, 1567, 11567, 75843, 5051, 15051, 3859, 13859, 3461, 13461, 25051, 60668,
  868, 10868, 23461, 47410, 31567, 44654, 20868, 35051, 65150, 33859, 43660, 33461, 90268, 7219, 17219, 30868, 126925, 41567, 72664, 27219,
  7122, 17122, 2066, 12066, 43461, 101866, 27122, 53660, 22066, 75942, 60768, 96730, 4058, 14058, 51567, 37122, 3262, 13262, 24058, 6829,
  16829, 968, 10968, 64654, 96926, 26829, 81966, 6140, 6927, 16927, 42066, 33262, 182563, 4952, 14952, 61567, 30968, 97218, 2764, 6731,
  16731, 74356, 36140, 36927, 22764, 1667, 7500, 7501, 17501, 40968, 103162, 21667, 27500, 27501, 7502, 17502, 4555, 14555, 76041, 67219,
  27502, 37500, 24555, 75051, 56829, 73859, 7025, 1068, 11068, 37502, 84356, 34555, 27025, 21068, 47500, 47501, 4257, 14257, 54952, 183360,
  277012, 37025, 3063, 7412, 17412, 66829, 7504, 17504, 6633, 16633, 51667, 34257, 27504, 66140, 26633, 41068, 83461, 33063, 6239, 16239,
  80868, 37504, 116926, 2166, 12166, 4853, 14853, 73262, 5646, 5547, 15547, 7505, 17505, 36239, 25646, 25547, 46633, 27505, 1168, 11168,
  34853, 5448, 15448, 35646, 21168, 95051, 1767, 11767, 57412, 72764, 76731, 42166, 21767, 7123, 17123, 133361, 35448, 45547, 77501, 5844,
  15844, 31767, 7317, 3760, 5349, 15349, 41168, 3561, 13561, 23760, 25349, 106534, 67504, 23561, 35844, 92066, 7413, 17413, 33760, 35349,
  112365, 47123, 27413, 51168, 66239, 3959, 2565, 12565, 147313, 62166, 47317, 5943, 15943, 73063, 1268, 11268, 84555, 3362, 5250, 7507,
  6338, 16338, 121966, 23362, 25250, 27507, 26338, 57317, 4754, 14754, 107122, 6928, 16928, 35250, 6830, 16830, 74853, 26928, 91667, 45943,
  26830, 57413, 41268, 34754, 166631, 43362, 36928, 47507, 46338, 2266, 12266, 52565, 1867, 4158, 6042, 16042, 44754, 7026, 17026, 24158,
  26042, 153560, 7508, 5151, 15151, 56338, 6732, 16732, 27508, 7221, 17221, 63959, 26732, 3163, 13163, 1368, 11368, 37508, 35151, 23163,
  41867, 69, 169, 10169, 37221, 7318, 17318, 20069, 269, 10269, 31368, 27318, 110968, 87123, 20269, 183858, 30069, 30169, 54158, 369,
  10369, 43163, 57026, 30269, 85349, 20369, 104257, 57508, 6141, 16141, 40169, 7509, 7124, 6437, 16437, 469, 10469, 27509, 27124, 5052,
  15052, 20469, 4655, 14655, 141966, 25052, 37509, 4357, 14357, 65151, 30469, 85943, 2665, 12665, 35052, 67221, 569, 10569, 22665, 47509,
  47124, 1468, 11468, 1967, 11967, 76042, 156926, 21468, 60169, 21967, 44655, 30569, 163958, 56141, 60269, 2964, 12964, 57124, 31967, 92565,
  2366, 12366, 669, 3661, 13661, 60369, 7510, 17510, 20669, 3860, 13860, 41967, 27510, 6240, 16240, 23860, 77318, 30669, 33661, 26240,
  115547, 37510, 87508, 3462, 13462, 65052, 4953, 14953, 36240, 23462, 40669, 43661, 24953, 769, 7319, 17319, 7222, 17222, 33462, 20769,
  6929, 4059, 14059, 77124, 76437, 52366, 26929, 24059, 30769, 37319, 75052, 37222, 1568, 11568, 7027, 6831, 16831, 6536, 16536, 80369,
  27027, 26831, 47319, 26536, 47222, 5647, 15647, 4556, 14556, 869, 10869, 25647, 5548, 15548, 71967, 20869, 113959, 112565, 25548, 2067,
  12067, 57222, 34556, 46831, 5845, 15845, 54059, 35548, 113362, 6339, 5449, 7416, 17416, 45647, 32067, 26339, 25449, 7125, 17125, 4258,
  14258, 81468, 7600, 2765, 4854, 14854, 37416, 42067, 27600, 22765, 969, 10969, 37125, 135646, 34258, 82964, 2466, 12466, 32765, 5350,
  15350, 66831, 22466, 7603, 17603, 25350, 87510, 44258, 1668, 11668, 47600, 32466, 44854, 64556, 7512, 17512, 57416, 116732, 37603, 171467,
  27512, 3064, 7604, 17604, 42466, 62067, 76831, 6043, 16043, 7320, 17320, 47603, 104655, 26043, 87319, 27320, 1069, 11069, 74556, 5251,
  15251, 52466, 21069, 67125, 37320, 25251, 96240, 7605, 17605, 7223, 17223, 31069, 6635, 16635, 35251, 27223, 6438, 16438, 26635, 57512,
  2167, 12167, 26438, 4457, 3761, 13761, 22167, 36635, 7417, 17417, 23761, 36438, 56043, 4755, 3562, 6142, 16142, 47223, 7606, 17606,
  3960, 13960, 145349, 37417, 27606, 91568, 23960, 1169, 11169, 1768, 5152, 15152, 43761, 21169, 57223, 6930, 16930, 7028, 17028, 71668,
  94556, 26930, 31169, 27028, 31768, 35152, 47606, 127509, 43960, 53761, 3363, 13363, 37028, 57417, 113661, 7607, 17607, 2566, 12566, 2865,
  12865, 27607, 4159, 14159, 97416, 22865, 62167, 71069, 7126, 17126, 37607, 223858, 32566, 130269, 6241, 16241, 92765, 34159, 43363, 64755,
  26241, 66142, 57028, 1269, 11269, 42566, 63960, 42865, 176140, 21269, 7321, 17321, 5053, 15053, 6537, 16537, 27321, 137124, 7608, 17608,
  26537, 66930, 46241, 67028, 27608, 37321, 2267, 12267, 116536, 36537, 180868, 7418, 3164, 4656, 14656, 1868, 11868, 27418, 6734, 16734,
  45053, 21868, 46537, 62566, 26734, 62865, 37418, 33164, 7224, 17224, 4358, 14358, 95251, 36734, 27224, 57321, 24358, 55053, 87606, 47418,
  43164, 44656, 97223, 37224, 1369, 11369, 46734, 7609, 17609, 61269, 21369, 52267, 107604, 27609, 112765, 86930, 70, 170, 10170, 31369,
  51868, 97417, 20070, 270, 10270, 4954, 5747, 15747, 5648, 15648, 83363, 24954, 25747, 57224, 370, 5846, 15846, 67418, 30270, 64656,
  20370, 5549, 15549, 2666, 12666, 40170, 106438, 25549, 87126, 22666, 470, 7515, 17515, 44954, 45747, 5945, 15945, 27515, 32666, 122765,
  2965, 12965, 7610, 6636, 16636, 5450, 1968, 11968, 27610, 26636, 1469, 570, 10570, 55648, 86537, 32965, 3463, 2367, 12367, 47515,
  7419, 17419, 23463, 22367, 4557, 6439, 6044, 16044, 42965, 60270, 24557, 26439, 26044, 45450, 41968, 37419, 57515, 670, 10670, 34557
]
private lemma hc3_6 : check3VarList 13644 c3_6 = true := by decide +kernel
private lemma hl3_6 : c3_6.length = 1000 := by decide +kernel

private def c3_7 : List ℕ :=
[
  5351, 15351, 137125, 20670, 43463, 42367, 25351, 57610, 47419, 4855, 14855, 51968, 30670, 46439, 46044, 6833, 16833, 67515, 107126, 75648,
  111768, 26833, 52367, 7611, 17611, 40670, 62965, 87609, 770, 10770, 36833, 56044, 61968, 7225, 17225, 165052, 61469, 44855, 37611, 27225,
  107321, 1569, 7516, 17516, 106537, 55351, 5252, 15252, 27516, 124755, 64557, 47611, 25252, 77610, 54855, 85846, 31569, 37516, 283658, 117126,
  56833, 35252, 2068, 7700, 870, 10870, 65351, 73463, 22068, 27700, 20870, 7702, 17702, 50770, 2766, 12766, 76439, 6538, 16538, 30870,
  22766, 6242, 16242, 6735, 7703, 17703, 37702, 26242, 70670, 26735, 7612, 17612, 36538, 2467, 12467, 7420, 17420, 82367, 36735, 22467,
  74855, 27420, 42766, 5153, 4756, 970, 3065, 13065, 32467, 25153, 7323, 17323, 23065, 92965, 77611, 97610, 27323, 1669, 11669, 34756,
  30970, 33065, 56538, 21669, 77225, 37323, 56242, 147223, 7705, 17705, 60870, 3762, 13762, 40970, 27705, 57612, 172964, 23762, 47323, 7517,
  17517, 3961, 13961, 37705, 132865, 6341, 16341, 3563, 7128, 17128, 50970, 1070, 11070, 23563, 27128, 57323, 33961, 21070, 143960, 7706,
  17706, 67420, 33563, 2168, 12168, 27706, 31070, 47517, 76538, 22168, 64756, 5054, 15054, 46341, 37706, 43563, 47128, 4160, 14160, 41070,
  6637, 16637, 82068, 24160, 7226, 17226, 26637, 47706, 143363, 3364, 13364, 42168, 34160, 57128, 67705, 23364, 7707, 17707, 1769, 11769,
  131868, 77323, 1170, 11170, 21769, 44160, 147126, 63961, 21170, 5748, 2866, 12866, 5847, 15847, 2567, 12567, 7421, 5649, 15649, 77705,
  6440, 16440, 27421, 25649, 35748, 32866, 5946, 15946, 110670, 32567, 41170, 37421, 25946, 183462, 53364, 36440, 5550, 15550, 42866, 4359,
  14359, 35946, 7518, 17518, 47421, 24359, 66637, 51170, 27518, 7324, 4955, 6045, 16045, 107700, 34359, 27324, 24955, 3165, 1270, 11270,
  124557, 57421, 55649, 23165, 21270, 34955, 5451, 15451, 61170, 2268, 12268, 55946, 25451, 31270, 107703, 22268, 62866, 47324, 44955, 46045,
  62567, 35451, 67421, 65649, 1869, 11869, 41270, 6144, 7709, 17709, 21869, 85054, 65946, 26144, 6736, 16736, 56045, 42268, 96341, 31869,
  26736, 72866, 36144, 37709, 87226, 64359, 6539, 5352, 15352, 36736, 136439, 55451, 26539, 25352, 52268, 46144, 47709, 3862, 13862, 1370,
  11370, 36539, 7031, 3663, 13663, 21370, 117420, 4558, 14558, 23663, 74359, 103961, 33862, 24558, 6243, 16243, 87421, 71, 171, 10171,
  2667, 7227, 17227, 7422, 271, 10271, 22667, 27227, 73165, 27422, 20271, 2966, 12966, 30171, 67709, 371, 6933
]
private lemma hc3_7 : check3VarList 14644 c3_7 = true := by decide +kernel
private lemma hl3_7 : c3_7.length = 357 := by decide +kernel

private lemma fourVar_6_7643 (n : ℕ) (h1 : 6 ≤ n) (h2 : n ≤ 7643) : FourVarAt5 n := by
  by_cases b0 : n < 1006
  · exact fourVar_of_check4VarList c4_0 6 n hc4_0 h1 (by rw [hl4_0]; omega)
  · by_cases b1 : n < 2006
    · exact fourVar_of_check4VarList c4_1 1006 n hc4_1 (by omega) (by rw [hl4_1]; omega)
    · by_cases b2 : n < 3006
      · exact fourVar_of_check4VarList c4_2 2006 n hc4_2 (by omega) (by rw [hl4_2]; omega)
      · by_cases b3 : n < 4006
        · exact fourVar_of_check4VarList c4_3 3006 n hc4_3 (by omega) (by rw [hl4_3]; omega)
        · by_cases b4 : n < 5006
          · exact fourVar_of_check4VarList c4_4 4006 n hc4_4 (by omega) (by rw [hl4_4]; omega)
          · by_cases b5 : n < 6006
            · exact fourVar_of_check4VarList c4_5 5006 n hc4_5 (by omega) (by rw [hl4_5]; omega)
            · by_cases b6 : n < 7006
              · exact fourVar_of_check4VarList c4_6 6006 n hc4_6 (by omega) (by rw [hl4_6]; omega)
              · exact fourVar_of_check4VarList c4_7 7006 n hc4_7 (by omega) (by rw [hl4_7]; omega)

private lemma threeVar_7644_15000 (n : ℕ) (h1 : 7644 ≤ n) (h2 : n ≤ 15000) : Conjecture5At 5 n := by
  by_cases b0 : n < 8644
  · exact threeVar_of_check3VarList c3_0 7644 n hc3_0 h1 (by rw [hl3_0]; omega)
  · by_cases b1 : n < 9644
    · exact threeVar_of_check3VarList c3_1 8644 n hc3_1 (by omega) (by rw [hl3_1]; omega)
    · by_cases b2 : n < 10644
      · exact threeVar_of_check3VarList c3_2 9644 n hc3_2 (by omega) (by rw [hl3_2]; omega)
      · by_cases b3 : n < 11644
        · exact threeVar_of_check3VarList c3_3 10644 n hc3_3 (by omega) (by rw [hl3_3]; omega)
        · by_cases b4 : n < 12644
          · exact threeVar_of_check3VarList c3_4 11644 n hc3_4 (by omega) (by rw [hl3_4]; omega)
          · by_cases b5 : n < 13644
            · exact threeVar_of_check3VarList c3_5 12644 n hc3_5 (by omega) (by rw [hl3_5]; omega)
            · by_cases b6 : n < 14644
              · exact threeVar_of_check3VarList c3_6 13644 n hc3_6 (by omega) (by rw [hl3_6]; omega)
              · exact threeVar_of_check3VarList c3_7 14644 n hc3_7 (by omega) (by rw [hl3_7]; omega)

private lemma fourVar_6_3871125 (n : ℕ) (h1 : 6 ≤ n) (h2 : n ≤ 3871125) : FourVarAt5 n := by
  by_cases hlow : n ≤ 7643
  · exact fourVar_6_7643 n h1 hlow
  · have htop : polygonalNumber 9 1050 + 15000 = 3871125 := by norm_num [polygonalNumber]
    obtain ⟨x3, _, hpx3, h3⟩ := poly_step_cover (Conjecture5At 5) 9 7644 15000 1050
      (by norm_num) (by norm_num) threeVar_7644_15000 (fun x hx => by omega) n (by omega) (by omega)
    obtain ⟨x0, x1, x2, hx⟩ := h3
    change n - polygonalNumber 9 x3 = polygonalNumber 6 x0 + polygonalNumber 7 x1 + polygonalNumber 8 x2 at hx
    exact ⟨x0, x1, x2, x3, by omega⟩

/-- **Phase 7d Headline Theorem — Complete Resolution of Sun's Conjecture 2 at `m = 5`**:
Every natural number `n : ℕ` (zero exceptions from `0` to `∞`) is representable as
`p₆(x₀) + p₇(x₁) + p₈(x₂) + p₉(x₃) + p₁₀(x₄)`. -/
theorem conjecture2_m5_all_nat (n : ℕ) : Conjecture2At 5 n := by
  by_cases h5 : n ≤ 5
  · exact conjecture2_m5_le_5 n h5
  · by_cases hmid : n ≤ 59942269390
    · have htop : 59942269390 ≤ polygonalNumber 10 483889 + 3871125 := by
        norm_num [polygonalNumber]
      obtain ⟨x4, _, hpx4, h4⟩ := poly_step_cover FourVarAt5 10 6 3871125 483889
        (by norm_num) (by norm_num) fourVar_6_3871125 (fun x hx => by omega) n (by omega) (by omega)
      obtain ⟨x0, x1, x2, x3, hx⟩ := h4
      exact conjecture2At5_of_five (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (by omega)
    · exact conjecture2_m5_ge_N5 n (by omega)

/-! ### Part 3: Infinite Pell-Family & `m = 7` Orthogonal Sphere Identities -/

/-- **Infinite Pell-Family Orthogonal Sphere Identity**:
For `m = 2w² + v²` (in particular the Pell family `|2w² - v²| = 1`, giving
`m ∈ {3, 17, 99, 577, 3363, ...}`), the quadratic form `2mU₁² + 2U₂² + mU₃²`
maps orthogonally into a sum of three integer squares. -/
theorem pell_orthogonal_sphere_identity (w v U1 U2 U3 : ℤ)
    (_hpell : 2 * w ^ 2 - v ^ 2 = 1 ∨ v ^ 2 - 2 * w ^ 2 = 1) :
    let m : ℤ := 2 * w ^ 2 + v ^ 2
    (-v * U1 + U2 + w * U3) ^ 2 + (-v * U1 - U2 + w * U3) ^ 2 + (2 * w * U1 + v * U3) ^ 2 =
      2 * m * U1 ^ 2 + 2 * U2 ^ 2 + m * U3 ^ 2 := by
  dsimp only
  ring

/-- **Exact `m = 7` Orthogonal Sphere Bijection**:
`S₇² + T₇² + U₇² = 2 * (336 * (p₈(x₁) + p₉(x₂) + p₁₀(x₃)) + 451)` identically over `ℤ`. -/
theorem m7_orthogonal_sphere_int (x1 x2 x3 r n : ℕ)
    (hn : n = polygonalNumber 8 x1 + polygonalNumber 9 x2 + polygonalNumber 10 x3 + r) :
    let v1 : ℤ := 3 * (x1 : ℤ) - 1
    let v2 : ℤ := 14 * (x2 : ℤ) - 5
    let v3 : ℤ := 8 * (x3 : ℤ) - 3
    (4 * v1 + 2 * v2 + 5 * v3) ^ 2 +
    (8 * v1 + 2 * v2 - 4 * v3) ^ 2 +
    (-12 * v1 + 2 * v2 - v3) ^ 2 =
      2 * (336 * ((n : ℤ) - (r : ℤ)) + 451) := by
  dsimp only
  have h8 : 2 * (polygonalNumber 8 x1 : ℤ) = 6 * (x1 : ℤ) ^ 2 - 4 * (x1 : ℤ) := by
    have hdiv : 2 * (x1 * (x1 - 1) / 2) = x1 * (x1 - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self x1).two_dvd
    have h1 : 2 * polygonalNumber 8 x1 = 6 * (x1 * (x1 - 1)) + 2 * x1 := by
      unfold polygonalNumber
      calc 2 * (6 * (x1 * (x1 - 1) / 2) + x1)
          = 6 * (2 * (x1 * (x1 - 1) / 2)) + 2 * x1 := by ring
        _ = 6 * (x1 * (x1 - 1)) + 2 * x1 := by rw [hdiv]
    have h1z : 2 * (polygonalNumber 8 x1 : ℤ) = ((6 * (x1 * (x1 - 1)) + 2 * x1 : ℕ) : ℤ) := by
      exact_mod_cast h1
    by_cases hx : x1 = 0
    · subst hx; simp [polygonalNumber]
    · push_cast at h1z; rw [Int.ofNat_sub (by omega : 1 ≤ x1)] at h1z; push_cast at h1z; linarith
  have h9 := poly9_two_mul_int x2
  have h10 := poly10_int x3
  have hnz : (n : ℤ) - (r : ℤ) =
      (polygonalNumber 8 x1 : ℤ) + (polygonalNumber 9 x2 : ℤ) + (polygonalNumber 10 x3 : ℤ) := by
    have hc : (n : ℤ) =
        ((polygonalNumber 8 x1 + polygonalNumber 9 x2 + polygonalNumber 10 x3 + r : ℕ) : ℤ) := by
      exact_mod_cast hn
    push_cast at hc; linarith
  rw [hnz]
  linear_combination -336 * h8 - 336 * h9 - 672 * h10

/-- Unconditional existence of the `m = 7` sphere point for every `k : ℕ`,
seeded directly by `sum_three_squares_of_two_mul_odd`. -/
theorem m7_sphere_exists (k : ℕ) :
    ∃ S T U : ℤ, S ^ 2 + T ^ 2 + U ^ 2 = 2 * (336 * (k : ℤ) + 451) := by
  obtain ⟨S, T, U, h⟩ := sum_three_squares_of_two_mul_odd (336 * k + 451) (by omega)
  exact ⟨S, T, U, by push_cast at h; linarith⟩

end OeisA160324
