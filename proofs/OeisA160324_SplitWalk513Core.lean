module

public import OeisA160324_SplitWalkCore

/-!
# Phase 11 (`v10.0`) — `{5, 13}` Split-Prime Same-Sphere Walk Core (`p ∈ {3, 5, 7, 13, 29, 37, 41}`)

Reuses `OeisA160324.m3_of_two_wall_cone`, `IntMat3`, `OpData`, `StateData`, `o3zList`,
`ops3List`/`ops5List`/`ops7List`/`ops13List`, `states3List`/`states5List`/`states7List`/`states13List`,
`farkas_impossible`, `tri4Rays`, `weyl_split_4tri_scaled`, `M12C`, `M36C`, and `checkLazySlot`
verbatim from `OeisA160324_SplitWalkCore` (untouched), and adds:
- Extended split-prime arithmetic, tangent-line theorem, and `O(p^2)` sorted completeness
  for `p ∈ {3, 5, 7, 13, 29, 37, 41}`;
- Coupled `{5, 13}` operators (`d ∈ {1, 5, 13, 65}`) and lazy mod-12/mod-36 `W₄` slot soundness;
- Generic `HopEntry513` avalanche soundness (`a5`, `b13`, `r3`);
- Generic 5-tier killer-prime closure lemmas (`dec`, `f2`, `f3`, `fr3`, `it1`).
-/

@[expose] public section

namespace OeisA160324.SplitWalk513

open OeisA160324.SplitWalk5713

/-! ### Section 1: Extended Split-Prime Arithmetic (`p ∈ {3, 5, 7, 13, 29, 37, 41}`) -/

def isExtSplitPrime (p : ℕ) : Bool :=
  p == 3 || p == 5 || p == 7 || p == 13 || p == 29 || p == 37 || p == 41

def invModP (p x : ℕ) : ℕ :=
  match p with
  | 3 => invMod 3 x
  | 5 => invMod 5 x
  | 7 => invMod 7 x
  | 13 => invMod 13 x
  | 29 => match x % 29 with
          | 1 => 1 | 2 => 15 | 3 => 10 | 4 => 22 | 5 => 6 | 6 => 5 | 7 => 25
          | 8 => 11 | 9 => 13 | 10 => 3 | 11 => 8 | 12 => 17 | 13 => 9 | 14 => 27
          | 15 => 2 | 16 => 20 | 17 => 12 | 18 => 21 | 19 => 26 | 20 => 16 | 21 => 18
          | 22 => 4 | 23 => 24 | 24 => 23 | 25 => 7 | 26 => 19 | 27 => 14 | 28 => 28 | _ => 0
  | 37 => match x % 37 with
          | 1 => 1 | 2 => 19 | 3 => 25 | 4 => 28 | 5 => 15 | 6 => 31 | 7 => 16
          | 8 => 14 | 9 => 33 | 10 => 26 | 11 => 27 | 12 => 34 | 13 => 20 | 14 => 8
          | 15 => 5 | 16 => 7 | 17 => 24 | 18 => 35 | 19 => 2 | 20 => 13 | 21 => 30
          | 22 => 32 | 23 => 29 | 24 => 17 | 25 => 3 | 26 => 10 | 27 => 11 | 28 => 4
          | 29 => 23 | 30 => 21 | 31 => 6 | 32 => 22 | 33 => 9 | 34 => 12 | 35 => 18
          | 36 => 36 | _ => 0
  | 41 => match x % 41 with
          | 1 => 1 | 2 => 21 | 3 => 14 | 4 => 31 | 5 => 33 | 6 => 7 | 7 => 6
          | 8 => 36 | 9 => 32 | 10 => 37 | 11 => 15 | 12 => 24 | 13 => 19 | 14 => 3
          | 15 => 11 | 16 => 18 | 17 => 29 | 18 => 16 | 19 => 13 | 20 => 39 | 21 => 2
          | 22 => 28 | 23 => 25 | 24 => 12 | 25 => 23 | 26 => 30 | 27 => 38 | 28 => 22
          | 29 => 17 | 30 => 26 | 31 => 4 | 32 => 9 | 33 => 5 | 34 => 35 | 35 => 34
          | 36 => 8 | 37 => 10 | 38 => 27 | 39 => 20 | 40 => 40 | _ => 0
  | _ => 0

lemma invModP_pos {p : ℕ} (hp : isExtSplitPrime p = true) : 0 < p := by
  simp only [isExtSplitPrime, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> norm_num

lemma isExtSplitPrime_prime {p : ℕ} (hp : isExtSplitPrime p = true) : Nat.Prime p := by
  simp only [isExtSplitPrime, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide

private lemma invModP_check_all :
    [3, 5, 7, 13, 29, 37, 41].all (fun q => (List.range q).all (fun r =>
      Nat.beq r 0 || Nat.beq ((r * invModP q r) % q) 1)) = true := by decide +kernel

private lemma invModP_mod_arg (q x : ℕ) : invModP q x = invModP q (x % q) := by
  match q with
  | 3 => simp [invModP, invMod]
  | 5 => simp [invModP, invMod]
  | 7 => simp [invModP, invMod]
  | 13 => simp [invModP, invMod]
  | 29 => simp [invModP]
  | 37 => simp [invModP]
  | 41 => simp [invModP]
  | 0 | 1 | 2 | 4 | 6 | 8 | 9 | 10 | 11 | 12
  | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28
  | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 38 | 39 | 40 | _ + 42 => rfl

lemma invModP_mul_mod {p x : ℕ} (hp : isExtSplitPrime p = true) (hx : x % p ≠ 0) :
    (x * invModP p x) % p = 1 := by
  have hp_mem : p ∈ [3, 5, 7, 13, 29, 37, 41] := by
    simp only [isExtSplitPrime, Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> simp
  have hp_pos := invModP_pos hp
  have hr := List.all_eq_true.mp (List.all_eq_true.mp invModP_check_all p hp_mem) (x % p)
    (List.mem_range.mpr (Nat.mod_lt x hp_pos))
  simp only [Bool.or_eq_true, Nat.beq_eq] at hr
  rcases hr with h0 | h1
  · exact absurd h0 hx
  · rw [invModP_mod_arg, Nat.mul_mod, ← Nat.mul_mod]; simpa [Nat.mul_mod] using h1

def canonProjNatP (p a b c : ℕ) : ℕ × ℕ × ℕ :=
  let x := a % p; let y := b % p; let z := c % p
  if x != 0 then let inv := invModP p x; (1, (y * inv) % p, (z * inv) % p)
  else if y != 0 then let inv := invModP p y; (0, 1, (z * inv) % p)
  else if z != 0 then (0, 0, 1)
  else (0, 0, 0)

def canonProjIntP (p : ℕ) (v : ℤ × ℤ × ℤ) : ℕ × ℕ × ℕ :=
  canonProjNatP p (v.1 % (p : ℤ)).toNat (v.2.1 % (p : ℤ)).toNat (v.2.2 % (p : ℤ)).toNat

lemma canonProjIntP_eq_old {p : ℕ} (hp : isSplitPrime p = true) (v : ℤ × ℤ × ℤ) :
    canonProjIntP p v = canonProjInt p v := by
  simp only [isSplitPrime, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with ((rfl | rfl) | rfl) | rfl <;> rfl

lemma canonProjIntP_congr {p : ℕ} (v w : ℤ × ℤ × ℤ)
    (h1 : v.1 % (p : ℤ) = w.1 % (p : ℤ))
    (h2 : v.2.1 % (p : ℤ) = w.2.1 % (p : ℤ))
    (h3 : v.2.2 % (p : ℤ) = w.2.2 % (p : ℤ)) :
    canonProjIntP p v = canonProjIntP p w := by
  simp only [canonProjIntP, h1, h2, h3]

lemma canonProjIntP_scale {p : ℕ} (hp : isExtSplitPrime p = true) {c : ℤ}
    (hc : c % (p : ℤ) ≠ 0) (v : ℤ × ℤ × ℤ) :
    canonProjIntP p (c * v.1, c * v.2.1, c * v.2.2) = canonProjIntP p v := by
  have hp_prime := isExtSplitPrime_prime hp
  have hp_pos := hp_prime.pos
  let cn := (c % (p : ℤ)).toNat
  let xn := (v.1 % (p : ℤ)).toNat
  let yn := (v.2.1 % (p : ℤ)).toNat
  let zn := (v.2.2 % (p : ℤ)).toNat
  have hcn_z : (cn : ℤ) = c % (p : ℤ) := int_mod_toNat_cast hp_pos c
  have hcn_lt : cn < p := by
    have := Int.emod_lt_of_pos c (by omega : (0 : ℤ) < p)
    have := Int.emod_nonneg c (by omega : (p : ℤ) ≠ 0); omega
  have hcn_ne : cn % p ≠ 0 := by rw [Nat.mod_eq_of_lt hcn_lt]; omega
  have hmul_eq : ∀ w : ℤ, ((c * w) % (p : ℤ)).toNat = (cn * (w % (p : ℤ)).toNat) % p := by
    intro w
    have hw_z : ((w % (p : ℤ)).toNat : ℤ) = w % (p : ℤ) := int_mod_toNat_cast hp_pos w
    have h1 : (((cn * (w % (p : ℤ)).toNat) % p : ℕ) : ℤ) = (c * w) % (p : ℤ) := by
      push_cast; rw [hcn_z, hw_z, ← Int.mul_emod]
    have h2 : (((c * w) % (p : ℤ)).toNat : ℤ) = (c * w) % (p : ℤ) := int_mod_toNat_cast hp_pos (c * w)
    exact_mod_cast (h2.trans h1.symm)
  have hnz_mul : ∀ a : ℕ, a < p → ((cn * a) % p ≠ 0 ↔ a ≠ 0) := by
    intro a ha; constructor
    · intro h ha0; subst ha0; simp at h
    · intro ha0 h0
      rcases hp_prime.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
      · exact hcn_ne (Nat.mod_eq_zero_of_dvd h1)
      · exact ha0 (Nat.eq_zero_of_dvd_of_lt h2 ha)
  have hinv_cancel : ∀ a b : ℕ, a < p → a ≠ 0 →
      (((cn * b) % p) * invModP p ((cn * a) % p)) % p = (b * invModP p a) % p := by
    intro a b ha ha0
    have hca : (cn * a) % p ≠ 0 := (hnz_mul a ha).mpr ha0
    have h1 : ((cn * a) % p) * invModP p ((cn * a) % p) % p = 1 :=
      invModP_mul_mod hp (by rw [Nat.mod_mod]; exact hca)
    have h2 : (a * invModP p a) % p = 1 := invModP_mul_mod hp (by rwa [Nat.mod_eq_of_lt ha])
    have h3 : (cn * a * invModP p ((cn * a) % p)) % p = 1 := by
      rw [Nat.mul_mod, ← Nat.mul_mod]; simpa [Nat.mul_mod] using h1
    have h4 : (cn * invModP p ((cn * a) % p)) % p = invModP p a % p := by
      calc (cn * invModP p ((cn * a) % p)) % p
          = ((cn * invModP p ((cn * a) % p)) * (a * invModP p a)) % p := by
              rw [Nat.mul_mod (cn * invModP p ((cn * a) % p)) (a * invModP p a), h2, mul_one, Nat.mod_mod]
        _ = ((cn * a * invModP p ((cn * a) % p)) * invModP p a) % p := by congr 1; ring
        _ = invModP p a % p := by rw [Nat.mul_mod, h3, one_mul, Nat.mod_mod]
    calc (((cn * b) % p) * invModP p ((cn * a) % p)) % p
        = (b * (cn * invModP p ((cn * a) % p))) % p := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ring
      _ = (b * invModP p a) % p := by rw [Nat.mul_mod, h4, ← Nat.mul_mod]
  have hx_lt : xn < p := by have := Int.emod_lt_of_pos v.1 (by omega : (0 : ℤ) < p); have := Int.emod_nonneg v.1 (by omega : (p : ℤ) ≠ 0); omega
  have hy_lt : yn < p := by have := Int.emod_lt_of_pos v.2.1 (by omega : (0 : ℤ) < p); have := Int.emod_nonneg v.2.1 (by omega : (p : ℤ) ≠ 0); omega
  have hz_lt : zn < p := by have := Int.emod_lt_of_pos v.2.2 (by omega : (0 : ℤ) < p); have := Int.emod_nonneg v.2.2 (by omega : (p : ℤ) ≠ 0); omega
  unfold canonProjIntP canonProjNatP
  simp only [hmul_eq, Nat.mod_mod]
  change (if (cn * xn) % p != 0 then (1, (((cn * yn) % p) * invModP p ((cn * xn) % p)) % p, (((cn * zn) % p) * invModP p ((cn * xn) % p)) % p)
          else if (cn * yn) % p != 0 then (0, 1, (((cn * zn) % p) * invModP p ((cn * yn) % p)) % p)
          else if (cn * zn) % p != 0 then (0, 0, 1) else (0, 0, 0)) =
         (if xn % p != 0 then (1, (yn % p * invModP p (xn % p)) % p, (zn % p * invModP p (xn % p)) % p)
          else if yn % p != 0 then (0, 1, (zn % p * invModP p (yn % p)) % p)
          else if zn % p != 0 then (0, 0, 1) else (0, 0, 0))
  rw [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hz_lt]
  by_cases hx0 : xn = 0
  · rw [hx0]; simp only [mul_zero, Nat.zero_mod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hy0 : yn = 0
    · rw [hy0]; simp only [mul_zero, Nat.zero_mod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hz0 : zn = 0
      · rw [hz0]; simp only [mul_zero, Nat.zero_mod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      · have hcz0 : (cn * zn) % p ≠ 0 := (hnz_mul zn hz_lt).mpr hz0
        simp [hcz0, hz0]
    · have hcy0 : (cn * yn) % p ≠ 0 := (hnz_mul yn hy_lt).mpr hy0
      simp only [hcy0, hy0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [hinv_cancel yn zn hy_lt hy0]
  · have hcx0 : (cn * xn) % p ≠ 0 := (hnz_mul xn hx_lt).mpr hx0
    simp only [hcx0, hx0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [hinv_cancel xn yn hx_lt hx0, hinv_cancel xn zn hx_lt hx0]

lemma canonProjIntP_exists_scale {p : ℕ} (hp : isExtSplitPrime p = true) (v : ℤ × ℤ × ℤ)
    (hne : canonProjIntP p v ≠ (0, 0, 0)) :
    ∃ k : ℤ, k % (p : ℤ) ≠ 0 ∧
      let s := canonProjIntP p v
      v.1 % (p : ℤ) = (k * (s.1 : ℤ)) % (p : ℤ) ∧
      v.2.1 % (p : ℤ) = (k * (s.2.1 : ℤ)) % (p : ℤ) ∧
      v.2.2 % (p : ℤ) = (k * (s.2.2 : ℤ)) % (p : ℤ) := by
  have hp_pos := invModP_pos hp
  let xn := (v.1 % (p : ℤ)).toNat
  let yn := (v.2.1 % (p : ℤ)).toNat
  let zn := (v.2.2 % (p : ℤ)).toNat
  have hxz : (xn : ℤ) = v.1 % (p : ℤ) := int_mod_toNat_cast hp_pos v.1
  have hyz : (yn : ℤ) = v.2.1 % (p : ℤ) := int_mod_toNat_cast hp_pos v.2.1
  have hzz : (zn : ℤ) = v.2.2 % (p : ℤ) := int_mod_toNat_cast hp_pos v.2.2
  have hx_lt : xn < p := by have := Int.emod_lt_of_pos v.1 (by omega : (0 : ℤ) < p); have := Int.emod_nonneg v.1 (by omega : (p : ℤ) ≠ 0); omega
  have hy_lt : yn < p := by have := Int.emod_lt_of_pos v.2.1 (by omega : (0 : ℤ) < p); have := Int.emod_nonneg v.2.1 (by omega : (p : ℤ) ≠ 0); omega
  have hz_lt : zn < p := by have := Int.emod_lt_of_pos v.2.2 (by omega : (0 : ℤ) < p); have := Int.emod_nonneg v.2.2 (by omega : (p : ℤ) ≠ 0); omega
  have hback : ∀ a b : ℕ, a < p → a ≠ 0 → (a * ((b * invModP p a) % p)) % p = b % p := by
    intro a b ha ha0
    have hi := invModP_mul_mod hp (by rwa [Nat.mod_eq_of_lt ha])
    calc (a * ((b * invModP p a) % p)) % p
        = (b * (a * invModP p a)) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ring
      _ = b % p := by rw [Nat.mul_mod, hi, mul_one, Nat.mod_mod]
  by_cases hx0 : xn = 0
  · by_cases hy0 : yn = 0
    · by_cases hz0 : zn = 0
      · exfalso; apply hne; simp [canonProjIntP, canonProjNatP, xn, yn, zn, hx0, hy0, hz0]
      · refine ⟨(zn : ℤ), by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega, ?_⟩
        have hcp : canonProjIntP p v = (0, 0, 1) := by
          simp [canonProjIntP, canonProjNatP, xn, yn, zn, hx0, hy0, hz0, Nat.mod_eq_of_lt hz_lt]
        simp only [hcp, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, Int.zero_emod]
        exact ⟨by omega, by omega, by rw [← hzz, Int.emod_eq_of_lt (by omega) (by omega)]⟩
    · refine ⟨(yn : ℤ), by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega, ?_⟩
      have hcp : canonProjIntP p v = (0, 1, (zn * invModP p yn) % p) := by
        simp [canonProjIntP, canonProjNatP, xn, yn, zn, hx0, hy0, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hz_lt]
      have hz_eq : ((yn * ((zn * invModP p yn) % p)) % p : ℕ) = zn := by
        rw [hback yn zn hy_lt hy0, Nat.mod_eq_of_lt hz_lt]
      simp only [hcp, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, Int.zero_emod]
      refine ⟨by omega, by rw [← hyz, Int.emod_eq_of_lt (by omega) (by omega)], ?_⟩
      have hc : (((yn * ((zn * invModP p yn) % p)) % p : ℕ) : ℤ) = (zn : ℤ) := by exact_mod_cast hz_eq
      rw [← hzz, ← hc]; simp only [Nat.cast_mul, Int.natCast_emod]
  · refine ⟨(xn : ℤ), by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega, ?_⟩
    have hcp : canonProjIntP p v = (1, (yn * invModP p xn) % p, (zn * invModP p xn) % p) := by
      simp [canonProjIntP, canonProjNatP, xn, yn, zn, hx0, Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hz_lt]
    have hy_eq : ((xn * ((yn * invModP p xn) % p)) % p : ℕ) = yn := by
      rw [hback xn yn hx_lt hx0, Nat.mod_eq_of_lt hy_lt]
    have hz_eq : ((xn * ((zn * invModP p xn) % p)) % p : ℕ) = zn := by
      rw [hback xn zn hx_lt hx0, Nat.mod_eq_of_lt hz_lt]
    simp only [hcp, Nat.cast_one, mul_one]
    refine ⟨by rw [← hxz, Int.emod_eq_of_lt (by omega) (by omega)], ?_, ?_⟩
    · have hc : (((xn * ((yn * invModP p xn) % p)) % p : ℕ) : ℤ) = (yn : ℤ) := by exact_mod_cast hy_eq
      rw [← hyz, ← hc]; simp only [Nat.cast_mul, Int.natCast_emod]
    · have hc : (((xn * ((zn * invModP p xn) % p)) % p : ℕ) : ℤ) = (zn : ℤ) := by exact_mod_cast hz_eq
      rw [← hzz, ← hc]; simp only [Nat.cast_mul, Int.natCast_emod]

lemma canonProjIntP_apply_mat {p : ℕ} (hp : isExtSplitPrime p = true) (M : IntMat3) (v : ℤ × ℤ × ℤ)
    (hne : canonProjIntP p v ≠ (0, 0, 0)) :
    let s := canonProjIntP p v
    canonProjIntP p (matApply M v) = canonProjIntP p (matApply M ((s.1 : ℤ), (s.2.1 : ℤ), (s.2.2 : ℤ))) := by
  obtain ⟨k, hk, hx, hy, hz⟩ := canonProjIntP_exists_scale hp v hne
  let s : ℤ × ℤ × ℤ := ((canonProjIntP p v).1, (canonProjIntP p v).2.1, (canonProjIntP p v).2.2)
  have hcongr_row : ∀ a b c : ℤ,
      (a * v.1 + b * v.2.1 + c * v.2.2) % (p : ℤ) =
        (a * (k * s.1) + b * (k * s.2.1) + c * (k * s.2.2)) % (p : ℤ) := by
    intro a b c
    calc (a * v.1 + b * v.2.1 + c * v.2.2) % (p : ℤ)
        = (a * (v.1 % p) + b * (v.2.1 % p) + c * (v.2.2 % p)) % p := by
            simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
      _ = (a * ((k * s.1) % p) + b * ((k * s.2.1) % p) + c * ((k * s.2.2) % p)) % p := by
            rw [hx, hy, hz]
      _ = (a * (k * s.1) + b * (k * s.2.1) + c * (k * s.2.2)) % p := by
            simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hsm : canonProjIntP p (matApply M v) =
      canonProjIntP p (k * (matApply M s).1, k * (matApply M s).2.1, k * (matApply M s).2.2) := by
    refine canonProjIntP_congr _ _ ?_ ?_ ?_
    · simpa [matApply, IntMat3.s, mul_add, mul_left_comm] using hcongr_row M.a11 M.a12 M.a13
    · simpa [matApply, IntMat3.t, mul_add, mul_left_comm] using hcongr_row M.a21 M.a22 M.a23
    · simpa [matApply, IntMat3.u, mul_add, mul_left_comm] using hcongr_row M.a31 M.a32 M.a33
  rw [hsm, canonProjIntP_scale hp hk]

/-! ### Section 2: Extended Tangent-Line Theorem (`T_p`) -/

def tangentLinePtsP (p : ℕ) (op : OpData) (sig : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  let s := op.mat.s (sig.1 : ℤ) (sig.2.1 : ℤ) (sig.2.2 : ℤ)
  let t := op.mat.t (sig.1 : ℤ) (sig.2.1 : ℤ) (sig.2.2 : ℤ)
  let u := op.mat.u (sig.1 : ℤ) (sig.2.1 : ℤ) (sig.2.2 : ℤ)
  let p0 := ((s / (p : ℤ)) % (p : ℤ)).toNat
  let p1 := ((t / (p : ℤ)) % (p : ℤ)).toNat
  let p2 := ((u / (p : ℤ)) % (p : ℤ)).toNat
  (List.range p).map fun k =>
    canonProjNatP p (p0 + k * op.u.1) (p1 + k * op.u.2.1) (p2 + k * op.u.2.2)

theorem tangent_line_soundP {p : ℕ} (hp : isExtSplitPrime p = true) (op : OpData)
    (sig : ℕ × ℕ × ℕ) (v w : ℤ × ℤ × ℤ)
    (hrank : opRank1Mod p op = true)
    (hdiv_sig :
      (p : ℤ) ∣ op.mat.s sig.1 sig.2.1 sig.2.2 ∧
      (p : ℤ) ∣ op.mat.t sig.1 sig.2.1 sig.2.2 ∧
      (p : ℤ) ∣ op.mat.u sig.1 sig.2.1 sig.2.2)
    (hsig : canonProjIntP p v = sig)
    (hne : sig ≠ (0, 0, 0))
    (hw1 : (p : ℤ) * w.1 = op.mat.s v.1 v.2.1 v.2.2)
    (hw2 : (p : ℤ) * w.2.1 = op.mat.t v.1 v.2.1 v.2.2)
    (hw3 : (p : ℤ) * w.2.2 = op.mat.u v.1 v.2.1 v.2.2) :
    canonProjIntP p w ∈ tangentLinePtsP p op sig := by
  have hp_pos := invModP_pos hp
  obtain ⟨c, _, hx_c, hy_c, hz_c⟩ := canonProjIntP_exists_scale hp v (by rwa [hsig])
  rw [hsig] at hx_c hy_c hz_c
  obtain ⟨q0, hq0⟩ : (p : ℤ) ∣ v.1 - c * sig.1 := Int.modEq_iff_dvd.mp (by rw [Int.ModEq]; exact hx_c.symm)
  obtain ⟨q1, hq1⟩ : (p : ℤ) ∣ v.2.1 - c * sig.2.1 := Int.modEq_iff_dvd.mp (by rw [Int.ModEq]; exact hy_c.symm)
  obtain ⟨q2, hq2⟩ : (p : ℤ) ∣ v.2.2 - c * sig.2.2 := Int.modEq_iff_dvd.mp (by rw [Int.ModEq]; exact hz_c.symm)
  have hv1 : v.1 = c * sig.1 + p * q0 := by linarith
  have hv2 : v.2.1 = c * sig.2.1 + p * q1 := by linarith
  have hv3 : v.2.2 = c * sig.2.2 + p * q2 := by linarith
  let ps0 := op.mat.s sig.1 sig.2.1 sig.2.2 / (p : ℤ)
  let ps1 := op.mat.t sig.1 sig.2.1 sig.2.2 / (p : ℤ)
  let ps2 := op.mat.u sig.1 sig.2.1 sig.2.2 / (p : ℤ)
  have hps0 : (p : ℤ) * ps0 = op.mat.s sig.1 sig.2.1 sig.2.2 := Int.mul_ediv_cancel' hdiv_sig.1
  have hps1 : (p : ℤ) * ps1 = op.mat.t sig.1 sig.2.1 sig.2.2 := Int.mul_ediv_cancel' hdiv_sig.2.1
  have hps2 : (p : ℤ) * ps2 = op.mat.u sig.1 sig.2.1 sig.2.2 := Int.mul_ediv_cancel' hdiv_sig.2.2
  have hw_eq : ∀ (r0 r1 r2 : ℤ) (wj psj : ℤ),
      (p : ℤ) * wj = r0 * v.1 + r1 * v.2.1 + r2 * v.2.2 →
      (p : ℤ) * psj = r0 * sig.1 + r1 * sig.2.1 + r2 * sig.2.2 →
      wj = c * psj + (r0 * q0 + r1 * q1 + r2 * q2) := by
    intro r0 r1 r2 wj psj ha hb
    have hmul : (p : ℤ) * wj = (p : ℤ) * (c * psj + (r0 * q0 + r1 * q1 + r2 * q2)) := by
      rw [ha, hv1, hv2, hv3]; linear_combination -c * hb
    exact mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) hmul
  have hw1' := hw_eq op.mat.a11 op.mat.a12 op.mat.a13 w.1 ps0 hw1 hps0
  have hw2' := hw_eq op.mat.a21 op.mat.a22 op.mat.a23 w.2.1 ps1 hw2 hps1
  have hw3' := hw_eq op.mat.a31 op.mat.a32 op.mat.a33 w.2.2 ps2 hw3 hps2
  simp only [opRank1Mod, Bool.and_eq_true, Nat.beq_eq] at hrank
  rcases hrank with ⟨⟨⟨⟨⟨⟨⟨⟨h11, h12⟩, h13⟩, h21⟩, h22⟩, h23⟩, h31⟩, h32⟩, h33⟩
  have hmod_entry : ∀ (e : ℤ) (kj ui : ℕ), (e % (p : ℤ)).toNat = (kj * ui) % p →
      e % (p : ℤ) = ((kj : ℤ) * (ui : ℤ)) % (p : ℤ) := by
    intro e kj ui he
    have h1 : ((e % (p : ℤ)).toNat : ℤ) = e % (p : ℤ) := int_mod_toNat_cast hp_pos e
    have h2 : (((kj * ui) % p : ℕ) : ℤ) = ((kj : ℤ) * (ui : ℤ)) % (p : ℤ) := by push_cast; rfl
    rw [← h1, he, h2]
  have e11 := hmod_entry op.mat.a11 op.ks.1 op.u.1 h11
  have e12 := hmod_entry op.mat.a12 op.ks.2.1 op.u.1 h12
  have e13 := hmod_entry op.mat.a13 op.ks.2.2 op.u.1 h13
  have e21 := hmod_entry op.mat.a21 op.ks.1 op.u.2.1 h21
  have e22 := hmod_entry op.mat.a22 op.ks.2.1 op.u.2.1 h22
  have e23 := hmod_entry op.mat.a23 op.ks.2.2 op.u.2.1 h23
  have e31 := hmod_entry op.mat.a31 op.ks.1 op.u.2.2 h31
  have e32 := hmod_entry op.mat.a32 op.ks.2.1 op.u.2.2 h32
  have e33 := hmod_entry op.mat.a33 op.ks.2.2 op.u.2.2 h33
  let tval : ℤ := (op.ks.1 : ℤ) * q0 + (op.ks.2.1 : ℤ) * q1 + (op.ks.2.2 : ℤ) * q2
  have hrow_mod : ∀ (r0 r1 r2 : ℤ) (ui : ℕ),
      r0 % p = ((op.ks.1 : ℤ) * ui) % p →
      r1 % p = ((op.ks.2.1 : ℤ) * ui) % p →
      r2 % p = ((op.ks.2.2 : ℤ) * ui) % p →
      (r0 * q0 + r1 * q1 + r2 * q2) % (p : ℤ) = (tval * ui) % (p : ℤ) := by
    intro r0 r1 r2 ui a0 a1 a2
    calc (r0 * q0 + r1 * q1 + r2 * q2) % (p : ℤ)
        = ((r0 % p) * q0 + (r1 % p) * q1 + (r2 % p) * q2) % p := by
            simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
      _ = ((((op.ks.1 : ℤ) * ui) % p) * q0 + (((op.ks.2.1 : ℤ) * ui) % p) * q1 + (((op.ks.2.2 : ℤ) * ui) % p) * q2) % p := by
            rw [a0, a1, a2]
      _ = (tval * ui) % p := by
            calc _ = (((op.ks.1 : ℤ) * ui) * q0 + ((op.ks.2.1 : ℤ) * ui) * q1 + ((op.ks.2.2 : ℤ) * ui) * q2) % p := by
                      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
                 _ = (tval * ui) % p := by congr 1; dsimp only [tval]; ring
  let cn := (c % (p : ℤ)).toNat
  let cinv : ℤ := (invModP p cn : ℤ)
  have hcn_z : (cn : ℤ) = c % (p : ℤ) := int_mod_toNat_cast hp_pos c
  have hcn_lt : cn < p := by have := Int.emod_lt_of_pos c (by omega : (0 : ℤ) < p); have := Int.emod_nonneg c (by omega : (p : ℤ) ≠ 0); omega
  have hcinv_c : (cinv * c) % (p : ℤ) = 1 := by
    have h1 : (cn * invModP p cn) % p = 1 := invModP_mul_mod hp (by rw [Nat.mod_eq_of_lt hcn_lt]; omega)
    have hz : ((cn : ℤ) * cinv) % (p : ℤ) = 1 := by
      have hc : (((cn * invModP p cn) % p : ℕ) : ℤ) = 1 := by exact_mod_cast h1
      simpa [cinv, Nat.cast_mul, Int.natCast_emod] using hc
    rw [← hz, hcn_z, mul_comm cinv c, Int.mul_emod c cinv, Int.mul_emod (c % p) cinv, Int.emod_emod]
  have hcinv_ne : cinv % (p : ℤ) ≠ 0 := by
    intro h0; rw [Int.mul_emod, h0, zero_mul, Int.zero_emod] at hcinv_c; omega
  let k_z : ℤ := (cinv * tval) % (p : ℤ)
  let k : ℕ := k_z.toNat
  have hk_lt : k < p := by
    have := Int.emod_lt_of_pos (cinv * tval) (by omega : (0 : ℤ) < p)
    have := Int.emod_nonneg (cinv * tval) (by omega : (p : ℤ) ≠ 0); omega
  have hk_z : (k : ℤ) = k_z := int_mod_toNat_cast hp_pos (cinv * tval)
  have hscale_coord : ∀ (wj psj : ℤ) (r0 r1 r2 : ℤ) (ui : ℕ),
      wj = c * psj + (r0 * q0 + r1 * q1 + r2 * q2) →
      r0 % p = ((op.ks.1 : ℤ) * ui) % p →
      r1 % p = ((op.ks.2.1 : ℤ) * ui) % p →
      r2 % p = ((op.ks.2.2 : ℤ) * ui) % p →
      (cinv * wj) % (p : ℤ) = (((psj % (p : ℤ)).toNat + k * ui : ℕ) : ℤ) % (p : ℤ) := by
    intro wj psj r0 r1 r2 ui hwj a0 a1 a2
    have hrm := hrow_mod r0 r1 r2 ui a0 a1 a2
    have hpj : ((psj % (p : ℤ)).toNat : ℤ) = psj % (p : ℤ) := int_mod_toNat_cast hp_pos psj
    rw [hwj, mul_add]
    calc (cinv * (c * psj) + cinv * (r0 * q0 + r1 * q1 + r2 * q2)) % (p : ℤ)
        = (((cinv * c) % p) * psj + cinv * ((r0 * q0 + r1 * q1 + r2 * q2) % p)) % p := by
            simp only [Int.add_emod, Int.mul_emod, Int.emod_emod, ← mul_assoc]
      _ = (1 * psj + cinv * ((tval * ui) % p)) % p := by rw [hcinv_c, hrm]
      _ = (((psj % (p : ℤ)).toNat + k * ui : ℕ) : ℤ) % p := by
            push_cast; rw [hpj, hk_z]; dsimp only [k_z]; rw [one_mul]
            calc (psj + cinv * ((tval * (ui : ℤ)) % (p : ℤ))) % (p : ℤ)
                = (psj + cinv * (tval * (ui : ℤ))) % (p : ℤ) := by
                    rw [Int.add_emod, Int.mul_emod cinv ((tval * (ui : ℤ)) % (p : ℤ)), Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
              _ = (psj + (cinv * tval) * (ui : ℤ)) % (p : ℤ) := by congr 1; ring
              _ = (psj % (p : ℤ) + ((cinv * tval) % (p : ℤ)) * (ui : ℤ)) % (p : ℤ) := by
                    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  have heq_proj : canonProjIntP p w =
      canonProjNatP p ((ps0 % (p : ℤ)).toNat + k * op.u.1)
                      ((ps1 % (p : ℤ)).toNat + k * op.u.2.1)
                      ((ps2 % (p : ℤ)).toNat + k * op.u.2.2) := by
    rw [← canonProjIntP_scale hp hcinv_ne w]
    have h1 := hscale_coord w.1 ps0 op.mat.a11 op.mat.a12 op.mat.a13 op.u.1 hw1' e11 e12 e13
    have h2 := hscale_coord w.2.1 ps1 op.mat.a21 op.mat.a22 op.mat.a23 op.u.2.1 hw2' e21 e22 e23
    have h3 := hscale_coord w.2.2 ps2 op.mat.a31 op.mat.a32 op.mat.a33 op.u.2.2 hw3' e31 e32 e33
    unfold canonProjIntP
    have ht : ∀ (a : ℤ) (b : ℕ), a % (p : ℤ) = (b : ℤ) % (p : ℤ) → (a % (p : ℤ)).toNat = b % p := by
      intro a b hab
      have h1' := int_mod_toNat_cast hp_pos a
      have h2' : ((b % p : ℕ) : ℤ) = (b : ℤ) % (p : ℤ) := by push_cast; rfl
      exact_mod_cast (h1'.trans (hab.trans h2'.symm))
    rw [ht _ _ h1, ht _ _ h2, ht _ _ h3]
    simp only [canonProjNatP, Nat.mod_mod]
  rw [heq_proj]
  unfold tangentLinePtsP
  refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩

/-! ### Section 3: Fast `O(p^2)` Canonical Projective Completeness & State Lookup -/

def validResQ (p q : ℕ) : Bool :=
  let r := q % p
  match p with
  | 3 => r == 2
  | 5 => r == 1 || r == 4
  | 7 => r == 3 || r == 5 || r == 6
  | 13 => r == 1 || r == 3 || r == 4 || r == 9 || r == 10 || r == 12
  | 29 => r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 || r == 13 ||
          r == 16 || r == 20 || r == 22 || r == 23 || r == 24 || r == 25 || r == 28
  | 37 => r == 1 || r == 3 || r == 4 || r == 7 || r == 9 || r == 10 || r == 11 || r == 12 || r == 16 ||
          r == 21 || r == 25 || r == 26 || r == 27 || r == 28 || r == 30 || r == 33 || r == 34 || r == 36
  | 41 => r == 1 || r == 2 || r == 4 || r == 5 || r == 8 || r == 9 || r == 10 || r == 16 || r == 18 || r == 20 ||
          r == 21 || r == 23 || r == 25 || r == 31 || r == 32 || r == 33 || r == 36 || r == 37 || r == 39 || r == 40
  | _ => false

def validSphereResP (p a b c : ℕ) : Bool :=
  validResQ p (a * a + b * b + c * c)

private lemma validResQ_scale_ok :
    [3, 5, 7, 13, 29, 37, 41].all (fun p =>
      (List.range p).all (fun c =>
        Nat.beq c 0 || (List.range p).all (fun q =>
          validResQ p q == validResQ p (c * c * q)))) = true := by decide +kernel

private lemma validResQ_zero_false {p : ℕ} (hp : isExtSplitPrime p = true) :
    validResQ p 0 = false := by
  simp only [isExtSplitPrime, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide

private lemma validResQ_mod (p q : ℕ) : validResQ p q = validResQ p (q % p) := by
  match p with
  | 3 | 5 | 7 | 13 | 29 | 37 | 41 => simp [validResQ]
  | 0 | 1 | 2 | 4 | 6 | 8 | 9 | 10 | 11 | 12
  | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28
  | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 38 | 39 | 40 | _ + 42 => rfl

private lemma validResQ_scale {p : ℕ} (hp : isExtSplitPrime p = true) {c : ℕ} (hc : c % p ≠ 0) (q : ℕ) :
    validResQ p (c * c * q) = validResQ p q := by
  have hp_mem : p ∈ [3, 5, 7, 13, 29, 37, 41] := by
    simp only [isExtSplitPrime, Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> simp
  have hp_pos := invModP_pos hp
  have hc_lt : c % p < p := Nat.mod_lt c hp_pos
  have hq_lt : q % p < p := Nat.mod_lt q hp_pos
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp validResQ_scale_ok p hp_mem) (c % p) (List.mem_range.mpr hc_lt)
  simp only [Bool.or_eq_true, Nat.beq_eq] at hrow
  rcases hrow with h0 | hall
  · exact absurd h0 hc
  · have hq := List.all_eq_true.mp hall (q % p) (List.mem_range.mpr hq_lt)
    rw [beq_iff_eq] at hq
    rw [validResQ_mod p (c * c * q), validResQ_mod p q]
    have hmul : (c * c * q) % p = ((c % p) * (c % p) * (q % p)) % p := by
      simp only [Nat.mul_mod, Nat.mod_mod]
    rw [hmul, ← validResQ_mod p ((c % p) * (c % p) * (q % p))]
    exact hq.symm

def canonProjList (p : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range p).flatMap (fun b => (List.range p).map (fun c => (1, b, c))) ++
  (List.range p).map (fun c => (0, 1, c)) ++
  [(0, 0, 1)]

lemma canonProjNatP_mem_list {p a b c : ℕ} (hp : isExtSplitPrime p = true)
    (hne : ¬ (a % p = 0 ∧ b % p = 0 ∧ c % p = 0)) :
    canonProjNatP p a b c ∈ canonProjList p := by
  have hp_pos := invModP_pos hp
  unfold canonProjNatP canonProjList
  by_cases hx : a % p = 0
  · simp only [hx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hy : b % p = 0
    · simp only [hy, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hz : c % p ≠ 0 := fun hz0 => hne ⟨hx, hy, hz0⟩
      simp [hz]
    · simp only [hy, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, List.mem_append]
      left; right
      exact List.mem_map.mpr ⟨(c % p * invModP p (b % p)) % p, List.mem_range.mpr (Nat.mod_lt _ hp_pos), rfl⟩
  · simp only [hx, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, List.mem_append]
    left; left
    refine List.mem_flatMap.mpr ⟨(b % p * invModP p (a % p)) % p, List.mem_range.mpr (Nat.mod_lt _ hp_pos), ?_⟩
    exact List.mem_map.mpr ⟨(c % p * invModP p (a % p)) % p, List.mem_range.mpr (Nat.mod_lt _ hp_pos), rfl⟩

lemma validSphereResP_canon {p a b c : ℕ} (hp : isExtSplitPrime p = true)
    (hres : validSphereResP p a b c = true) :
    let s := canonProjNatP p a b c
    validSphereResP p s.1 s.2.1 s.2.2 = true ∧ s ≠ (0, 0, 0) := by
  have hsq_mod : (a * a + b * b + c * c) % p =
      ((a % p) * (a % p) + (b % p) * (b % p) + (c % p) * (c % p)) % p :=
    ((Nat.ModEq.add ((Nat.ModEq.mul (Nat.mod_modEq a p) (Nat.mod_modEq a p)))
                     ((Nat.ModEq.mul (Nat.mod_modEq b p) (Nat.mod_modEq b p)))).add
      ((Nat.ModEq.mul (Nat.mod_modEq c p) (Nat.mod_modEq c p)))).symm
  have hne_abc : ¬ (a % p = 0 ∧ b % p = 0 ∧ c % p = 0) := by
    rintro ⟨ha, hb, hc⟩
    have hm : (a * a + b * b + c * c) % p = 0 := by rw [hsq_mod, ha, hb, hc]; simp
    unfold validSphereResP at hres
    rw [validResQ_mod, hm, validResQ_zero_false hp] at hres
    exact Bool.false_ne_true hres
  have hp_pos := invModP_pos hp
  unfold canonProjNatP
  by_cases hx : a % p = 0
  · simp only [hx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hy : b % p = 0
    · simp only [hy, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hz : c % p ≠ 0 := fun hz0 => hne_abc ⟨hx, hy, hz0⟩
      simp only [hz, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      refine ⟨?_, by decide⟩
      have hsc : validResQ p ((c % p) * (c % p) * (0 * 0 + 0 * 0 + 1 * 1)) = validResQ p (0 * 0 + 0 * 0 + 1 * 1) :=
        validResQ_scale hp (by rwa [Nat.mod_mod]) _
      unfold validSphereResP at hres ⊢
      rw [← hsc, validResQ_mod p ((c % p) * (c % p) * _)]
      rw [validResQ_mod p (a * a + b * b + c * c), hsq_mod, hx, hy] at hres
      simpa using hres
    · simp only [hy, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      refine ⟨?_, by simp⟩
      have hi : (b % p * invModP p (b % p)) % p = 1 := invModP_mul_mod hp (by rwa [Nat.mod_mod])
      set cb := (c % p * invModP p (b % p)) % p
      have hcb : Nat.ModEq p (b % p * cb) (c % p) := by
        have h1 : Nat.ModEq p (b % p * cb) (b % p * (c % p * invModP p (b % p))) := Nat.ModEq.mul_left _ (Nat.mod_modEq _ p)
        have h2 : b % p * (c % p * invModP p (b % p)) = c % p * (b % p * invModP p (b % p)) := by ring
        have h3 : Nat.ModEq p (c % p * (b % p * invModP p (b % p))) (c % p * 1) :=
          Nat.ModEq.mul_left _ (show (b % p * invModP p (b % p)) % p = 1 % p by
            rw [hi, Nat.mod_eq_of_lt (isExtSplitPrime_prime hp).one_lt])
        exact h1.trans (by rw [h2]; simpa using h3)
      have hsc := validResQ_scale hp (c := b % p) (by rwa [Nat.mod_mod]) (0 * 0 + 1 * 1 + cb * cb)
      unfold validSphereResP at hres ⊢
      rw [← hsc, validResQ_mod p ((b % p) * (b % p) * _)]
      rw [validResQ_mod p (a * a + b * b + c * c), hsq_mod, hx] at hres
      have heq_m : (b % p * (b % p) * (0 * 0 + 1 * 1 + cb * cb)) % p =
                   (0 * 0 + b % p * (b % p) + c % p * (c % p)) % p := by
        have hme : Nat.ModEq p (b % p * cb * (b % p * cb)) (c % p * (c % p)) := Nat.ModEq.mul hcb hcb
        have hring : b % p * (b % p) * (0 * 0 + 1 * 1 + cb * cb) = b % p * (b % p) + b % p * cb * (b % p * cb) := by ring
        rw [hring]
        have hadd : Nat.ModEq p (b % p * (b % p) + b % p * cb * (b % p * cb)) (b % p * (b % p) + c % p * (c % p)) :=
          Nat.ModEq.add_left _ hme
        simpa [Nat.ModEq] using hadd
      rw [heq_m]; exact hres
  · simp only [hx, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
    refine ⟨?_, by simp⟩
    have hi : (a % p * invModP p (a % p)) % p = 1 := invModP_mul_mod hp (by rwa [Nat.mod_mod])
    have hstep : ∀ z : ℕ, Nat.ModEq p (a % p * ((z % p * invModP p (a % p)) % p)) (z % p) := by
      intro z
      have h1 : Nat.ModEq p (a % p * ((z % p * invModP p (a % p)) % p)) (a % p * (z % p * invModP p (a % p))) :=
        Nat.ModEq.mul_left _ (Nat.mod_modEq _ p)
      have h2 : a % p * (z % p * invModP p (a % p)) = z % p * (a % p * invModP p (a % p)) := by ring
      have h3 : Nat.ModEq p (z % p * (a % p * invModP p (a % p))) (z % p * 1) :=
        Nat.ModEq.mul_left _ (show (a % p * invModP p (a % p)) % p = 1 % p by
          rw [hi, Nat.mod_eq_of_lt (isExtSplitPrime_prime hp).one_lt])
      exact h1.trans (by rw [h2]; simpa using h3)
    set ba := (b % p * invModP p (a % p)) % p
    set ca := (c % p * invModP p (a % p)) % p
    have hsc := validResQ_scale hp (c := a % p) (by rwa [Nat.mod_mod]) (1 * 1 + ba * ba + ca * ca)
    unfold validSphereResP at hres ⊢
    rw [← hsc, validResQ_mod p ((a % p) * (a % p) * _)]
    rw [validResQ_mod p (a * a + b * b + c * c), hsq_mod] at hres
    have heq_m : (a % p * (a % p) * (1 * 1 + ba * ba + ca * ca)) % p =
                 (a % p * (a % p) + b % p * (b % p) + c % p * (c % p)) % p := by
      have hba : Nat.ModEq p (a % p * ba * (a % p * ba)) (b % p * (b % p)) := Nat.ModEq.mul (hstep b) (hstep b)
      have hca : Nat.ModEq p (a % p * ca * (a % p * ca)) (c % p * (c % p)) := Nat.ModEq.mul (hstep c) (hstep c)
      have hring : a % p * (a % p) * (1 * 1 + ba * ba + ca * ca) =
          a % p * (a % p) + a % p * ba * (a % p * ba) + a % p * ca * (a % p * ca) := by ring
      rw [hring]
      exact (Nat.ModEq.add (Nat.ModEq.add_left _ hba) hca)
    rw [heq_m]; exact hres

def sortedCovers (sts : List StateData) (req : List (ℕ × ℕ × ℕ)) : Bool :=
  match sts, req with
  | _, [] => true
  | [], _ :: _ => false
  | st :: ss, r :: rs =>
      if st.sigma == r then sortedCovers ss rs else sortedCovers ss (r :: rs)

private lemma sortedCovers_sound : ∀ (sts : List StateData) (req : List (ℕ × ℕ × ℕ)),
    sortedCovers sts req = true →
    ∀ r ∈ req, ∃ st ∈ sts, st.sigma = r := by
  intro sts
  induction sts with
  | nil =>
    intro req h r hr
    cases req with
    | nil => cases hr
    | cons _ _ => simp [sortedCovers] at h
  | cons hd tl ih =>
    intro req h r hr
    cases req with
    | nil => cases hr
    | cons rq rqs =>
      unfold sortedCovers at h
      by_cases heq : (hd.sigma == rq) = true
      · simp only [heq, ↓reduceIte] at h
        rw [beq_iff_eq] at heq
        rcases List.mem_cons.mp hr with rfl | hrt
        · exact ⟨hd, by simp, heq⟩
        · obtain ⟨st, hst, hsig⟩ := ih rqs h r hrt
          exact ⟨st, by simp [hst], hsig⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨st, hst, hsig⟩ := ih (rq :: rqs) h r hr
        exact ⟨st, by simp [hst], hsig⟩

def checkStatesCompleteFast (p : ℕ) (sts : List StateData) : Bool :=
  sortedCovers sts ((canonProjList p).filter fun t => validSphereResP p t.1 t.2.1 t.2.2)

def findStateIdxList (sts : List StateData) (sig : ℕ × ℕ × ℕ) : ℕ :=
  sts.findIdx fun st => st.sigma == sig

private lemma findIdx_sat' {α : Type} (l : List α) (p : α → Bool) (h : ∃ x ∈ l, p x = true) :
    ∃ (hlt : l.findIdx p < l.length), p (l[l.findIdx p]) = true := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : p a = true
    · exact ⟨by simp [List.findIdx_cons, ha], by simp [List.findIdx_cons, ha]⟩
    · have ht : ∃ x ∈ t, p x = true := by
        rcases h with ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact absurd hpx ha
        · exact ⟨x, hxt, hpx⟩
      obtain ⟨hlt, hsat⟩ := ih ht
      exact ⟨by simp [List.findIdx_cons, ha]; omega, by simpa [List.findIdx_cons, ha] using hsat⟩

lemma findStateIdxList_sound {p : ℕ} {sts : List StateData} (hp : isExtSplitPrime p = true)
    (hcomp : checkStatesCompleteFast p sts = true) (v : ℤ × ℤ × ℤ)
    (hres : validSphereResP p (v.1 % p).toNat (v.2.1 % p).toNat (v.2.2 % p).toNat = true) :
    findStateIdxList sts (canonProjIntP p v) < sts.length ∧
    canonProjIntP p v = (sts.getD (findStateIdxList sts (canonProjIntP p v)) zeroStateData).sigma := by
  have hp_pos := invModP_pos hp
  have hlt : ∀ x : ℤ, (x % (p : ℤ)).toNat < p := fun x => by
    have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < p)
    have := Int.emod_nonneg x (by omega : (p : ℤ) ≠ 0); omega
  have hne_abc : ¬ ((v.1 % p).toNat % p = 0 ∧ (v.2.1 % p).toNat % p = 0 ∧ (v.2.2 % p).toNat % p = 0) := by
    rintro ⟨ha, hb, hc⟩
    rw [Nat.mod_eq_of_lt (hlt v.1)] at ha
    rw [Nat.mod_eq_of_lt (hlt v.2.1)] at hb
    rw [Nat.mod_eq_of_lt (hlt v.2.2)] at hc
    have hm : ((v.1 % p).toNat * (v.1 % p).toNat + (v.2.1 % p).toNat * (v.2.1 % p).toNat +
               (v.2.2 % p).toNat * (v.2.2 % p).toNat) % p = 0 := by
      simp [ha, hb, hc]
    unfold validSphereResP at hres
    rw [validResQ_mod, hm, validResQ_zero_false hp] at hres
    exact Bool.false_ne_true hres
  have hmem_l : canonProjIntP p v ∈ canonProjList p := canonProjNatP_mem_list hp hne_abc
  have hres_c := (validSphereResP_canon hp hres).1
  have hmem_f : canonProjIntP p v ∈ (canonProjList p).filter (fun t => validSphereResP p t.1 t.2.1 t.2.2) :=
    List.mem_filter.mpr ⟨hmem_l, hres_c⟩
  obtain ⟨st, hst_mem, hst_sig⟩ := sortedCovers_sound sts _ hcomp _ hmem_f
  have hex : ∃ x ∈ sts, (x.sigma == canonProjIntP p v) = true :=
    ⟨st, hst_mem, beq_iff_eq.mpr hst_sig⟩
  obtain ⟨hidx, hsat⟩ := findIdx_sat' sts (fun x => x.sigma == canonProjIntP p v) hex
  refine ⟨hidx, ?_⟩
  rw [beq_iff_eq] at hsat
  change canonProjIntP p v = (sts.getD (sts.findIdx fun x => x.sigma == canonProjIntP p v) zeroStateData).sigma
  rw [List.getD_eq_getElem _ _ hidx]
  exact hsat.symm

lemma canonProjIntP_ne_zero_of_res {p : ℕ} (hp : isExtSplitPrime p = true) (v : ℤ × ℤ × ℤ)
    (hres : validSphereResP p (v.1 % p).toNat (v.2.1 % p).toNat (v.2.2 % p).toNat = true) :
    canonProjIntP p v ≠ (0, 0, 0) :=
  (validSphereResP_canon hp hres).2

/-! ### Section 4: Parameterized Operator / State Validation & `jump_step_soundP` -/

def checkOpValid (p : ℕ) (op : OpData) : Bool :=
  op.mat.isOrthSimB' (p : ℤ) && opRank1Mod p op && checkOpCch op

def checkStateValid (p : ℕ) (ops : List OpData) (st : StateData) : Bool :=
  st.op0 < ops.length && st.op1 < ops.length &&
  decide (st.sigma ≠ (0, 0, 0)) &&
  opDivsSig p (ops.getD st.op0 zeroOpData) st.sigma &&
  opDivsSig p (ops.getD st.op1 zeroOpData) st.sigma &&
  (canonProjNatP p st.sigma.1 st.sigma.2.1 st.sigma.2.2 == st.sigma)

lemma op_cch_soundP {p : ℕ} {ops : List OpData} {i oi : ℕ}
    (hops : ops.all (checkOpValid p) = true)
    (hi : i < ops.length) (hoi : oi < 48) (v : ℤ × ℤ × ℤ)
    (hv : 1 ≤ v.1 ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hw : let w := matApply (o3zMat oi) (matApply (ops.getD i zeroOpData).mat v); 0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) :
    oi ∈ (ops.getD i zeroOpData).cch := by
  have hmem : ops.getD i zeroOpData ∈ ops := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hcch := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hops _ hmem)).2
  simp only [checkOpCch, Bool.and_eq_true] at hcch
  have hrow := List.all_eq_true.mp hcch.1 oi (List.mem_range.mpr hoi)
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Nat.beq_eq] at hrow
  rcases hrow with hin | ⟨⟨o, terms⟩, hrmem, hoeq⟩
  · exact hin
  · exfalso
    have ho_eq : o = oi := hoeq
    rw [ho_eq] at hrmem
    have hfk := List.all_eq_true.mp hcch.2 (oi, terms) hrmem
    have hforms : ∀ f ∈ tWalls ++ smWalls (o3zMat oi) (ops.getD i zeroOpData).mat, 0 ≤ dot3 f v := by
      intro f hf
      rcases List.mem_append.mp hf with h1 | h2
      · exact tWalls_nonneg v hv.2 f h1
      · exact smWalls_nonneg (o3zMat oi) (ops.getD i zeroOpData).mat v hw f h2
    exact farkas_impossible _ terms v hv.1 (by omega) hv.2.1 hforms hfk

lemma op_divs_of_stateP {p : ℕ} {ops : List OpData} {sts : List StateData} {sIdx : ℕ}
    (hp : isExtSplitPrime p = true)
    (hsts : sts.all (checkStateValid p ops) = true)
    (hs : sIdx < sts.length) (v : ℤ × ℤ × ℤ)
    (hcp : canonProjIntP p v = (sts.getD sIdx zeroStateData).sigma) :
    let st := sts.getD sIdx zeroStateData
    (st.op0 < ops.length ∧
      (p : ℤ) ∣ (ops.getD st.op0 zeroOpData).mat.s st.sigma.1 st.sigma.2.1 st.sigma.2.2 ∧
      (p : ℤ) ∣ (ops.getD st.op0 zeroOpData).mat.t st.sigma.1 st.sigma.2.1 st.sigma.2.2 ∧
      (p : ℤ) ∣ (ops.getD st.op0 zeroOpData).mat.u st.sigma.1 st.sigma.2.1 st.sigma.2.2 ∧
      (p : ℤ) ∣ (ops.getD st.op0 zeroOpData).mat.s v.1 v.2.1 v.2.2 ∧
      (p : ℤ) ∣ (ops.getD st.op0 zeroOpData).mat.t v.1 v.2.1 v.2.2 ∧
      (p : ℤ) ∣ (ops.getD st.op0 zeroOpData).mat.u v.1 v.2.1 v.2.2) ∧
    (st.op1 < ops.length ∧
      (p : ℤ) ∣ (ops.getD st.op1 zeroOpData).mat.s st.sigma.1 st.sigma.2.1 st.sigma.2.2 ∧
      (p : ℤ) ∣ (ops.getD st.op1 zeroOpData).mat.t st.sigma.1 st.sigma.2.1 st.sigma.2.2 ∧
      (p : ℤ) ∣ (ops.getD st.op1 zeroOpData).mat.u st.sigma.1 st.sigma.2.1 st.sigma.2.2 ∧
      (p : ℤ) ∣ (ops.getD st.op1 zeroOpData).mat.s v.1 v.2.1 v.2.2 ∧
      (p : ℤ) ∣ (ops.getD st.op1 zeroOpData).mat.t v.1 v.2.1 v.2.2 ∧
      (p : ℤ) ∣ (ops.getD st.op1 zeroOpData).mat.u v.1 v.2.1 v.2.2) := by
  have hmem : sts.getD sIdx zeroStateData ∈ sts := by
    rw [List.getD_eq_getElem _ _ hs]; exact List.getElem_mem hs
  have hrow := List.all_eq_true.mp hsts _ hmem
  simp only [checkStateValid, Bool.and_eq_true, decide_eq_true_eq, opDivsSig] at hrow
  rcases hrow with ⟨⟨⟨⟨⟨ho0, ho1⟩, hsne⟩, hd0⟩, hd1⟩, _⟩
  have hne : canonProjIntP p v ≠ (0, 0, 0) := by rw [hcp]; exact hsne
  obtain ⟨c, _, hx, hy, hz⟩ := canonProjIntP_exists_scale hp v hne
  rw [hcp] at hx hy hz
  have hdiv_row : ∀ (r0 r1 r2 : ℤ),
      (p : ℤ) ∣ r0 * (sts.getD sIdx zeroStateData).sigma.1 + r1 * (sts.getD sIdx zeroStateData).sigma.2.1 + r2 * (sts.getD sIdx zeroStateData).sigma.2.2 →
      (p : ℤ) ∣ r0 * v.1 + r1 * v.2.1 + r2 * v.2.2 := by
    intro r0 r1 r2 h0
    have hz0 := Int.emod_eq_zero_of_dvd h0
    refine Int.dvd_of_emod_eq_zero ?_
    calc (r0 * v.1 + r1 * v.2.1 + r2 * v.2.2) % (p : ℤ)
        = (r0 * (v.1 % p) + r1 * (v.2.1 % p) + r2 * (v.2.2 % p)) % p := by
            simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
      _ = (r0 * ((c * (sts.getD sIdx zeroStateData).sigma.1) % p) +
           r1 * ((c * (sts.getD sIdx zeroStateData).sigma.2.1) % p) +
           r2 * ((c * (sts.getD sIdx zeroStateData).sigma.2.2) % p)) % p := by rw [hx, hy, hz]
      _ = (c * (r0 * (sts.getD sIdx zeroStateData).sigma.1 + r1 * (sts.getD sIdx zeroStateData).sigma.2.1 + r2 * (sts.getD sIdx zeroStateData).sigma.2.2)) % p := by
            calc _ = (r0 * (c * (sts.getD sIdx zeroStateData).sigma.1) + r1 * (c * (sts.getD sIdx zeroStateData).sigma.2.1) + r2 * (c * (sts.getD sIdx zeroStateData).sigma.2.2)) % p := by
                      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
                 _ = _ := by congr 1; ring
      _ = (c * ((r0 * (sts.getD sIdx zeroStateData).sigma.1 + r1 * (sts.getD sIdx zeroStateData).sigma.2.1 + r2 * (sts.getD sIdx zeroStateData).sigma.2.2) % p)) % p := by
            symm; rw [Int.mul_emod c, Int.emod_emod, ← Int.mul_emod]
      _ = 0 := by rw [hz0, mul_zero, Int.zero_emod]
  have d0s := Int.dvd_of_emod_eq_zero hd0.1.1
  have d0t := Int.dvd_of_emod_eq_zero hd0.1.2
  have d0u := Int.dvd_of_emod_eq_zero hd0.2
  have d1s := Int.dvd_of_emod_eq_zero hd1.1.1
  have d1t := Int.dvd_of_emod_eq_zero hd1.1.2
  have d1u := Int.dvd_of_emod_eq_zero hd1.2
  exact ⟨⟨ho0, d0s, d0t, d0u, hdiv_row _ _ _ d0s, hdiv_row _ _ _ d0t, hdiv_row _ _ _ d0u⟩,
          ⟨ho1, d1s, d1t, d1u, hdiv_row _ _ _ d1s, hdiv_row _ _ _ d1t, hdiv_row _ _ _ d1u⟩⟩

theorem jump_step_soundP {p : ℕ} {ops : List OpData} {sts : List StateData} {opIdx sIdx : ℕ}
    (hp : isExtSplitPrime p = true)
    (hops : ops.all (checkOpValid p) = true)
    (hsts : sts.all (checkStateValid p ops) = true)
    (hsidx : sIdx < sts.length)
    (hop_mem : ((sts.getD sIdx zeroStateData).op0 == opIdx || (sts.getD sIdx zeroStateData).op1 == opIdx) = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hndvd : ¬ (p : ℤ) ∣ 2 * (6 * (n : ℤ) + 1))
    (hsig : canonProjIntP p v = (sts.getD sIdx zeroStateData).sigma) :
    ∃ (oi : ℕ) (w' : ℤ × ℤ × ℤ),
      oi < 48 ∧ oi ∈ (ops.getD opIdx zeroOpData).cch ∧
      (0 ≤ w'.2.2 ∧ w'.2.2 ≤ w'.2.1 ∧ w'.2.1 ≤ w'.1) ∧
      (let mw := matApply (o3zMat oi) (matApply (ops.getD opIdx zeroOpData).mat v); 0 ≤ mw.2.2 ∧ mw.2.2 ≤ mw.2.1 ∧ mw.2.1 ≤ mw.1) ∧
      w'.1 ^ 2 + w'.2.1 ^ 2 + w'.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) ∧
      (∀ (q : ℕ), isExtSplitPrime q = true → q ≠ p → canonProjIntP q v ≠ (0, 0, 0) →
        let sq := canonProjIntP q v
        canonProjIntP q w' = canonProjIntP q (matApply (matMul (o3zMat oi) (ops.getD opIdx zeroOpData).mat) ((sq.1 : ℤ), (sq.2.1 : ℤ), (sq.2.2 : ℤ)))) ∧
      (∃ τ ∈ tangentLinePtsP p (ops.getD opIdx zeroOpData) (sts.getD sIdx zeroStateData).sigma,
        τ ≠ (0, 0, 0) ∧
        canonProjIntP p w' = canonProjIntP p (matApply (o3zMat oi) ((τ.1 : ℤ), (τ.2.1 : ℤ), (τ.2.2 : ℤ)))) := by
  have hp_prime := isExtSplitPrime_prime hp
  have hp_pos_nat := hp_prime.pos
  have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
  have hst_mem : sts.getD sIdx zeroStateData ∈ sts := by
    rw [List.getD_eq_getElem _ _ hsidx]; exact List.getElem_mem hsidx
  have hsne : (sts.getD sIdx zeroStateData).sigma ≠ (0, 0, 0) := by
    have hrow := List.all_eq_true.mp hsts _ hst_mem
    simp only [checkStateValid, Bool.and_eq_true, decide_eq_true_eq] at hrow
    exact hrow.1.1.1.2
  have hdivs := op_divs_of_stateP hp hsts hsidx v hsig
  simp only [Bool.or_eq_true, beq_iff_eq] at hop_mem
  have hpack : opIdx < ops.length ∧
      (p : ℤ) ∣ (ops.getD opIdx zeroOpData).mat.s (sts.getD sIdx zeroStateData).sigma.1 (sts.getD sIdx zeroStateData).sigma.2.1 (sts.getD sIdx zeroStateData).sigma.2.2 ∧
      (p : ℤ) ∣ (ops.getD opIdx zeroOpData).mat.t (sts.getD sIdx zeroStateData).sigma.1 (sts.getD sIdx zeroStateData).sigma.2.1 (sts.getD sIdx zeroStateData).sigma.2.2 ∧
      (p : ℤ) ∣ (ops.getD opIdx zeroOpData).mat.u (sts.getD sIdx zeroStateData).sigma.1 (sts.getD sIdx zeroStateData).sigma.2.1 (sts.getD sIdx zeroStateData).sigma.2.2 ∧
      (p : ℤ) ∣ (ops.getD opIdx zeroOpData).mat.s v.1 v.2.1 v.2.2 ∧
      (p : ℤ) ∣ (ops.getD opIdx zeroOpData).mat.t v.1 v.2.1 v.2.2 ∧
      (p : ℤ) ∣ (ops.getD opIdx zeroOpData).mat.u v.1 v.2.1 v.2.2 := by
    rcases hop_mem with h | h
    · rw [← h]; exact hdivs.1
    · rw [← h]; exact hdivs.2
  rcases hpack with ⟨hi, ds0, ds1, ds2, dv0, dv1, dv2⟩
  have hop_mem_l : ops.getD opIdx zeroOpData ∈ ops := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hop_chk := List.all_eq_true.mp hops _ hop_mem_l
  simp only [checkOpValid, Bool.and_eq_true] at hop_chk
  have horth := isOrthSim_of_B _ (p : ℤ) hop_chk.1.1
  have hrank := hop_chk.1.2
  have hv1_pos : 1 ≤ v.1 := by
    by_contra hle; have hv0 : v.1 = 0 := by omega
    have ht0 : v.2.1 = 0 := by omega
    have hu0 : v.2.2 = 0 := by omega
    rw [hv0, ht0, hu0] at hsph; omega
  obtain ⟨w1, hw1⟩ := dv0; obtain ⟨w2, hw2⟩ := dv1; obtain ⟨w3, hw3⟩ := dv2
  let w : ℤ × ℤ × ℤ := (w1, w2, w3)
  have hsph_w : w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) :=
    (scaled_div_normSq (ops.getD opIdx zeroOpData).mat (p : ℤ) (ne_of_gt hp_pos) v w horth hw1.symm hw2.symm hw3.symm).trans hsph
  obtain ⟨oi, hoi, hwo⟩ := exists_weyl_o3z w
  let w' := matApply (o3zMat oi) w
  have hw'_sph : w'.1 ^ 2 + w'.2.1 ^ 2 + w'.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) := hwo.2.2.2.trans hsph_w
  have hscale_apply : matApply (o3zMat oi) (matApply (ops.getD opIdx zeroOpData).mat v) =
      ((p : ℤ) * w'.1, (p : ℤ) * w'.2.1, (p : ℤ) * w'.2.2) := by
    have heq : matApply (ops.getD opIdx zeroOpData).mat v = ((p : ℤ) * w.1, (p : ℤ) * w.2.1, (p : ℤ) * w.2.2) :=
      Prod.ext hw1 (Prod.ext hw2 hw3)
    rw [heq]; dsimp only [w', matApply, IntMat3.s, IntMat3.t, IntMat3.u]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hmw : let mw := matApply (o3zMat oi) (matApply (ops.getD opIdx zeroOpData).mat v); 0 ≤ mw.2.2 ∧ mw.2.2 ≤ mw.2.1 ∧ mw.2.1 ≤ mw.1 := by
    change 0 ≤ (matApply (o3zMat oi) (matApply (ops.getD opIdx zeroOpData).mat v)).2.2 ∧ _
    rw [hscale_apply]; exact ⟨by nlinarith [hwo.1], by nlinarith [hwo.2.1], by nlinarith [hwo.2.2.1]⟩
  have hcch := op_cch_soundP hops hi hoi v ⟨hv1_pos, hweyl⟩ hmw
  refine ⟨oi, w', hoi, hcch, ⟨hwo.1, hwo.2.1, hwo.2.2.1⟩, hmw, hw'_sph, ?_, ?_⟩
  · intro q hq hne hqnz
    have hq_prime := isExtSplitPrime_prime hq
    have hp_mod_q : (p : ℤ) % (q : ℤ) ≠ 0 := by
      intro h0
      have hdvd : q ∣ p := Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_of_emod_eq_zero h0)
      rcases hp_prime.eq_one_or_self_of_dvd q hdvd with rfl | heq
      · exact hq_prime.ne_one rfl
      · exact hne heq
    have h1 : canonProjIntP q w' = canonProjIntP q (matApply (matMul (o3zMat oi) (ops.getD opIdx zeroOpData).mat) v) := by
      rw [matApply_mul, hscale_apply, canonProjIntP_scale hq hp_mod_q]
    rw [h1]; exact canonProjIntP_apply_mat hq _ v hqnz
  · have htl := tangent_line_soundP hp (ops.getD opIdx zeroOpData) (sts.getD sIdx zeroStateData).sigma v w
      hrank ⟨ds0, ds1, ds2⟩ hsig hsne hw1.symm hw2.symm hw3.symm
    have hwnz : canonProjIntP p w ≠ (0, 0, 0) := by
      intro h0
      have hlt : ∀ x : ℤ, (x % (p : ℤ)).toNat < p := fun x => by
        have := Int.emod_lt_of_pos x hp_pos; have := Int.emod_nonneg x (ne_of_gt hp_pos); omega
      have hcn : canonProjNatP p (w.1 % p).toNat (w.2.1 % p).toNat (w.2.2 % p).toNat = (0, 0, 0) := h0
      unfold canonProjNatP at hcn
      have hx0 : (w.1 % p).toNat = 0 := by by_contra hx; simp [hx, Nat.mod_eq_of_lt (hlt w.1)] at hcn
      have hy0 : (w.2.1 % p).toNat = 0 := by by_contra hy; simp [hx0, hy, Nat.mod_eq_of_lt (hlt w.2.1)] at hcn
      have hz0 : (w.2.2 % p).toNat = 0 := by by_contra hz; simp [hx0, hy0, hz, Nat.mod_eq_of_lt (hlt w.2.2)] at hcn
      have := int_mod_toNat_cast hp_pos_nat w.1
      have := int_mod_toNat_cast hp_pos_nat w.2.1
      have := int_mod_toNat_cast hp_pos_nat w.2.2
      obtain ⟨a1, ha1⟩ := Int.dvd_of_emod_eq_zero (show w.1 % p = 0 by omega)
      obtain ⟨a2, ha2⟩ := Int.dvd_of_emod_eq_zero (show w.2.1 % p = 0 by omega)
      obtain ⟨a3, ha3⟩ := Int.dvd_of_emod_eq_zero (show w.2.2 % p = 0 by omega)
      exact hndvd (by rw [← hsph_w, ha1, ha2, ha3]; exact ⟨(p : ℤ) * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2), by ring⟩)
    exact ⟨canonProjIntP p w, htl, hwnz, canonProjIntP_apply_mat hp (o3zMat oi) w hwnz⟩

lemma ops3_validP : ops3List.all (checkOpValid 3) = true := ops3_valid
lemma ops5_validP : ops5List.all (checkOpValid 5) = true := ops5_valid
lemma ops13_validP : ops13List.all (checkOpValid 13) = true := ops13_valid
lemma states3_validP : states3List.all (checkStateValid 3 ops3List) = true := states3_valid
lemma states5_validP : states5List.all (checkStateValid 5 ops5List) = true := states5_valid
lemma states13_validP : states13List.all (checkStateValid 13 ops13List) = true := states13_valid
lemma states3_completeFast : checkStatesCompleteFast 3 states3List = true := by decide +kernel
lemma states5_completeFast : checkStatesCompleteFast 5 states5List = true := by decide +kernel
lemma states13_completeFast : checkStatesCompleteFast 13 states13List = true := by decide +kernel
lemma len3_eq : states3List.length = 6 := by decide +kernel
lemma len5_eq : states5List.length = 15 := by decide +kernel
lemma len13_eq : states13List.length = 91 := by decide +kernel
lemma ops3_len : ops3List.length = 4 := by decide +kernel
lemma ops5_len : ops5List.length = 6 := by decide +kernel
lemma ops13_len : ops13List.length = 14 := by decide +kernel

lemma op_isOrthSimP {p : ℕ} {ops : List OpData} {i : ℕ}
    (hops : ops.all (checkOpValid p) = true) (hi : i < ops.length) :
    (ops.getD i zeroOpData).mat.isOrthSim (p : ℤ) := by
  have hmem : ops.getD i zeroOpData ∈ ops := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hchk := List.all_eq_true.mp hops _ hmem
  simp only [checkOpValid, Bool.and_eq_true] at hchk
  exact isOrthSim_of_B _ (p : ℤ) hchk.1.1

/-! ### Section 5: `{5, 13}` Coupled Operators & `W₄` Lazy Mod-12/Mod-36 Soundness -/

def invMod12_513 (d : ℕ) : ℤ :=
  match d with | 1 => 1 | 5 => 5 | 13 => 1 | 65 => 5 | _ => 0

def invMod36_513 (d : ℕ) : ℤ :=
  match d with | 1 => 1 | 5 => 29 | 13 => 25 | 65 => 5 | _ => 0

def toM12C513 (OM : IntMat3) (d : ℕ) : M12C :=
  let id := invMod12_513 d
  ⟨(((OM.a11 - OM.a21) * id) % 6).toNat,
   (((OM.a12 - OM.a22) * id) % 6).toNat,
   (((OM.a13 - OM.a23) * id) % 6).toNat,
   (((OM.a11 + OM.a21 - 2 * OM.a31) * id) % 12).toNat,
   (((OM.a12 + OM.a22 - 2 * OM.a32) * id) % 12).toNat,
   (((OM.a13 + OM.a23 - 2 * OM.a33) * id) % 12).toNat,
   (((OM.a11 + OM.a21 + OM.a31) * id) % 6).toNat,
   (((OM.a12 + OM.a22 + OM.a32) * id) % 6).toNat,
   (((OM.a13 + OM.a23 + OM.a33) * id) % 6).toNat⟩

def toM36C513 (OR3M : IntMat3) (d : ℕ) : M36C :=
  let id := invMod36_513 d
  ⟨((OR3M.a11 * id) % 36).toNat, ((OR3M.a12 * id) % 36).toNat, ((OR3M.a13 * id) % 36).toNat,
   ((OR3M.a21 * id) % 36).toNat, ((OR3M.a22 * id) % 36).toNat, ((OR3M.a23 * id) % 36).toNat,
   ((OR3M.a31 * id) % 36).toNat, ((OR3M.a32 * id) % 36).toNat, ((OR3M.a33 * id) % 36).toNat⟩

def coupledOps513 (s5 s13 : ℕ) : List (IntMat3 × ℕ) :=
  let st5 := states5List.getD s5 zeroStateData
  let st13 := states13List.getD s13 zeroStateData
  let base : List (IntMat3 × ℕ) :=
    [(idMat3, 1),
     ((ops5List.getD st5.op0 zeroOpData).mat, 5), ((ops5List.getD st5.op1 zeroOpData).mat, 5),
     ((ops13List.getD st13.op0 zeroOpData).mat, 13), ((ops13List.getD st13.op1 zeroOpData).mat, 13)]
  let extras := [st5.op0, st5.op1].flatMap fun i5 =>
    let A := (ops5List.getD i5 zeroOpData).mat
    let img := canonProjIntP 13 (matApply A ((st13.sigma.1 : ℤ), (st13.sigma.2.1 : ℤ), (st13.sigma.2.2 : ℤ)))
    let s13' := findStateIdxList states13List img
    let st13' := states13List.getD s13' zeroStateData
    [(matMul (ops13List.getD st13'.op0 zeroOpData).mat A, 65),
     (matMul (ops13List.getD st13'.op1 zeroOpData).mat A, 65)]
  base ++ extras

def checkCoupledMeta513Row (s5 : ℕ) : Bool :=
  let st5 := states5List.getD s5 zeroStateData
  (List.range 91).all fun s13 =>
    let st13 := states13List.getD s13 zeroStateData
    [st5.op0, st5.op1].all fun i5 =>
      let A := (ops5List.getD i5 zeroOpData).mat
      let img := canonProjIntP 13 (matApply A ((st13.sigma.1 : ℤ), (st13.sigma.2.1 : ℤ), (st13.sigma.2.2 : ℤ)))
      let s13' := findStateIdxList states13List img
      s13' < 91 && ((states13List.getD s13' zeroStateData).sigma == img)

private lemma coupledMeta513_b0 : ([0, 1, 2, 3, 4] : List ℕ).all checkCoupledMeta513Row = true := by decide +kernel
private lemma coupledMeta513_b1 : ([5, 6, 7, 8, 9] : List ℕ).all checkCoupledMeta513Row = true := by decide +kernel
private lemma coupledMeta513_b2 : ([10, 11, 12, 13, 14] : List ℕ).all checkCoupledMeta513Row = true := by decide +kernel

private lemma coupledMeta513_ok {s5 : ℕ} (hs5 : s5 < 15) : checkCoupledMeta513Row s5 = true := by
  have hmem : s5 ∈ ([0, 1, 2, 3, 4] : List ℕ) ∨ s5 ∈ ([5, 6, 7, 8, 9] : List ℕ) ∨ s5 ∈ ([10, 11, 12, 13, 14] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  rcases hmem with h | h | h
  · exact List.all_eq_true.mp coupledMeta513_b0 s5 h
  · exact List.all_eq_true.mp coupledMeta513_b1 s5 h
  · exact List.all_eq_true.mp coupledMeta513_b2 s5 h

private lemma comp_mul_div_65 (A B : IntMat3) (v : ℤ × ℤ × ℤ) (w1 w2 w3 : ℤ)
    (hA : A.isOrthSim 5) (hB : B.isOrthSim 13)
    (hw1 : A.s v.1 v.2.1 v.2.2 = 5 * w1)
    (hw2 : A.t v.1 v.2.1 v.2.2 = 5 * w2)
    (hw3 : A.u v.1 v.2.1 v.2.2 = 5 * w3)
    (d1 : (13 : ℤ) ∣ B.s w1 w2 w3)
    (d2 : (13 : ℤ) ∣ B.t w1 w2 w3)
    (d3 : (13 : ℤ) ∣ B.u w1 w2 w3) :
    (matMul B A).isOrthSim 65 ∧
    (65 : ℤ) ∣ (matMul B A).s v.1 v.2.1 v.2.2 ∧
    (65 : ℤ) ∣ (matMul B A).t v.1 v.2.1 v.2.2 ∧
    (65 : ℤ) ∣ (matMul B A).u v.1 v.2.1 v.2.2 := by
  have ho : (matMul B A).isOrthSim (13 * 5) := isOrthSim_mul B A 13 5 hB hA
  have heq_s : (matMul B A).s v.1 v.2.1 v.2.2 = 5 * B.s w1 w2 w3 := by
    simp only [matMul, IntMat3.s, IntMat3.t, IntMat3.u] at hw1 hw2 hw3 ⊢
    linear_combination B.a11 * hw1 + B.a12 * hw2 + B.a13 * hw3
  have heq_t : (matMul B A).t v.1 v.2.1 v.2.2 = 5 * B.t w1 w2 w3 := by
    simp only [matMul, IntMat3.s, IntMat3.t, IntMat3.u] at hw1 hw2 hw3 ⊢
    linear_combination B.a21 * hw1 + B.a22 * hw2 + B.a23 * hw3
  have heq_u : (matMul B A).u v.1 v.2.1 v.2.2 = 5 * B.u w1 w2 w3 := by
    simp only [matMul, IntMat3.s, IntMat3.t, IntMat3.u] at hw1 hw2 hw3 ⊢
    linear_combination B.a31 * hw1 + B.a32 * hw2 + B.a33 * hw3
  obtain ⟨k1, hk1⟩ := d1; obtain ⟨k2, hk2⟩ := d2; obtain ⟨k3, hk3⟩ := d3
  exact ⟨by simpa using ho, ⟨k1, by linarith⟩, ⟨k2, by linarith⟩, ⟨k3, by linarith⟩⟩

lemma coupledOps513_sound {s5 s13 : ℕ} (hs5 : s5 < 15) (hs13 : s13 < 91) (v : ℤ × ℤ × ℤ)
    (hv5 : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)
    (hv13 : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) :
    ∀ Md ∈ coupledOps513 s5 s13,
      Md.1.isOrthSim (Md.2 : ℤ) ∧
      (Md.2 = 1 ∨ Md.2 = 5 ∨ Md.2 = 13 ∨ Md.2 = 65) ∧
      (Md.2 : ℤ) ∣ Md.1.s v.1 v.2.1 v.2.2 ∧
      (Md.2 : ℤ) ∣ Md.1.t v.1 v.2.1 v.2.2 ∧
      (Md.2 : ℤ) ∣ Md.1.u v.1 v.2.1 v.2.2 := by
  have hs5' : s5 < states5List.length := len5_eq ▸ hs5
  have hs13' : s13 < states13List.length := len13_eq ▸ hs13
  have hd5 := op_divs_of_stateP (p := 5) (by decide) states5_validP hs5' v hv5
  have hd13 := op_divs_of_stateP (p := 13) (by decide) states13_validP hs13' v hv13
  intro Md hMd
  simp only [coupledOps513, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hMd
  rcases hMd with (rfl | rfl | rfl | rfl | rfl) | ⟨i5, hi5, hpair⟩
  · exact ⟨by simp [idMat3, IntMat3.isOrthSim], Or.inl rfl, by simp [idMat3, IntMat3.s], by simp [idMat3, IntMat3.t], by simp [idMat3, IntMat3.u]⟩
  · exact ⟨op_isOrthSimP ops5_validP hd5.1.1, Or.inr (Or.inl rfl), hd5.1.2.2.2.2.1, hd5.1.2.2.2.2.2.1, hd5.1.2.2.2.2.2.2⟩
  · exact ⟨op_isOrthSimP ops5_validP hd5.2.1, Or.inr (Or.inl rfl), hd5.2.2.2.2.2.1, hd5.2.2.2.2.2.2.1, hd5.2.2.2.2.2.2.2⟩
  · exact ⟨op_isOrthSimP ops13_validP hd13.1.1, Or.inr (Or.inr (Or.inl rfl)), hd13.1.2.2.2.2.1, hd13.1.2.2.2.2.2.1, hd13.1.2.2.2.2.2.2⟩
  · exact ⟨op_isOrthSimP ops13_validP hd13.2.1, Or.inr (Or.inr (Or.inl rfl)), hd13.2.2.2.2.2.1, hd13.2.2.2.2.2.2.1, hd13.2.2.2.2.2.2.2⟩
  · have hAdiv : i5 < ops5List.length ∧
        (5 : ℤ) ∣ (ops5List.getD i5 zeroOpData).mat.s v.1 v.2.1 v.2.2 ∧
        (5 : ℤ) ∣ (ops5List.getD i5 zeroOpData).mat.t v.1 v.2.1 v.2.2 ∧
        (5 : ℤ) ∣ (ops5List.getD i5 zeroOpData).mat.u v.1 v.2.1 v.2.2 := by
      rcases hi5 with rfl | rfl
      · exact ⟨hd5.1.1, hd5.1.2.2.2.2.1, hd5.1.2.2.2.2.2.1, hd5.1.2.2.2.2.2.2⟩
      · exact ⟨hd5.2.1, hd5.2.2.2.2.2.1, hd5.2.2.2.2.2.2.1, hd5.2.2.2.2.2.2.2⟩
    obtain ⟨w1, hw1⟩ := hAdiv.2.1; obtain ⟨w2, hw2⟩ := hAdiv.2.2.1; obtain ⟨w3, hw3⟩ := hAdiv.2.2.2
    set A := (ops5List.getD i5 zeroOpData).mat
    set st13 := states13List.getD s13 zeroStateData
    set img := canonProjIntP 13 (matApply A ((st13.sigma.1 : ℤ), (st13.sigma.2.1 : ℤ), (st13.sigma.2.2 : ℤ)))
    set s13' := findStateIdxList states13List img
    have hmeta := List.all_eq_true.mp
      (List.all_eq_true.mp (coupledMeta513_ok hs5) s13 (List.mem_range.mpr hs13))
      i5 (by rcases hi5 with rfl | rfl <;> simp)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
    have hs13'_lt : s13' < states13List.length := len13_eq ▸ hmeta.1
    have hst13_ne : st13.sigma ≠ (0, 0, 0) := by
      have hm : st13 ∈ states13List := by dsimp only [st13]; rw [List.getD_eq_getElem _ _ hs13']; exact List.getElem_mem hs13'
      have hrow := List.all_eq_true.mp states13_validP _ hm
      simp only [checkStateValid, Bool.and_eq_true, decide_eq_true_eq] at hrow
      exact hrow.1.1.1.2
    have hw_cp : canonProjIntP 13 (w1, w2, w3) = (states13List.getD s13' zeroStateData).sigma := by
      rw [hmeta.2]
      have hsc : canonProjIntP 13 (w1, w2, w3) = canonProjIntP 13 (matApply A v) := by
        rw [← canonProjIntP_scale (p := 13) (by decide) (c := 5) (by norm_num) (w1, w2, w3)]
        congr 1; simp only [matApply]; exact Prod.ext hw1.symm (Prod.ext hw2.symm hw3.symm)
      rw [hsc]
      have hne13 : canonProjIntP 13 v ≠ (0, 0, 0) := by rw [hv13]; exact hst13_ne
      have hap := canonProjIntP_apply_mat (p := 13) (by decide) A v hne13
      dsimp only at hap
      rw [hv13] at hap
      exact hap
    have hd13' := op_divs_of_stateP (p := 13) (by decide) states13_validP hs13'_lt (w1, w2, w3) hw_cp
    rcases hpair with rfl | rfl
    · have h := comp_mul_div_65 A (ops13List.getD (states13List.getD s13' zeroStateData).op0 zeroOpData).mat v w1 w2 w3
        (op_isOrthSimP ops5_validP hAdiv.1) (op_isOrthSimP ops13_validP hd13'.1.1)
        hw1 hw2 hw3 hd13'.1.2.2.2.2.1 hd13'.1.2.2.2.2.2.1 hd13'.1.2.2.2.2.2.2
      exact ⟨h.1, Or.inr (Or.inr (Or.inr rfl)), h.2.1, h.2.2.1, h.2.2.2⟩
    · have h := comp_mul_div_65 A (ops13List.getD (states13List.getD s13' zeroStateData).op1 zeroOpData).mat v w1 w2 w3
        (op_isOrthSimP ops5_validP hAdiv.1) (op_isOrthSimP ops13_validP hd13'.2.1)
        hw1 hw2 hw3 hd13'.2.2.2.2.2.1 hd13'.2.2.2.2.2.2.1 hd13'.2.2.2.2.2.2.2
      exact ⟨h.1, Or.inr (Or.inr (Or.inr rfl)), h.2.1, h.2.2.1, h.2.2.2⟩

structure W4StateEntry513 where
  s5 : ℕ
  s13 : ℕ
  slots : List W4Slot

def checkW4Slot513 (coupled : List (IntMat3 × ℕ)) (ti : ℕ) (slot : W4Slot) : Bool :=
  let r := tri4Rays ti
  let ok12 := slot.m12Codes.all fun (ci, oi) =>
    ci < 9 && oi < 48 &&
    let Md := coupled.getD ci (idMat3, 1)
    let OM := matMul (o3zMat oi) Md.1
    twoWallRayOk OM r.1 && twoWallRayOk OM r.2.1 && twoWallRayOk OM r.2.2
  let ok36 := slot.r3Codes.all fun (ci, ri, oi) =>
    ci < 9 && ri < 4 && oi < 48 &&
    let Md := coupled.getD ci (idMat3, 1)
    let OR3M := matMul (o3zMat oi) (matMul (ops3List.getD ri zeroOpData).mat Md.1)
    twoWallRayOk OR3M r.1 && twoWallRayOk OR3M r.2.1 && twoWallRayOk OR3M r.2.2
  let L12 := slot.m12Codes.map fun (ci, oi) =>
    let Md := coupled.getD ci (idMat3, 1)
    toM12C513 (matMul (o3zMat oi) Md.1) Md.2
  let L36 := slot.r3Codes.map fun (ci, ri, oi) =>
    let Md := coupled.getD ci (idMat3, 1)
    toM36C513 (matMul (o3zMat oi) (matMul (ops3List.getD ri zeroOpData).mat Md.1)) Md.2
  ok12 && ok36 && checkLazySlot L12 L36

def checkW4StateEntry513 (e : W4StateEntry513) : Bool :=
  e.s5 < 15 && e.s13 < 91 &&
  Nat.beq e.slots.length 4 &&
  let coupled := coupledOps513 e.s5 e.s13
  (List.range 4).all fun ti =>
    checkW4Slot513 coupled ti (e.slots.getD ti ⟨[], []⟩)

private lemma two_wall_nonneg_combo (R : IntMat3) (r1 r2 r3 v : ℤ × ℤ × ℤ) (k c1 c2 c3 : ℤ)
    (hk : 0 < k) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hx : k * v.1 = c1 * r1.1 + c2 * r2.1 + c3 * r3.1)
    (hy : k * v.2.1 = c1 * r1.2.1 + c2 * r2.2.1 + c3 * r3.2.1)
    (hz : k * v.2.2 = c1 * r1.2.2 + c2 * r2.2.2 + c3 * r3.2.2)
    (h1 : twoWallRayOk R r1 = true) (h2 : twoWallRayOk R r2 = true) (h3 : twoWallRayOk R r3 = true) :
    0 ≤ R.s v.1 v.2.1 v.2.2 - R.t v.1 v.2.1 v.2.2 ∧
    0 ≤ R.s v.1 v.2.1 v.2.2 + R.t v.1 v.2.1 v.2.2 - 2 * R.u v.1 v.2.1 v.2.2 := by
  simp only [twoWallRayOk, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3
  have hs : k * R.s v.1 v.2.1 v.2.2 =
      c1 * R.s r1.1 r1.2.1 r1.2.2 + c2 * R.s r2.1 r2.2.1 r2.2.2 + c3 * R.s r3.1 r3.2.1 r3.2.2 := by
    simp only [IntMat3.s] at hx hy hz ⊢; linear_combination R.a11 * hx + R.a12 * hy + R.a13 * hz
  have ht : k * R.t v.1 v.2.1 v.2.2 =
      c1 * R.t r1.1 r1.2.1 r1.2.2 + c2 * R.t r2.1 r2.2.1 r2.2.2 + c3 * R.t r3.1 r3.2.1 r3.2.2 := by
    simp only [IntMat3.t] at hx hy hz ⊢; linear_combination R.a21 * hx + R.a22 * hy + R.a23 * hz
  have hu : k * R.u v.1 v.2.1 v.2.2 =
      c1 * R.u r1.1 r1.2.1 r1.2.2 + c2 * R.u r2.1 r2.2.1 r2.2.2 + c3 * R.u r3.1 r3.2.1 r3.2.2 := by
    simp only [IntMat3.u] at hx hy hz ⊢; linear_combination R.a31 * hx + R.a32 * hy + R.a33 * hz
  exact ⟨by nlinarith, by nlinarith⟩

private lemma mod_lin_eq_nat' (m : ℕ) (hm : 0 < m) (c1 c2 c3 s0 t0 u0 : ℤ) :
    (((((c1 % (m : ℤ)).toNat * (s0 % (m : ℤ)).toNat +
        (c2 % (m : ℤ)).toNat * (t0 % (m : ℤ)).toNat +
        (c3 % (m : ℤ)).toNat * (u0 % (m : ℤ)).toNat) % m : ℕ) : ℤ)) =
    (c1 * s0 + c2 * t0 + c3 * u0) % (m : ℤ) := by
  push_cast
  rw [int_mod_toNat_cast hm c1, int_mod_toNat_cast hm c2, int_mod_toNat_cast hm c3,
      int_mod_toNat_cast hm s0, int_mod_toNat_cast hm t0, int_mod_toNat_cast hm u0]
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]

private lemma m12c513_hit_sound (OM : IntMat3) (d : ℕ) (v : ℤ × ℤ × ℤ)
    (hd : d = 1 ∨ d = 5 ∨ d = 13 ∨ d = 65)
    (hdiv1 : (d : ℤ) ∣ OM.s v.1 v.2.1 v.2.2)
    (hdiv2 : (d : ℤ) ∣ OM.t v.1 v.2.1 v.2.2)
    (hdiv3 : (d : ℤ) ∣ OM.u v.1 v.2.1 v.2.2)
    (hhit : (toM12C513 OM d).hit (v.1 % 12).toNat (v.2.1 % 12).toNat (v.2.2 % 12).toNat = true) :
    (6 : ℤ) ∣ OM.s v.1 v.2.1 v.2.2 / d - OM.t v.1 v.2.1 v.2.2 / d + 1 ∧
    (12 : ℤ) ∣ OM.s v.1 v.2.1 v.2.2 / d + OM.t v.1 v.2.1 v.2.2 / d - 2 * (OM.u v.1 v.2.1 v.2.2 / d) + 3 ∧
    (6 : ℤ) ∣ OM.s v.1 v.2.1 v.2.2 / d + OM.t v.1 v.2.1 v.2.2 / d + OM.u v.1 v.2.1 v.2.2 / d := by
  obtain ⟨s', hs'⟩ := hdiv1; obtain ⟨t', ht'⟩ := hdiv2; obtain ⟨u', hu'⟩ := hdiv3
  have hd_pos : (0 : ℤ) < (d : ℤ) := by rcases hd with rfl | rfl | rfl | rfl <;> norm_num
  have hqs : OM.s v.1 v.2.1 v.2.2 / d = s' := by rw [hs', Int.mul_ediv_cancel_left _ (ne_of_gt hd_pos)]
  have hqt : OM.t v.1 v.2.1 v.2.2 / d = t' := by rw [ht', Int.mul_ediv_cancel_left _ (ne_of_gt hd_pos)]
  have hqu : OM.u v.1 v.2.1 v.2.2 / d = u' := by rw [hu', Int.mul_ediv_cancel_left _ (ne_of_gt hd_pos)]
  rw [hqs, hqt, hqu]
  have hid12 : ((d : ℤ) * invMod12_513 d) % 12 = 1 := by rcases hd with rfl | rfl | rfl | rfl <;> decide
  have hid6 : ((d : ℤ) * invMod12_513 d) % 6 = 1 := by omega
  have ha_eq : ∀ (x : ℤ), (x % 12).toNat % 6 = (x % 6).toNat := fun x => by
    have := int_mod_toNat_cast (by norm_num : 0 < 12) x
    have := int_mod_toNat_cast (by norm_num : 0 < 6) x; omega
  simp only [M12C.hit, toM12C513, Bool.and_eq_true, Nat.beq_eq] at hhit
  rcases hhit with ⟨⟨h1, h2⟩, h3⟩
  have hnat6 : ∀ (c1 c2 c3 : ℤ) (r : ℕ),
      ((c1 % 6).toNat * (v.1 % 12).toNat + (c2 % 6).toNat * (v.2.1 % 12).toNat + (c3 % 6).toNat * (v.2.2 % 12).toNat + r) % 6 = 0 →
      (c1 * v.1 + c2 * v.2.1 + c3 * v.2.2 + (r : ℤ)) % 6 = 0 := by
    intro c1 c2 c3 r hh
    have hc : (((((c1 % 6).toNat * (v.1 % 6).toNat + (c2 % 6).toNat * (v.2.1 % 6).toNat + (c3 % 6).toNat * (v.2.2 % 6).toNat) % 6 : ℕ) : ℤ)) =
        (c1 * v.1 + c2 * v.2.1 + c3 * v.2.2) % 6 := by simpa using mod_lin_eq_nat' 6 (by norm_num) c1 c2 c3 v.1 v.2.1 v.2.2
    have hsum6 : ∀ x1 x2 x3 : ℕ,
        ((c1 % 6).toNat * (x1 % 6) + (c2 % 6).toNat * (x2 % 6) + (c3 % 6).toNat * (x3 % 6) + r) % 6 =
        ((c1 % 6).toNat * x1 + (c2 % 6).toNat * x2 + (c3 % 6).toNat * x3 + r) % 6 := by
      intro x1 x2 x3; simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have hm6 : (((c1 % 6).toNat * (v.1 % 6).toNat + (c2 % 6).toNat * (v.2.1 % 6).toNat + (c3 % 6).toNat * (v.2.2 % 6).toNat) % 6 + r) % 6 = 0 := by
      rw [Nat.mod_add_mod, ← ha_eq v.1, ← ha_eq v.2.1, ← ha_eq v.2.2, hsum6]; exact hh
    have hcast : (((((c1 % 6).toNat * (v.1 % 6).toNat + (c2 % 6).toNat * (v.2.1 % 6).toNat + (c3 % 6).toNat * (v.2.2 % 6).toNat) % 6 : ℕ) : ℤ) + (r : ℤ)) % 6 = 0 := by
      exact_mod_cast hm6
    rw [hc] at hcast
    rwa [Int.add_emod, Int.emod_emod, ← Int.add_emod] at hcast
  have hnat12 : ∀ (c1 c2 c3 : ℤ) (r : ℕ),
      ((c1 % 12).toNat * (v.1 % 12).toNat + (c2 % 12).toNat * (v.2.1 % 12).toNat + (c3 % 12).toNat * (v.2.2 % 12).toNat + r) % 12 = 0 →
      (c1 * v.1 + c2 * v.2.1 + c3 * v.2.2 + (r : ℤ)) % 12 = 0 := by
    intro c1 c2 c3 r hh
    have hc : (((((c1 % 12).toNat * (v.1 % 12).toNat + (c2 % 12).toNat * (v.2.1 % 12).toNat + (c3 % 12).toNat * (v.2.2 % 12).toNat) % 12 : ℕ) : ℤ)) =
        (c1 * v.1 + c2 * v.2.1 + c3 * v.2.2) % 12 := by simpa using mod_lin_eq_nat' 12 (by norm_num) c1 c2 c3 v.1 v.2.1 v.2.2
    have hm12 : (((c1 % 12).toNat * (v.1 % 12).toNat + (c2 % 12).toNat * (v.2.1 % 12).toNat + (c3 % 12).toNat * (v.2.2 % 12).toNat) % 12 + r) % 12 = 0 := by
      rw [Nat.mod_add_mod]; exact hh
    have hcast : (((((c1 % 12).toNat * (v.1 % 12).toNat + (c2 % 12).toNat * (v.2.1 % 12).toNat + (c3 % 12).toNat * (v.2.2 % 12).toNat) % 12 : ℕ) : ℤ) + (r : ℤ)) % 12 = 0 := by
      exact_mod_cast hm12
    rw [hc] at hcast
    rwa [Int.add_emod, Int.emod_emod, ← Int.add_emod] at hcast
  have hz1 := hnat6 _ _ _ 1 h1
  have hz2 := hnat12 _ _ _ 3 h2
  have hz3 : (((OM.a11 + OM.a21 + OM.a31) * invMod12_513 d) * v.1 + ((OM.a12 + OM.a22 + OM.a32) * invMod12_513 d) * v.2.1 + ((OM.a13 + OM.a23 + OM.a33) * invMod12_513 d) * v.2.2) % 6 = 0 := by
    simpa using hnat6 _ _ _ 0 (by simpa using h3)
  have hlin1 : (((OM.a11 - OM.a21) * invMod12_513 d) * v.1 + ((OM.a12 - OM.a22) * invMod12_513 d) * v.2.1 + ((OM.a13 - OM.a23) * invMod12_513 d) * v.2.2) =
      ((d : ℤ) * invMod12_513 d) * (s' - t') := by simp only [IntMat3.s, IntMat3.t] at hs' ht'; linear_combination invMod12_513 d * hs' - invMod12_513 d * ht'
  have hlin2 : (((OM.a11 + OM.a21 - 2 * OM.a31) * invMod12_513 d) * v.1 + ((OM.a12 + OM.a22 - 2 * OM.a32) * invMod12_513 d) * v.2.1 + ((OM.a13 + OM.a23 - 2 * OM.a33) * invMod12_513 d) * v.2.2) =
      ((d : ℤ) * invMod12_513 d) * (s' + t' - 2 * u') := by simp only [IntMat3.s, IntMat3.t, IntMat3.u] at hs' ht' hu'; linear_combination invMod12_513 d * hs' + invMod12_513 d * ht' - 2 * invMod12_513 d * hu'
  have hlin3 : (((OM.a11 + OM.a21 + OM.a31) * invMod12_513 d) * v.1 + ((OM.a12 + OM.a22 + OM.a32) * invMod12_513 d) * v.2.1 + ((OM.a13 + OM.a23 + OM.a33) * invMod12_513 d) * v.2.2) =
      ((d : ℤ) * invMod12_513 d) * (s' + t' + u') := by simp only [IntMat3.s, IntMat3.t, IntMat3.u] at hs' ht' hu'; linear_combination invMod12_513 d * hs' + invMod12_513 d * ht' + invMod12_513 d * hu'
  rw [hlin1] at hz1; rw [hlin2] at hz2; rw [hlin3] at hz3
  have hm1 : (((d : ℤ) * invMod12_513 d) * (s' - t')) % 6 = (s' - t') % 6 := by rw [Int.mul_emod, hid6, one_mul, Int.emod_emod]
  have hm2 : (((d : ℤ) * invMod12_513 d) * (s' + t' - 2 * u')) % 12 = (s' + t' - 2 * u') % 12 := by rw [Int.mul_emod, hid12, one_mul, Int.emod_emod]
  have hm3 : (((d : ℤ) * invMod12_513 d) * (s' + t' + u')) % 6 = (s' + t' + u') % 6 := by rw [Int.mul_emod, hid6, one_mul, Int.emod_emod]
  exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega)⟩

private lemma m36c513_wrap_sound (s' t' u' : ℤ) (x y z : ℕ)
    (hsa : ((x / 3 : ℕ) : ℤ) = s' % 12) (hsb : ((y / 3 : ℕ) : ℤ) = t' % 12) (hsc : ((z / 3 : ℕ) : ℤ) = u' % 12)
    (p1 : (x / 3 + 13 - y / 3) % 6 = 0)
    (p2 : (x / 3 + y / 3 + 27 - 2 * (z / 3)) % 12 = 0)
    (p3 : (x / 3 + y / 3 + z / 3) % 6 = 0) :
    (6 : ℤ) ∣ s' - t' + 1 ∧ (12 : ℤ) ∣ s' + t' - 2 * u' + 3 ∧ (6 : ℤ) ∣ s' + t' + u' := by
  have hle1 : y / 3 ≤ x / 3 + 13 := by omega
  have hle2 : 2 * (z / 3) ≤ x / 3 + y / 3 + 27 := by omega
  have hs := Int.mul_ediv_add_emod s' 12
  have ht := Int.mul_ediv_add_emod t' 12
  have hu := Int.mul_ediv_add_emod u' 12
  refine ⟨?_, ?_, ?_⟩
  · have hm : ((x / 3 : ℕ) + 13 - (y / 3 : ℕ) : ℤ) % 6 = 0 := by
      have hp : (((x / 3 + 13 - y / 3) % 6 : ℕ) : ℤ) = 0 := by exact_mod_cast p1
      have hsub : ((x / 3 + 13 - y / 3 : ℕ) : ℤ) = (x / 3 : ℕ) + 13 - (y / 3 : ℕ) := by rw [Nat.cast_sub hle1]; push_cast; rfl
      rw [← hsub]; simpa [Int.natCast_mod] using hp
    have hm' : (s' % 12 + 13 - t' % 12) % 6 = 0 := by rwa [← hsa, ← hsb]
    have hq1 := Int.mul_ediv_add_emod (s' % 12 + 13 - t' % 12) 6
    exact ⟨(s' % 12 + 13 - t' % 12) / 6 + 2 * (s' / 12) - 2 * (t' / 12) - 2, by linarith⟩
  · have hm : ((x / 3 : ℕ) + (y / 3 : ℕ) + 27 - 2 * (z / 3 : ℕ) : ℤ) % 12 = 0 := by
      have hp : (((x / 3 + y / 3 + 27 - 2 * (z / 3)) % 12 : ℕ) : ℤ) = 0 := by exact_mod_cast p2
      have hsub : ((x / 3 + y / 3 + 27 - 2 * (z / 3) : ℕ) : ℤ) = (x / 3 : ℕ) + (y / 3 : ℕ) + 27 - 2 * (z / 3 : ℕ) := by rw [Nat.cast_sub hle2]; push_cast; rfl
      rw [← hsub]; simpa [Int.natCast_mod] using hp
    have hm' : (s' % 12 + t' % 12 + 27 - 2 * (u' % 12)) % 12 = 0 := by rwa [← hsa, ← hsb, ← hsc]
    have hq2 := Int.mul_ediv_add_emod (s' % 12 + t' % 12 + 27 - 2 * (u' % 12)) 12
    exact ⟨(s' % 12 + t' % 12 + 27 - 2 * (u' % 12)) / 12 + (s' / 12) + (t' / 12) - 2 * (u' / 12) - 2, by linarith⟩
  · have hm : ((x / 3 : ℕ) + (y / 3 : ℕ) + (z / 3 : ℕ) : ℤ) % 6 = 0 := by
      have hp : (((x / 3 + y / 3 + z / 3) % 6 : ℕ) : ℤ) = 0 := by exact_mod_cast p3
      simpa [Int.natCast_mod] using hp
    have hm' : (s' % 12 + t' % 12 + u' % 12) % 6 = 0 := by rwa [← hsa, ← hsb, ← hsc]
    have hq3 := Int.mul_ediv_add_emod (s' % 12 + t' % 12 + u' % 12) 6
    exact ⟨(s' % 12 + t' % 12 + u' % 12) / 6 + 2 * (s' / 12) + 2 * (t' / 12) + 2 * (u' / 12), by linarith⟩

private lemma m36c513_hit_sound (M : IntMat3) (d : ℕ) (v : ℤ × ℤ × ℤ)
    (hd : d = 1 ∨ d = 5 ∨ d = 13 ∨ d = 65)
    (hdiv1 : (d : ℤ) ∣ M.s v.1 v.2.1 v.2.2)
    (hdiv2 : (d : ℤ) ∣ M.t v.1 v.2.1 v.2.2)
    (hdiv3 : (d : ℤ) ∣ M.u v.1 v.2.1 v.2.2)
    (hhit : (toM36C513 M d).hit (v.1 % 36).toNat (v.2.1 % 36).toNat (v.2.2 % 36).toNat = true) :
    (3 * (d : ℤ)) ∣ M.s v.1 v.2.1 v.2.2 ∧
    (3 * (d : ℤ)) ∣ M.t v.1 v.2.1 v.2.2 ∧
    (3 * (d : ℤ)) ∣ M.u v.1 v.2.1 v.2.2 ∧
    (6 : ℤ) ∣ M.s v.1 v.2.1 v.2.2 / (3 * d) - M.t v.1 v.2.1 v.2.2 / (3 * d) + 1 ∧
    (12 : ℤ) ∣ M.s v.1 v.2.1 v.2.2 / (3 * d) + M.t v.1 v.2.1 v.2.2 / (3 * d) - 2 * (M.u v.1 v.2.1 v.2.2 / (3 * d)) + 3 ∧
    (6 : ℤ) ∣ M.s v.1 v.2.1 v.2.2 / (3 * d) + M.t v.1 v.2.1 v.2.2 / (3 * d) + M.u v.1 v.2.1 v.2.2 / (3 * d) := by
  obtain ⟨q0, hq0⟩ := hdiv1; obtain ⟨q1, hq1⟩ := hdiv2; obtain ⟨q2, hq2⟩ := hdiv3
  have hd_pos : (0 : ℤ) < (d : ℤ) := by rcases hd with rfl | rfl | rfl | rfl <;> norm_num
  have hid36 : ((d : ℤ) * invMod36_513 d) % 36 = 1 := by rcases hd with rfl | rfl | rfl | rfl <;> decide
  have hcoord : ∀ (r0 r1 r2 q : ℤ),
      r0 * v.1 + r1 * v.2.1 + r2 * v.2.2 = (d : ℤ) * q →
      ((((r0 * invMod36_513 d) % 36).toNat * (v.1 % 36).toNat +
        ((r1 * invMod36_513 d) % 36).toNat * (v.2.1 % 36).toNat +
        ((r2 * invMod36_513 d) % 36).toNat * (v.2.2 % 36).toNat) % 36 : ℤ) = q % 36 := by
    intro r0 r1 r2 q hq
    have hc := mod_lin_eq_nat' 36 (by norm_num) (r0 * invMod36_513 d) (r1 * invMod36_513 d) (r2 * invMod36_513 d) v.1 v.2.1 v.2.2
    have hlin : (r0 * invMod36_513 d) * v.1 + (r1 * invMod36_513 d) * v.2.1 + (r2 * invMod36_513 d) * v.2.2 =
        ((d : ℤ) * invMod36_513 d) * q := by linear_combination invMod36_513 d * hq
    have hm : (((d : ℤ) * invMod36_513 d) * q) % 36 = q % 36 := by rw [Int.mul_emod, hid36, one_mul, Int.emod_emod]
    push_cast at hc; linarith [hc.trans (by rw [hlin, hm])]
  simp only [M36C.hit, toM36C513, Bool.and_eq_true, Nat.beq_eq] at hhit
  rcases hhit with ⟨⟨⟨hx3, hy3⟩, hz3⟩, ⟨⟨hc1, hc2⟩, hc3⟩⟩
  have hdiv3_aux : ∀ (a : ℕ) (q : ℤ), (a : ℤ) = q % 36 → a % 3 = 0 →
      ∃ s' : ℤ, q = 3 * s' ∧ ((a / 3 : ℕ) : ℤ) = s' % 12 := by
    intro a q ha h3
    obtain ⟨s', hs'⟩ := Int.dvd_of_emod_eq_zero (show q % 3 = 0 by omega)
    exact ⟨s', hs', by omega⟩
  have hcx := hcoord M.a11 M.a12 M.a13 q0 (by simpa [IntMat3.s] using hq0)
  have hcy := hcoord M.a21 M.a22 M.a23 q1 (by simpa [IntMat3.t] using hq1)
  have hcz := hcoord M.a31 M.a32 M.a33 q2 (by simpa [IntMat3.u] using hq2)
  obtain ⟨s', hs', hsx⟩ := hdiv3_aux _ q0 hcx hx3
  obtain ⟨t', ht', hsy⟩ := hdiv3_aux _ q1 hcy hy3
  obtain ⟨u', hu', hsz⟩ := hdiv3_aux _ q2 hcz hz3
  have hdv0 : (3 * (d : ℤ)) ∣ M.s v.1 v.2.1 v.2.2 := ⟨s', by rw [hq0, hs']; ring⟩
  have hdv1 : (3 * (d : ℤ)) ∣ M.t v.1 v.2.1 v.2.2 := ⟨t', by rw [hq1, ht']; ring⟩
  have hdv2 : (3 * (d : ℤ)) ∣ M.u v.1 v.2.1 v.2.2 := ⟨u', by rw [hq2, hu']; ring⟩
  have hq0' : M.s v.1 v.2.1 v.2.2 / (3 * d) = s' := by
    rw [show M.s v.1 v.2.1 v.2.2 = (3 * d) * s' by rw [hq0, hs']; ring, Int.mul_ediv_cancel_left _ (by omega)]
  have hq1' : M.t v.1 v.2.1 v.2.2 / (3 * d) = t' := by
    rw [show M.t v.1 v.2.1 v.2.2 = (3 * d) * t' by rw [hq1, ht']; ring, Int.mul_ediv_cancel_left _ (by omega)]
  have hq2' : M.u v.1 v.2.1 v.2.2 / (3 * d) = u' := by
    rw [show M.u v.1 v.2.1 v.2.2 = (3 * d) * u' by rw [hq2, hu']; ring, Int.mul_ediv_cancel_left _ (by omega)]
  rw [hq0', hq1', hq2']
  exact ⟨hdv0, hdv1, hdv2, m36c513_wrap_sound s' t' u' _ _ _ hsx hsy hsz hc1 hc2 hc3⟩

private lemma div_preserved_mat (A B : IntMat3) (d : ℤ) (v : ℤ × ℤ × ℤ)
    (h1 : d ∣ A.s v.1 v.2.1 v.2.2) (h2 : d ∣ A.t v.1 v.2.1 v.2.2) (h3 : d ∣ A.u v.1 v.2.1 v.2.2) :
    d ∣ (matMul B A).s v.1 v.2.1 v.2.2 ∧
    d ∣ (matMul B A).t v.1 v.2.1 v.2.2 ∧
    d ∣ (matMul B A).u v.1 v.2.1 v.2.2 := by
  obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2; obtain ⟨k3, hk3⟩ := h3
  refine ⟨⟨B.a11 * k1 + B.a12 * k2 + B.a13 * k3, by simp only [matMul, IntMat3.s, IntMat3.t, IntMat3.u] at hk1 hk2 hk3 ⊢; linear_combination B.a11 * hk1 + B.a12 * hk2 + B.a13 * hk3⟩,
          ⟨B.a21 * k1 + B.a22 * k2 + B.a23 * k3, by simp only [matMul, IntMat3.s, IntMat3.t, IntMat3.u] at hk1 hk2 hk3 ⊢; linear_combination B.a21 * hk1 + B.a22 * hk2 + B.a23 * hk3⟩,
          ⟨B.a31 * k1 + B.a32 * k2 + B.a33 * k3, by simp only [matMul, IntMat3.s, IntMat3.t, IntMat3.u] at hk1 hk2 hk3 ⊢; linear_combination B.a31 * hk1 + B.a32 * hk2 + B.a33 * hk3⟩⟩

theorem w4_513_state_sound (e : W4StateEntry513) (hchk : checkW4StateEntry513 e = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjIntP 5 v = (states5List.getD e.s5 zeroStateData).sigma)
    (hv13 : canonProjIntP 13 v = (states13List.getD e.s13 zeroStateData).sigma) :
    Conjecture5At 3 n := by
  simp only [checkW4StateEntry513, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hchk
  rcases hchk with ⟨⟨⟨hs5, hs13⟩, _⟩, hslots⟩
  obtain ⟨ti, hti, c1, c2, c3, hc1, hc2, hc3, hx, hy, hz⟩ := weyl_split_4tri_scaled v hweyl
  have hslot_ok := List.all_eq_true.mp hslots ti (List.mem_range.mpr hti)
  simp only [checkW4Slot513, Bool.and_eq_true] at hslot_ok
  rcases hslot_ok with ⟨⟨hok12, hok36⟩, hlazy⟩
  have hmem12 := mem_mod12SphereTriples v.1 v.2.1 v.2.2 (by rw [hsph]; omega)
  have hcov := List.all_eq_true.mp hlazy _ hmem12
  have hcoupled_mem : ∀ (ci : ℕ), ci < 9 → (coupledOps513 e.s5 e.s13).getD ci (idMat3, 1) ∈ coupledOps513 e.s5 e.s13 := by
    intro ci hci
    have hclen : (coupledOps513 e.s5 e.s13).length = 9 := by simp [coupledOps513]
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_map] at hcov
  rcases hcov with ⟨m, ⟨code, hcode_mem, hm_eq⟩, hhit12⟩ | hcov36
  · rcases code with ⟨ci, oi⟩
    rw [← hm_eq] at hhit12
    have hval := List.all_eq_true.mp hok12 (ci, oi) hcode_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    rcases hval with ⟨⟨hci, hoi⟩, ⟨⟨hr1, hr2⟩, hr3⟩⟩
    set Md := (coupledOps513 e.s5 e.s13).getD ci (idMat3, 1)
    set OM := matMul (o3zMat oi) Md.1
    have hMd := coupledOps513_sound hs5 hs13 v hv5 hv13 Md (hcoupled_mem ci hci)
    have hOM_orth : OM.isOrthSim (Md.2 : ℤ) := by
      simpa using isOrthSim_mul (o3zMat oi) Md.1 1 Md.2 (o3zMat_isOrthSim oi hoi) hMd.1
    have hOM_div := div_preserved_mat Md.1 (o3zMat oi) Md.2 v hMd.2.2.1 hMd.2.2.2.1 hMd.2.2.2.2
    have hcone := two_wall_nonneg_combo OM (tri4Rays ti).1 (tri4Rays ti).2.1 (tri4Rays ti).2.2 v 2 c1 c2 c3
      (by norm_num) hc1 hc2 hc3 hx hy hz hr1 hr2 hr3
    have hcong := m12c513_hit_sound OM Md.2 v hMd.2.1 hOM_div.1 hOM_div.2.1 hOM_div.2.2 hhit12
    have hd_pos : (0 : ℤ) < (Md.2 : ℤ) := by rcases hMd.2.1 with h | h | h | h <;> rw [h] <;> norm_num
    obtain ⟨s', hs'⟩ := hOM_div.1; obtain ⟨t', ht'⟩ := hOM_div.2.1; obtain ⟨u', hu'⟩ := hOM_div.2.2
    have hqs : OM.s v.1 v.2.1 v.2.2 / Md.2 = s' := by rw [hs', Int.mul_ediv_cancel_left _ (ne_of_gt hd_pos)]
    have hqt : OM.t v.1 v.2.1 v.2.2 / Md.2 = t' := by rw [ht', Int.mul_ediv_cancel_left _ (ne_of_gt hd_pos)]
    have hqu : OM.u v.1 v.2.1 v.2.2 / Md.2 = u' := by rw [hu', Int.mul_ediv_cancel_left _ (ne_of_gt hd_pos)]
    rw [hqs, hqt, hqu] at hcong
    have hsph' := scaled_div_normSq OM (Md.2 : ℤ) (ne_of_gt hd_pos) v (s', t', u') hOM_orth hs'.symm ht'.symm hu'.symm
    exact m3_of_two_wall_cone n s' t' u' (hsph'.trans hsph) hcong.1
      (by have := nonneg_of_mul_nonneg_right (show 0 ≤ (Md.2 : ℤ) * (s' - t') by rw [mul_sub, ← hs', ← ht']; exact hcone.1) hd_pos; linarith)
      hcong.2.1
      (by have := nonneg_of_mul_nonneg_right (show 0 ≤ (Md.2 : ℤ) * (s' + t' - 2 * u') by rw [mul_sub, mul_add, ← hs', ← ht', mul_left_comm, ← hu']; exact hcone.2) hd_pos; linarith)
      hcong.2.2
  · have hdecomp : ∀ x : ℤ, ∃ d ∈ [0, 12, 24], (x % 36).toNat = (x % 12).toNat + d := by
      intro x
      have := int_mod_toNat_cast (by norm_num : 0 < 36) x
      have := int_mod_toNat_cast (by norm_num : 0 < 12) x
      by_cases h1 : (x % 36).toNat < 12
      · exact ⟨0, by simp, by omega⟩
      · by_cases h2 : (x % 36).toNat < 24
        · exact ⟨12, by simp, by omega⟩
        · exact ⟨24, by simp, by omega⟩
    obtain ⟨da, hda, ha_eq⟩ := hdecomp v.1
    obtain ⟨db, hdb, hb_eq⟩ := hdecomp v.2.1
    obtain ⟨dc, hdc, hc_eq⟩ := hdecomp v.2.2
    have h36 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcov36 da hda) db hdb) dc hdc
    simp only [← ha_eq, ← hb_eq, ← hc_eq, List.any_eq_true, List.mem_map] at h36
    obtain ⟨m, ⟨code3, hcode_mem, hm3_eq⟩, hhit36⟩ := h36
    rcases code3 with ⟨ci, ri, oi⟩
    rw [← hm3_eq] at hhit36
    have hval := List.all_eq_true.mp hok36 (ci, ri, oi) hcode_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    rcases hval with ⟨⟨⟨hci, hri⟩, hoi⟩, ⟨⟨hr1, hr2⟩, hr3⟩⟩
    set Md := (coupledOps513 e.s5 e.s13).getD ci (idMat3, 1)
    set OR3M := matMul (o3zMat oi) (matMul (ops3List.getD ri zeroOpData).mat Md.1)
    have hMd := coupledOps513_sound hs5 hs13 v hv5 hv13 Md (hcoupled_mem ci hci)
    have hri_lt : ri < ops3List.length := ops3_len ▸ hri
    have hOR3M_orth : OR3M.isOrthSim (3 * (Md.2 : ℤ)) := by
      have h1 := isOrthSim_mul (ops3List.getD ri zeroOpData).mat Md.1 3 Md.2 (op_isOrthSimP ops3_validP hri_lt) hMd.1
      have h2 := isOrthSim_mul (o3zMat oi) _ 1 (3 * Md.2) (o3zMat_isOrthSim oi hoi) h1
      rw [one_mul] at h2; exact h2
    have hOR3M_div := div_preserved_mat Md.1 (matMul (o3zMat oi) (ops3List.getD ri zeroOpData).mat) Md.2 v hMd.2.2.1 hMd.2.2.2.1 hMd.2.2.2.2
    rw [matMul_assoc] at hOR3M_div
    have hcone := two_wall_nonneg_combo OR3M (tri4Rays ti).1 (tri4Rays ti).2.1 (tri4Rays ti).2.2 v 2 c1 c2 c3
      (by norm_num) hc1 hc2 hc3 hx hy hz hr1 hr2 hr3
    obtain ⟨hdv1, hdv2, hdv3, hc1', hc2', hc3'⟩ := m36c513_hit_sound OR3M Md.2 v hMd.2.1 hOR3M_div.1 hOR3M_div.2.1 hOR3M_div.2.2 hhit36
    have hd_pos : (0 : ℤ) < 3 * (Md.2 : ℤ) := by rcases hMd.2.1 with h | h | h | h <;> rw [h] <;> norm_num
    obtain ⟨s', hs'⟩ := hdv1; obtain ⟨t', ht'⟩ := hdv2; obtain ⟨u', hu'⟩ := hdv3
    have hqs : OR3M.s v.1 v.2.1 v.2.2 / (3 * Md.2) = s' := by rw [hs', Int.mul_ediv_cancel_left _ (ne_of_gt hd_pos)]
    have hqt : OR3M.t v.1 v.2.1 v.2.2 / (3 * Md.2) = t' := by rw [ht', Int.mul_ediv_cancel_left _ (ne_of_gt hd_pos)]
    have hqu : OR3M.u v.1 v.2.1 v.2.2 / (3 * Md.2) = u' := by rw [hu', Int.mul_ediv_cancel_left _ (ne_of_gt hd_pos)]
    rw [hqs, hqt] at hc1'; rw [hqs, hqt, hqu] at hc2' hc3'
    have hsph' := scaled_div_normSq OR3M (3 * (Md.2 : ℤ)) (ne_of_gt hd_pos) v (s', t', u') hOR3M_orth hs'.symm ht'.symm hu'.symm
    exact m3_of_two_wall_cone n s' t' u' (hsph'.trans hsph) hc1'
      (by have := nonneg_of_mul_nonneg_right (show 0 ≤ (3 * (Md.2 : ℤ)) * (s' - t') by rw [mul_sub, ← hs', ← ht']; exact hcone.1) hd_pos; linarith)
      hc2'
      (by have := nonneg_of_mul_nonneg_right (show 0 ≤ (3 * (Md.2 : ℤ)) * (s' + t' - 2 * u') by rw [mul_sub, mul_add, ← hs', ← ht', mul_left_comm, ← hu']; exact hcone.2) hd_pos; linarith)
      hc3'

/-! ### Section 6: Generic Layer-2 Avalanche (`HopEntry513`) & Layer-3 Killer Closures -/

def stateValid513 (n : ℕ) : Prop :=
  (6 * n + 1) % 3 = 1 ∧
  ((6 * n + 1) % 5 = 2 ∨ (6 * n + 1) % 5 = 3) ∧
  ((6 * n + 1) % 13 = 2 ∨ (6 * n + 1) % 13 = 5 ∨ (6 * n + 1) % 13 = 6 ∨
   (6 * n + 1) % 13 = 7 ∨ (6 * n + 1) % 13 = 8 ∨ (6 * n + 1) % 13 = 11)

lemma sphere_res_of_mod {q n : ℕ} (hq : isExtSplitPrime q = true) (v : ℤ × ℤ × ℤ)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hres : validResQ q (2 * (6 * n + 1)) = true) :
    validSphereResP q (v.1 % q).toNat (v.2.1 % q).toNat (v.2.2 % q).toNat = true := by
  have hp_pos := invModP_pos hq
  have h1 := int_mod_toNat_cast hp_pos v.1
  have h2 := int_mod_toNat_cast hp_pos v.2.1
  have h3 := int_mod_toNat_cast hp_pos v.2.2
  have hz : (((v.1 % (q : ℤ)).toNat * (v.1 % (q : ℤ)).toNat +
      (v.2.1 % (q : ℤ)).toNat * (v.2.1 % (q : ℤ)).toNat +
      (v.2.2 % (q : ℤ)).toNat * (v.2.2 % (q : ℤ)).toNat : ℕ) : ℤ) % q = ((2 * (6 * n + 1) : ℕ) : ℤ) % q := by
    push_cast; rw [h1, h2, h3]
    have hcast : ((2 * (6 * n + 1) : ℕ) : ℤ) = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 := by push_cast; linarith
    rw [show (2 * (6 * (n : ℤ) + 1) : ℤ) = ((2 * (6 * n + 1) : ℕ) : ℤ) by push_cast; ring, hcast]
    simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hnat : ((v.1 % (q : ℤ)).toNat * (v.1 % (q : ℤ)).toNat +
      (v.2.1 % (q : ℤ)).toNat * (v.2.1 % (q : ℤ)).toNat +
      (v.2.2 % (q : ℤ)).toNat * (v.2.2 % (q : ℤ)).toNat) % q = (2 * (6 * n + 1)) % q := by exact_mod_cast hz
  unfold validSphereResP
  rw [validResQ_mod q, hnat, ← validResQ_mod q]
  exact hres

lemma ndvd_of_validResQ {p n : ℕ} (hp : isExtSplitPrime p = true)
    (hres : validResQ p (2 * (6 * n + 1)) = true) :
    ¬ (p : ℤ) ∣ 2 * (6 * (n : ℤ) + 1) := by
  intro hdvd
  have hnat : p ∣ 2 * (6 * n + 1) := Int.natCast_dvd_natCast.mp (by push_cast; exact hdvd)
  rw [validResQ_mod p, Nat.mod_eq_zero_of_dvd hnat, validResQ_zero_false hp] at hres
  exact Bool.false_ne_true hres

lemma stateValid513_res {q n : ℕ} (hq : q = 3 ∨ q = 5 ∨ q = 13) (hv : stateValid513 n)
    (v : ℤ × ℤ × ℤ) (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1)) :
    validSphereResP q (v.1 % q).toNat (v.2.1 % q).toNat (v.2.2 % q).toNat = true := by
  rcases hv with ⟨h3, h5, h13⟩
  rcases hq with rfl | rfl | rfl
  · refine sphere_res_of_mod (by decide) v hsph ?_; rw [validResQ_mod, show 2 * (6 * n + 1) % 3 = 2 by omega]; decide
  · refine sphere_res_of_mod (by decide) v hsph ?_; rw [validResQ_mod]
    rcases h5 with h | h
    · rw [show 2 * (6 * n + 1) % 5 = 4 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 5 = 1 by omega]; decide
  · refine sphere_res_of_mod (by decide) v hsph ?_; rw [validResQ_mod]
    rcases h13 with h | h | h | h | h | h
    · rw [show 2 * (6 * n + 1) % 13 = 4 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 10 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 12 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 1 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 3 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 9 by omega]; decide

lemma stateValid513_ndvd {p n : ℕ} (hp : p = 3 ∨ p = 5 ∨ p = 13) (hv : stateValid513 n) :
    ¬ (p : ℤ) ∣ 2 * (6 * (n : ℤ) + 1) := by
  rcases hv with ⟨h3, h5, h13⟩
  rcases hp with rfl | rfl | rfl
  · refine ndvd_of_validResQ (by decide) ?_; rw [validResQ_mod, show 2 * (6 * n + 1) % 3 = 2 by omega]; decide
  · refine ndvd_of_validResQ (by decide) ?_; rw [validResQ_mod]
    rcases h5 with h | h
    · rw [show 2 * (6 * n + 1) % 5 = 4 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 5 = 1 by omega]; decide
  · refine ndvd_of_validResQ (by decide) ?_; rw [validResQ_mod]
    rcases h13 with h | h | h | h | h | h
    · rw [show 2 * (6 * n + 1) % 13 = 4 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 10 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 12 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 1 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 3 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 9 by omega]; decide

def nextIdxList (q : ℕ) (stsQ : List StateData) (opsP : List OpData) (oi opIdx : ℕ) (sq : ℕ × ℕ × ℕ) : ℕ :=
  let img := canonProjIntP q (matApply (matMul (o3zMat oi) (opsP.getD opIdx zeroOpData).mat) ((sq.1 : ℤ), (sq.2.1 : ℤ), (sq.2.2 : ℤ)))
  findStateIdxList stsQ img

def nextSelfList (p : ℕ) (stsP : List StateData) (oi : ℕ) (τ : ℕ × ℕ × ℕ) : ℕ :=
  let img := canonProjIntP p (matApply (o3zMat oi) ((τ.1 : ℤ), (τ.2.1 : ℤ), (τ.2.2 : ℤ)))
  findStateIdxList stsP img

def checkA5To513 (pred : ℕ → ℕ → Bool) (s5 s13 op5 : ℕ) : Bool :=
  let st5 := states5List.getD s5 zeroStateData
  let st13 := states13List.getD s13 zeroStateData
  (st5.op0 == op5 || st5.op1 == op5) &&
  (ops5List.getD op5 zeroOpData).cch.all fun oi =>
    let n13 := nextIdxList 13 states13List ops5List oi op5 st13.sigma
    (tangentLinePtsP 5 (ops5List.getD op5 zeroOpData) st5.sigma).all fun τ =>
      let n5 := nextSelfList 5 states5List oi τ
      n5 < 15 && n13 < 91 && pred n5 n13

def checkB13To513 (pred : ℕ → ℕ → Bool) (s5 s13 op13 : ℕ) : Bool :=
  let st5 := states5List.getD s5 zeroStateData
  let st13 := states13List.getD s13 zeroStateData
  (st13.op0 == op13 || st13.op1 == op13) &&
  (ops13List.getD op13 zeroOpData).cch.all fun oi =>
    let n5 := nextIdxList 5 states5List ops13List oi op13 st5.sigma
    (tangentLinePtsP 13 (ops13List.getD op13 zeroOpData) st13.sigma).all fun τ =>
      let n13 := nextSelfList 13 states13List oi τ
      n5 < 15 && n13 < 91 && pred n5 n13

def checkR3To513 (pred : ℕ → ℕ → Bool) (s5 s13 : ℕ) (ops : List ℕ) : Bool :=
  let st5 := states5List.getD s5 zeroStateData
  let st13 := states13List.getD s13 zeroStateData
  Nat.beq ops.length 6 &&
  (List.range 6).all fun s3 =>
    let op3 := ops.getD s3 0
    let st3 := states3List.getD s3 zeroStateData
    (st3.op0 == op3 || st3.op1 == op3) &&
    (ops3List.getD op3 zeroOpData).cch.all fun oi =>
      let n5 := nextIdxList 5 states5List ops3List oi op3 st5.sigma
      let n13 := nextIdxList 13 states13List ops3List oi op3 st13.sigma
      n5 < 15 && n13 < 91 && pred n5 n13

inductive HopEntry513 where
  | a5 (s5 s13 op5 : ℕ)
  | b13 (s5 s13 op13 : ℕ)
  | r3 (s5 s13 : ℕ) (ops3 : List ℕ)

def HopEntry513.key : HopEntry513 → ℕ × ℕ
  | .a5 s5 s13 _ => (s5, s13)
  | .b13 s5 s13 _ => (s5, s13)
  | .r3 s5 s13 _ => (s5, s13)

def checkHopEntry513 (pred : ℕ → ℕ → Bool) : HopEntry513 → Bool
  | .a5 s5 s13 op5 => s5 < 15 && checkA5To513 pred s5 s13 op5
  | .b13 s5 s13 op13 => s13 < 91 && checkB13To513 pred s5 s13 op13
  | .r3 s5 s13 ops => checkR3To513 pred s5 s13 ops

theorem hopEntry513_sound {pred : ℕ → ℕ → Bool} {e : HopEntry513} {n : ℕ}
    (hpred : ∀ a b, a < 15 → b < 91 → pred a b = true → ∀ w : ℤ × ℤ × ℤ,
      (0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjIntP 5 w = (states5List.getD a zeroStateData).sigma →
      canonProjIntP 13 w = (states13List.getD b zeroStateData).sigma → Conjecture5At 3 n)
    (hchk : checkHopEntry513 pred e = true)
    (hvq : stateValid513 n) (v : ℤ × ℤ × ℤ)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjIntP 5 v = (states5List.getD e.key.1 zeroStateData).sigma)
    (hv13 : canonProjIntP 13 v = (states13List.getD e.key.2 zeroStateData).sigma) :
    Conjecture5At 3 n := by
  cases e with
  | a5 s5 s13 op5 =>
    simp only [HopEntry513.key] at hv5 hv13
    simp only [checkHopEntry513, checkA5To513, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨oi, w', _, hcch, hww, _, hws, hoth, τ, hτ, _, hτeq⟩ :=
      jump_step_soundP (p := 5) (by decide) ops5_validP states5_validP (len5_eq ▸ hchk.1) hchk.2.1
        n v hweyl hsph (stateValid513_ndvd (Or.inr (Or.inl rfl)) hvq) hv5
    have h13 := hoth 13 (by decide) (by decide) (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inr rfl)) hvq v hsph))
    rw [hv13] at h13
    have hall := List.all_eq_true.mp (List.all_eq_true.mp hchk.2.2 oi hcch) τ hτ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    have hn5 := findStateIdxList_sound (p := 5) (by decide) states5_completeFast w' (stateValid513_res (Or.inr (Or.inl rfl)) hvq w' hws)
    have hn13 := findStateIdxList_sound (p := 13) (by decide) states13_completeFast w' (stateValid513_res (Or.inr (Or.inr rfl)) hvq w' hws)
    have he5 : findStateIdxList states5List (canonProjIntP 5 w') = nextSelfList 5 states5List oi τ := by rw [hτeq]; rfl
    have he13 : findStateIdxList states13List (canonProjIntP 13 w') = nextIdxList 13 states13List ops5List oi op5 (states13List.getD s13 zeroStateData).sigma := by rw [h13]; rfl
    exact hpred _ _ hall.1.1 hall.1.2 hall.2 w' hww hws (he5 ▸ hn5.2) (he13 ▸ hn13.2)
  | b13 s5 s13 op13 =>
    simp only [HopEntry513.key] at hv5 hv13
    simp only [checkHopEntry513, checkB13To513, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨oi, w', _, hcch, hww, _, hws, hoth, τ, hτ, _, hτeq⟩ :=
      jump_step_soundP (p := 13) (by decide) ops13_validP states13_validP (len13_eq ▸ hchk.1) hchk.2.1
        n v hweyl hsph (stateValid513_ndvd (Or.inr (Or.inr rfl)) hvq) hv13
    have h5 := hoth 5 (by decide) (by decide) (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inl rfl)) hvq v hsph))
    rw [hv5] at h5
    have hall := List.all_eq_true.mp (List.all_eq_true.mp hchk.2.2 oi hcch) τ hτ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    have hn5 := findStateIdxList_sound (p := 5) (by decide) states5_completeFast w' (stateValid513_res (Or.inr (Or.inl rfl)) hvq w' hws)
    have hn13 := findStateIdxList_sound (p := 13) (by decide) states13_completeFast w' (stateValid513_res (Or.inr (Or.inr rfl)) hvq w' hws)
    have he5 : findStateIdxList states5List (canonProjIntP 5 w') = nextIdxList 5 states5List ops13List oi op13 (states5List.getD s5 zeroStateData).sigma := by rw [h5]; rfl
    have he13 : findStateIdxList states13List (canonProjIntP 13 w') = nextSelfList 13 states13List oi τ := by rw [hτeq]; rfl
    exact hpred _ _ hall.1.1 hall.1.2 hall.2 w' hww hws (he5 ▸ hn5.2) (he13 ▸ hn13.2)
  | r3 s5 s13 ops =>
    simp only [HopEntry513.key] at hv5 hv13
    simp only [checkHopEntry513, checkR3To513, Bool.and_eq_true, Nat.beq_eq] at hchk
    have hs3 := findStateIdxList_sound (p := 3) (by decide) states3_completeFast v (stateValid513_res (Or.inl rfl) hvq v hsph)
    set s3 := findStateIdxList states3List (canonProjIntP 3 v)
    have hs3_lt : s3 < 6 := len3_eq ▸ hs3.1
    have hrow := List.all_eq_true.mp hchk.2 s3 (List.mem_range.mpr hs3_lt)
    simp only [Bool.and_eq_true] at hrow
    obtain ⟨oi, w', _, hcch, hww, _, hws, hoth, _⟩ :=
      jump_step_soundP (p := 3) (by decide) ops3_validP states3_validP hs3.1 hrow.1
        n v hweyl hsph (stateValid513_ndvd (Or.inl rfl) hvq) hs3.2
    have h5 := hoth 5 (by decide) (by decide) (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inl rfl)) hvq v hsph))
    have h13 := hoth 13 (by decide) (by decide) (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inr rfl)) hvq v hsph))
    rw [hv5] at h5; rw [hv13] at h13
    have hall := List.all_eq_true.mp hrow.2 oi hcch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    have hn5 := findStateIdxList_sound (p := 5) (by decide) states5_completeFast w' (stateValid513_res (Or.inr (Or.inl rfl)) hvq w' hws)
    have hn13 := findStateIdxList_sound (p := 13) (by decide) states13_completeFast w' (stateValid513_res (Or.inr (Or.inr rfl)) hvq w' hws)
    have he5 : findStateIdxList states5List (canonProjIntP 5 w') = nextIdxList 5 states5List ops3List oi (ops.getD s3 0) (states5List.getD s5 zeroStateData).sigma := by rw [h5]; rfl
    have he13 : findStateIdxList states13List (canonProjIntP 13 w') = nextIdxList 13 states13List ops3List oi (ops.getD s3 0) (states13List.getD s13 zeroStateData).sigma := by rw [h13]; rfl
    exact hpred _ _ hall.1.1 hall.1.2 hall.2 w' hww hws (he5 ▸ hn5.2) (he13 ▸ hn13.2)

/-! #### Tier 1: Operator-Bitmask Decoupled Escape (`dec`) -/

def checkOpEscapes (_p : ℕ) (ops : List OpData) (inWStar : ℕ → ℕ → Bool) (s5 s13 opk : ℕ) : Bool :=
  let st5 := states5List.getD s5 zeroStateData
  let st13 := states13List.getD s13 zeroStateData
  opk < ops.length &&
  (ops.getD opk zeroOpData).cch.all fun oi =>
    let n5 := nextIdxList 5 states5List ops oi opk st5.sigma
    let n13 := nextIdxList 13 states13List ops oi opk st13.sigma
    n5 < 15 && n13 < 91 && inWStar n5 n13

theorem killer_dec_sound {p : ℕ} {ops : List OpData} {sts : List StateData} {inWStar : ℕ → ℕ → Bool}
    {s5 s13 sk opk n : ℕ}
    (hp : isExtSplitPrime p = true) (hp5 : p ≠ 5) (hp13 : p ≠ 13)
    (hops : ops.all (checkOpValid p) = true) (hsts : sts.all (checkStateValid p ops) = true)
    (hwstar : ∀ a b, a < 15 → b < 91 → inWStar a b = true → ∀ w : ℤ × ℤ × ℤ,
      (0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjIntP 5 w = (states5List.getD a zeroStateData).sigma →
      canonProjIntP 13 w = (states13List.getD b zeroStateData).sigma → Conjecture5At 3 n)
    (hsk : sk < sts.length)
    (hop_mem : ((sts.getD sk zeroStateData).op0 == opk || (sts.getD sk zeroStateData).op1 == opk) = true)
    (hesc : checkOpEscapes p ops inWStar s5 s13 opk = true)
    (hvq : stateValid513 n) (hresP : validResQ p (2 * (6 * n + 1)) = true)
    (v : ℤ × ℤ × ℤ) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)
    (hv13 : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma)
    (hvk : canonProjIntP p v = (sts.getD sk zeroStateData).sigma) :
    Conjecture5At 3 n := by
  simp only [checkOpEscapes, Bool.and_eq_true] at hesc
  obtain ⟨oi, w', _, hcch, hww, _, hws, hoth, _⟩ :=
    jump_step_soundP hp hops hsts hsk hop_mem n v hweyl hsph (ndvd_of_validResQ hp hresP) hvk
  have h5 := hoth 5 (by decide) hp5.symm (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inl rfl)) hvq v hsph))
  have h13 := hoth 13 (by decide) hp13.symm (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inr rfl)) hvq v hsph))
  rw [hv5] at h5; rw [hv13] at h13
  have hall := List.all_eq_true.mp hesc.2 oi hcch
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  have hn5 := findStateIdxList_sound (p := 5) (by decide) states5_completeFast w' (stateValid513_res (Or.inr (Or.inl rfl)) hvq w' hws)
  have hn13 := findStateIdxList_sound (p := 13) (by decide) states13_completeFast w' (stateValid513_res (Or.inr (Or.inr rfl)) hvq w' hws)
  have he5 : findStateIdxList states5List (canonProjIntP 5 w') = nextIdxList 5 states5List ops oi opk (states5List.getD s5 zeroStateData).sigma := by rw [h5]; rfl
  have he13 : findStateIdxList states13List (canonProjIntP 13 w') = nextIdxList 13 states13List ops oi opk (states13List.getD s13 zeroStateData).sigma := by rw [h13]; rfl
  exact hwstar _ _ hall.1.1 hall.1.2 hall.2 w' hww hws (he5 ▸ hn5.2) (he13 ▸ hn13.2)

/-! #### Tier 2 & 3 & 4: Farkas Certificates (`f2`, `f3`, `fr3` — All Pure 2- & 3-Matrix Farkas) -/

structure Farkas2Cert where
  s5 : ℕ
  s13 : ℕ
  sk : ℕ
  ref2 : List (ℕ × ℕ × List (ℕ × ℕ))

def okOrWStar (opsP : List OpData) (inWStar : ℕ → ℕ → Bool) (s5 s13 opIdx oi : ℕ) : Bool :=
  let n5 := nextIdxList 5 states5List opsP oi opIdx (states5List.getD s5 zeroStateData).sigma
  let n13 := nextIdxList 13 states13List opsP oi opIdx (states13List.getD s13 zeroStateData).sigma
  n5 < 15 && n13 < 91 && inWStar n5 n13

def checkPairCover (ops : List OpData) (sts : List StateData) (inWStar : ℕ → ℕ → Bool)
    (s5 s13 sk : ℕ) (surv2 : List (ℕ × ℕ)) (ref2 : List (ℕ × ℕ × List (ℕ × ℕ))) : Bool :=
  let st := sts.getD sk zeroStateData
  let C1 := (ops.getD st.op0 zeroOpData).mat
  let C2 := (ops.getD st.op1 zeroOpData).mat
  sk < sts.length &&
  (ops.getD st.op0 zeroOpData).cch.all (fun o1 =>
    (ops.getD st.op1 zeroOpData).cch.all (fun o2 =>
      okOrWStar ops inWStar s5 s13 st.op0 o1 ||
      okOrWStar ops inWStar s5 s13 st.op1 o2 ||
      surv2.contains (o1, o2) ||
      ref2.any (fun r => Nat.beq r.1 o1 && Nat.beq r.2.1 o2))) &&
  ref2.all (fun r =>
    r.1 < 48 && r.2.1 < 48 &&
    checkFarkas (tWalls ++ smWalls (o3zMat r.1) C1 ++ smWalls (o3zMat r.2.1) C2) r.2.2)

private lemma pair_cover_elim {p : ℕ} {ops : List OpData} {sts : List StateData} {inWStar : ℕ → ℕ → Bool}
    {s5 s13 sk n : ℕ} {surv2 : List (ℕ × ℕ)} {ref2 : List (ℕ × ℕ × List (ℕ × ℕ))}
    (hp : isExtSplitPrime p = true) (hp5 : p ≠ 5) (hp13 : p ≠ 13)
    (hops : ops.all (checkOpValid p) = true) (hsts : sts.all (checkStateValid p ops) = true)
    (hwstar : ∀ a b, a < 15 → b < 91 → inWStar a b = true → ∀ w : ℤ × ℤ × ℤ,
      (0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjIntP 5 w = (states5List.getD a zeroStateData).sigma →
      canonProjIntP 13 w = (states13List.getD b zeroStateData).sigma → Conjecture5At 3 n)
    (hchk : checkPairCover ops sts inWStar s5 s13 sk surv2 ref2 = true)
    (hvq : stateValid513 n) (hresP : validResQ p (2 * (6 * n + 1)) = true)
    (v : ℤ × ℤ × ℤ) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)
    (hv13 : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma)
    (hvk : canonProjIntP p v = (sts.getD sk zeroStateData).sigma) :
    Conjecture5At 3 n ∨
    ∃ o1 o2 : ℕ, (o1, o2) ∈ surv2 ∧
      (let mw := matApply (o3zMat o1) (matApply (ops.getD (sts.getD sk zeroStateData).op0 zeroOpData).mat v); 0 ≤ mw.2.2 ∧ mw.2.2 ≤ mw.2.1 ∧ mw.2.1 ≤ mw.1) ∧
      (let mw := matApply (o3zMat o2) (matApply (ops.getD (sts.getD sk zeroStateData).op1 zeroOpData).mat v); 0 ≤ mw.2.2 ∧ mw.2.2 ≤ mw.2.1 ∧ mw.2.1 ≤ mw.1) := by
  simp only [checkPairCover, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hsk, hcov⟩, href⟩
  set st := sts.getD sk zeroStateData
  have hndvd := ndvd_of_validResQ hp hresP
  have hhit_ws : ∀ (opIdx oi : ℕ) (w' : ℤ × ℤ × ℤ),
      (0 ≤ w'.2.2 ∧ w'.2.2 ≤ w'.2.1 ∧ w'.2.1 ≤ w'.1) →
      w'.1 ^ 2 + w'.2.1 ^ 2 + w'.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjIntP 5 w' = canonProjIntP 5 (matApply (matMul (o3zMat oi) (ops.getD opIdx zeroOpData).mat) (((states5List.getD s5 zeroStateData).sigma.1 : ℤ), ((states5List.getD s5 zeroStateData).sigma.2.1 : ℤ), ((states5List.getD s5 zeroStateData).sigma.2.2 : ℤ))) →
      canonProjIntP 13 w' = canonProjIntP 13 (matApply (matMul (o3zMat oi) (ops.getD opIdx zeroOpData).mat) (((states13List.getD s13 zeroStateData).sigma.1 : ℤ), ((states13List.getD s13 zeroStateData).sigma.2.1 : ℤ), ((states13List.getD s13 zeroStateData).sigma.2.2 : ℤ))) →
      okOrWStar ops inWStar s5 s13 opIdx oi = true → Conjecture5At 3 n := by
    intro opIdx oi w' hww hws h5 h13 hok
    simp only [okOrWStar, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hn5 := findStateIdxList_sound (p := 5) (by decide) states5_completeFast w' (stateValid513_res (Or.inr (Or.inl rfl)) hvq w' hws)
    have hn13 := findStateIdxList_sound (p := 13) (by decide) states13_completeFast w' (stateValid513_res (Or.inr (Or.inr rfl)) hvq w' hws)
    have he5 : findStateIdxList states5List (canonProjIntP 5 w') = nextIdxList 5 states5List ops oi opIdx (states5List.getD s5 zeroStateData).sigma := by rw [h5]; rfl
    have he13 : findStateIdxList states13List (canonProjIntP 13 w') = nextIdxList 13 states13List ops oi opIdx (states13List.getD s13 zeroStateData).sigma := by rw [h13]; rfl
    exact hwstar _ _ hok.1.1 hok.1.2 hok.2 w' hww hws (he5 ▸ hn5.2) (he13 ▸ hn13.2)
  obtain ⟨o1, w1, ho1, hcch1, hww1, hmw1, hws1, hoth1, _⟩ :=
    jump_step_soundP (opIdx := st.op0) hp hops hsts hsk (by simp [st]) n v hweyl hsph hndvd hvk
  obtain ⟨o2, w2, ho2, hcch2, hww2, hmw2, hws2, hoth2, _⟩ :=
    jump_step_soundP (opIdx := st.op1) hp hops hsts hsk (by simp [st]) n v hweyl hsph hndvd hvk
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp hcov o1 hcch1) o2 hcch2
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at hrow
  rcases hrow with ((hws_1 | hws_2) | hsurv) | ⟨r, hr_mem, hr1, hr2⟩
  · left
    have h5 := hoth1 5 (by decide) hp5.symm (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inl rfl)) hvq v hsph))
    have h13 := hoth1 13 (by decide) hp13.symm (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inr rfl)) hvq v hsph))
    rw [hv5] at h5; rw [hv13] at h13
    exact hhit_ws st.op0 o1 w1 hww1 hws1 h5 h13 hws_1
  · left
    have h5 := hoth2 5 (by decide) hp5.symm (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inl rfl)) hvq v hsph))
    have h13 := hoth2 13 (by decide) hp13.symm (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inr rfl)) hvq v hsph))
    rw [hv5] at h5; rw [hv13] at h13
    exact hhit_ws st.op1 o2 w2 hww2 hws2 h5 h13 hws_2
  · exact Or.inr ⟨o1, o2, hsurv, hmw1, hmw2⟩
  · exfalso
    have hfk := List.all_eq_true.mp href r hr_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfk
    rw [hr1, hr2] at hfk
    have hv1_pos : 1 ≤ v.1 := by
      by_contra hle; have hv0 : v.1 = 0 := by omega
      have ht0 : v.2.1 = 0 := by omega
      have hu0 : v.2.2 = 0 := by omega
      rw [hv0, ht0, hu0] at hsph; omega
    have hforms : ∀ f ∈ tWalls ++ smWalls (o3zMat o1) (ops.getD st.op0 zeroOpData).mat ++ smWalls (o3zMat o2) (ops.getD st.op1 zeroOpData).mat, 0 ≤ dot3 f v := by
      intro f hf
      rcases List.mem_append.mp hf with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact tWalls_nonneg v hweyl f h1
        · exact smWalls_nonneg _ _ v hmw1 f h2
      · exact smWalls_nonneg _ _ v hmw2 f h3
    exact farkas_impossible _ r.2.2 v hv1_pos (by omega) hweyl.1 hforms hfk.2

def checkFarkas2 (ops : List OpData) (sts : List StateData) (inWStar : ℕ → ℕ → Bool) (c : Farkas2Cert) : Bool :=
  checkPairCover ops sts inWStar c.s5 c.s13 c.sk [] c.ref2

theorem killer_f2_sound {p : ℕ} {ops : List OpData} {sts : List StateData} {inWStar : ℕ → ℕ → Bool}
    {c : Farkas2Cert} {n : ℕ}
    (hp : isExtSplitPrime p = true) (hp5 : p ≠ 5) (hp13 : p ≠ 13)
    (hops : ops.all (checkOpValid p) = true) (hsts : sts.all (checkStateValid p ops) = true)
    (hwstar : ∀ a b, a < 15 → b < 91 → inWStar a b = true → ∀ w : ℤ × ℤ × ℤ,
      (0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjIntP 5 w = (states5List.getD a zeroStateData).sigma →
      canonProjIntP 13 w = (states13List.getD b zeroStateData).sigma → Conjecture5At 3 n)
    (hchk : checkFarkas2 ops sts inWStar c = true)
    (hvq : stateValid513 n) (hresP : validResQ p (2 * (6 * n + 1)) = true)
    (v : ℤ × ℤ × ℤ) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjIntP 5 v = (states5List.getD c.s5 zeroStateData).sigma)
    (hv13 : canonProjIntP 13 v = (states13List.getD c.s13 zeroStateData).sigma)
    (hvk : canonProjIntP p v = (sts.getD c.sk zeroStateData).sigma) :
    Conjecture5At 3 n := by
  rcases pair_cover_elim hp hp5 hp13 hops hsts hwstar hchk hvq hresP v hweyl hsph hv5 hv13 hvk with h | ⟨_, _, hm, _⟩
  · exact h
  · cases hm

structure Farkas3Cert where
  s5 : ℕ
  s13 : ℕ
  sk : ℕ
  isA5 : Bool
  opX : ℕ
  surv2 : List (ℕ × ℕ)
  ref2 : List (ℕ × ℕ × List (ℕ × ℕ))
  ref3 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ))

def okA5Chamber (inWStar : ℕ → ℕ → Bool) (s5 s13 op5 ox : ℕ) : Bool :=
  let st5 := states5List.getD s5 zeroStateData
  let st13 := states13List.getD s13 zeroStateData
  let n13 := nextIdxList 13 states13List ops5List ox op5 st13.sigma
  (tangentLinePtsP 5 (ops5List.getD op5 zeroOpData) st5.sigma).all fun τ =>
    let n5 := nextSelfList 5 states5List ox τ
    n5 < 15 && n13 < 91 && inWStar n5 n13

def okB13Chamber (inWStar : ℕ → ℕ → Bool) (s5 s13 op13 ox : ℕ) : Bool :=
  let st5 := states5List.getD s5 zeroStateData
  let st13 := states13List.getD s13 zeroStateData
  let n5 := nextIdxList 5 states5List ops13List ox op13 st5.sigma
  (tangentLinePtsP 13 (ops13List.getD op13 zeroOpData) st13.sigma).all fun τ =>
    let n13 := nextSelfList 13 states13List ox τ
    n5 < 15 && n13 < 91 && inWStar n5 n13

def checkFarkas3 (ops : List OpData) (sts : List StateData) (inWStar : ℕ → ℕ → Bool) (c : Farkas3Cert) : Bool :=
  let st := sts.getD c.sk zeroStateData
  let C1 := (ops.getD st.op0 zeroOpData).mat
  let C2 := (ops.getD st.op1 zeroOpData).mat
  let Xmat := if c.isA5 then (ops5List.getD c.opX zeroOpData).mat else (ops13List.getD c.opX zeroOpData).mat
  let Xcch := if c.isA5 then (ops5List.getD c.opX zeroOpData).cch else (ops13List.getD c.opX zeroOpData).cch
  let Xok : ℕ → Bool := if c.isA5 then okA5Chamber inWStar c.s5 c.s13 c.opX else okB13Chamber inWStar c.s5 c.s13 c.opX
  let opXmem : Bool :=
    if c.isA5 then c.s5 < 15 && ((states5List.getD c.s5 zeroStateData).op0 == c.opX || (states5List.getD c.s5 zeroStateData).op1 == c.opX)
    else c.s13 < 91 && ((states13List.getD c.s13 zeroStateData).op0 == c.opX || (states13List.getD c.s13 zeroStateData).op1 == c.opX)
  opXmem &&
  checkPairCover ops sts inWStar c.s5 c.s13 c.sk c.surv2 c.ref2 &&
  c.surv2.all (fun (o1, o2) =>
    Xcch.all (fun ox =>
      Xok ox || c.ref3.any (fun r => Nat.beq r.1 o1 && Nat.beq r.2.1 o2 && Nat.beq r.2.2.1 ox))) &&
  c.ref3.all (fun r =>
    r.1 < 48 && r.2.1 < 48 && r.2.2.1 < 48 &&
    checkFarkas (tWalls ++ smWalls (o3zMat r.1) C1 ++ smWalls (o3zMat r.2.1) C2 ++ smWalls (o3zMat r.2.2.1) Xmat) r.2.2.2)

theorem killer_f3_sound {p : ℕ} {ops : List OpData} {sts : List StateData} {inWStar : ℕ → ℕ → Bool}
    {c : Farkas3Cert} {n : ℕ}
    (hp : isExtSplitPrime p = true) (hp5 : p ≠ 5) (hp13 : p ≠ 13)
    (hops : ops.all (checkOpValid p) = true) (hsts : sts.all (checkStateValid p ops) = true)
    (hwstar : ∀ a b, a < 15 → b < 91 → inWStar a b = true → ∀ w : ℤ × ℤ × ℤ,
      (0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjIntP 5 w = (states5List.getD a zeroStateData).sigma →
      canonProjIntP 13 w = (states13List.getD b zeroStateData).sigma → Conjecture5At 3 n)
    (hchk : checkFarkas3 ops sts inWStar c = true)
    (hvq : stateValid513 n) (hresP : validResQ p (2 * (6 * n + 1)) = true)
    (v : ℤ × ℤ × ℤ) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjIntP 5 v = (states5List.getD c.s5 zeroStateData).sigma)
    (hv13 : canonProjIntP 13 v = (states13List.getD c.s13 zeroStateData).sigma)
    (hvk : canonProjIntP p v = (sts.getD c.sk zeroStateData).sigma) :
    Conjecture5At 3 n := by
  simp only [checkFarkas3, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hopXm, hpair⟩, hcov3⟩, href3⟩
  rcases pair_cover_elim hp hp5 hp13 hops hsts hwstar hpair hvq hresP v hweyl hsph hv5 hv13 hvk with h | ⟨o1, o2, hsurv, hmw1, hmw2⟩
  · exact h
  · have hv1_pos : 1 ≤ v.1 := by
      by_contra hle; have hv0 : v.1 = 0 := by omega
      have ht0 : v.2.1 = 0 := by omega
      have hu0 : v.2.2 = 0 := by omega
      rw [hv0, ht0, hu0] at hsph; omega
    cases hA : c.isA5
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hopXm hcov3 href3
      obtain ⟨ox, wx, _, hcchx, hwwx, hmwx, hwsx, hothx, τ, hτ, _, hτeq⟩ :=
        jump_step_soundP (p := 13) (by decide) ops13_validP states13_validP (len13_eq ▸ hopXm.1) hopXm.2
          n v hweyl hsph (stateValid513_ndvd (Or.inr (Or.inr rfl)) hvq) hv13
      have hrow := List.all_eq_true.mp (List.all_eq_true.mp hcov3 (o1, o2) hsurv) ox hcchx
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at hrow
      rcases hrow with hokx | ⟨r, hr_mem, ⟨hr1, hr2⟩, hr3⟩
      · have h5 := hothx 5 (by decide) (by decide) (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inl rfl)) hvq v hsph))
        rw [hv5] at h5
        have hall := List.all_eq_true.mp hokx τ hτ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
        have hn5 := findStateIdxList_sound (p := 5) (by decide) states5_completeFast wx (stateValid513_res (Or.inr (Or.inl rfl)) hvq wx hwsx)
        have hn13 := findStateIdxList_sound (p := 13) (by decide) states13_completeFast wx (stateValid513_res (Or.inr (Or.inr rfl)) hvq wx hwsx)
        have he5 : findStateIdxList states5List (canonProjIntP 5 wx) = nextIdxList 5 states5List ops13List ox c.opX (states5List.getD c.s5 zeroStateData).sigma := by rw [h5]; rfl
        have he13 : findStateIdxList states13List (canonProjIntP 13 wx) = nextSelfList 13 states13List ox τ := by rw [hτeq]; rfl
        exact hwstar _ _ hall.1.1 hall.1.2 hall.2 wx hwwx hwsx (he5 ▸ hn5.2) (he13 ▸ hn13.2)
      · exfalso
        have hfk := List.all_eq_true.mp href3 r hr_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfk
        rw [hr1, hr2, hr3] at hfk
        have hforms : ∀ f ∈ tWalls ++ smWalls (o3zMat o1) (ops.getD (sts.getD c.sk zeroStateData).op0 zeroOpData).mat ++
            smWalls (o3zMat o2) (ops.getD (sts.getD c.sk zeroStateData).op1 zeroOpData).mat ++
            smWalls (o3zMat ox) (ops13List.getD c.opX zeroOpData).mat, 0 ≤ dot3 f v := by
          intro f hf
          rcases List.mem_append.mp hf with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact tWalls_nonneg v hweyl f h1
              · exact smWalls_nonneg _ _ v hmw1 f h2
            · exact smWalls_nonneg _ _ v hmw2 f h3
          · exact smWalls_nonneg _ _ v hmwx f h4
        exact farkas_impossible _ r.2.2.2 v hv1_pos (by omega) hweyl.1 hforms hfk.2
    · simp only [hA, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hopXm hcov3 href3
      obtain ⟨ox, wx, _, hcchx, hwwx, hmwx, hwsx, hothx, τ, hτ, _, hτeq⟩ :=
        jump_step_soundP (p := 5) (by decide) ops5_validP states5_validP (len5_eq ▸ hopXm.1) hopXm.2
          n v hweyl hsph (stateValid513_ndvd (Or.inr (Or.inl rfl)) hvq) hv5
      have hrow := List.all_eq_true.mp (List.all_eq_true.mp hcov3 (o1, o2) hsurv) ox hcchx
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at hrow
      rcases hrow with hokx | ⟨r, hr_mem, ⟨hr1, hr2⟩, hr3⟩
      · have h13 := hothx 13 (by decide) (by decide) (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inr rfl)) hvq v hsph))
        rw [hv13] at h13
        have hall := List.all_eq_true.mp hokx τ hτ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
        have hn5 := findStateIdxList_sound (p := 5) (by decide) states5_completeFast wx (stateValid513_res (Or.inr (Or.inl rfl)) hvq wx hwsx)
        have hn13 := findStateIdxList_sound (p := 13) (by decide) states13_completeFast wx (stateValid513_res (Or.inr (Or.inr rfl)) hvq wx hwsx)
        have he5 : findStateIdxList states5List (canonProjIntP 5 wx) = nextSelfList 5 states5List ox τ := by rw [hτeq]; rfl
        have he13 : findStateIdxList states13List (canonProjIntP 13 wx) = nextIdxList 13 states13List ops5List ox c.opX (states13List.getD c.s13 zeroStateData).sigma := by rw [h13]; rfl
        exact hwstar _ _ hall.1.1 hall.1.2 hall.2 wx hwwx hwsx (he5 ▸ hn5.2) (he13 ▸ hn13.2)
      · exfalso
        have hfk := List.all_eq_true.mp href3 r hr_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfk
        rw [hr1, hr2, hr3] at hfk
        have hforms : ∀ f ∈ tWalls ++ smWalls (o3zMat o1) (ops.getD (sts.getD c.sk zeroStateData).op0 zeroOpData).mat ++
            smWalls (o3zMat o2) (ops.getD (sts.getD c.sk zeroStateData).op1 zeroOpData).mat ++
            smWalls (o3zMat ox) (ops5List.getD c.opX zeroOpData).mat, 0 ≤ dot3 f v := by
          intro f hf
          rcases List.mem_append.mp hf with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact tWalls_nonneg v hweyl f h1
              · exact smWalls_nonneg _ _ v hmw1 f h2
            · exact smWalls_nonneg _ _ v hmw2 f h3
          · exact smWalls_nonneg _ _ v hmwx f h4
        exact farkas_impossible _ r.2.2.2 v hv1_pos (by omega) hweyl.1 hforms hfk.2

structure R3BranchCert where
  s3 : ℕ
  opR : ℕ
  ref3 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ))

structure FarkasR3Cert where
  s5 : ℕ
  s13 : ℕ
  sk : ℕ
  surv2 : List (ℕ × ℕ)
  ref2 : List (ℕ × ℕ × List (ℕ × ℕ))
  branches : List R3BranchCert

def checkFarkasR3 (ops : List OpData) (sts : List StateData) (inWStar : ℕ → ℕ → Bool) (c : FarkasR3Cert) : Bool :=
  let st := sts.getD c.sk zeroStateData
  let C1 := (ops.getD st.op0 zeroOpData).mat
  let C2 := (ops.getD st.op1 zeroOpData).mat
  checkPairCover ops sts inWStar c.s5 c.s13 c.sk c.surv2 c.ref2 &&
  Nat.beq c.branches.length 6 &&
  (List.range 6).all fun s3 =>
    let br := c.branches.getD s3 ⟨0, 0, []⟩
    let st3 := states3List.getD s3 zeroStateData
    let Rmat := (ops3List.getD br.opR zeroOpData).mat
    Nat.beq br.s3 s3 &&
    (st3.op0 == br.opR || st3.op1 == br.opR) &&
    c.surv2.all (fun (o1, o2) =>
      (ops3List.getD br.opR zeroOpData).cch.all (fun orx =>
        okOrWStar ops3List inWStar c.s5 c.s13 br.opR orx ||
        br.ref3.any (fun r => Nat.beq r.1 o1 && Nat.beq r.2.1 o2 && Nat.beq r.2.2.1 orx))) &&
    br.ref3.all (fun r =>
      r.1 < 48 && r.2.1 < 48 && r.2.2.1 < 48 &&
      checkFarkas (tWalls ++ smWalls (o3zMat r.1) C1 ++ smWalls (o3zMat r.2.1) C2 ++ smWalls (o3zMat r.2.2.1) Rmat) r.2.2.2)

theorem killer_fr3_sound {p : ℕ} {ops : List OpData} {sts : List StateData} {inWStar : ℕ → ℕ → Bool}
    {c : FarkasR3Cert} {n : ℕ}
    (hp : isExtSplitPrime p = true) (hp5 : p ≠ 5) (hp13 : p ≠ 13)
    (hops : ops.all (checkOpValid p) = true) (hsts : sts.all (checkStateValid p ops) = true)
    (hwstar : ∀ a b, a < 15 → b < 91 → inWStar a b = true → ∀ w : ℤ × ℤ × ℤ,
      (0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjIntP 5 w = (states5List.getD a zeroStateData).sigma →
      canonProjIntP 13 w = (states13List.getD b zeroStateData).sigma → Conjecture5At 3 n)
    (hchk : checkFarkasR3 ops sts inWStar c = true)
    (hvq : stateValid513 n) (hresP : validResQ p (2 * (6 * n + 1)) = true)
    (v : ℤ × ℤ × ℤ) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjIntP 5 v = (states5List.getD c.s5 zeroStateData).sigma)
    (hv13 : canonProjIntP 13 v = (states13List.getD c.s13 zeroStateData).sigma)
    (hvk : canonProjIntP p v = (sts.getD c.sk zeroStateData).sigma) :
    Conjecture5At 3 n := by
  simp only [checkFarkasR3, Bool.and_eq_true, Nat.beq_eq] at hchk
  rcases hchk with ⟨⟨hpair, _⟩, hbrs⟩
  rcases pair_cover_elim hp hp5 hp13 hops hsts hwstar hpair hvq hresP v hweyl hsph hv5 hv13 hvk with h | ⟨o1, o2, hsurv, hmw1, hmw2⟩
  · exact h
  · have hv1_pos : 1 ≤ v.1 := by
      by_contra hle; have hv0 : v.1 = 0 := by omega
      have ht0 : v.2.1 = 0 := by omega
      have hu0 : v.2.2 = 0 := by omega
      rw [hv0, ht0, hu0] at hsph; omega
    have hs3 := findStateIdxList_sound (p := 3) (by decide) states3_completeFast v (stateValid513_res (Or.inl rfl) hvq v hsph)
    set s3 := findStateIdxList states3List (canonProjIntP 3 v)
    have hs3_lt : s3 < 6 := len3_eq ▸ hs3.1
    have hbr := List.all_eq_true.mp hbrs s3 (List.mem_range.mpr hs3_lt)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hbr
    rcases hbr with ⟨⟨⟨_, hopRm⟩, hcovr⟩, hrefr⟩
    set br := c.branches.getD s3 ⟨0, 0, []⟩
    obtain ⟨orx, wr, _, hcchr, hwwr, hmwr, hwsr, hothr, _⟩ :=
      jump_step_soundP (p := 3) (by decide) ops3_validP states3_validP hs3.1 hopRm
        n v hweyl hsph (stateValid513_ndvd (Or.inl rfl) hvq) hs3.2
    have hrow := List.all_eq_true.mp (List.all_eq_true.mp hcovr (o1, o2) hsurv) orx hcchr
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at hrow
    rcases hrow with hokr | ⟨r, hr_mem, ⟨hr1, hr2⟩, hr3⟩
    · have h5 := hothr 5 (by decide) (by decide) (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inl rfl)) hvq v hsph))
      have h13 := hothr 13 (by decide) (by decide) (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inr rfl)) hvq v hsph))
      rw [hv5] at h5; rw [hv13] at h13
      simp only [okOrWStar, Bool.and_eq_true, decide_eq_true_eq] at hokr
      have hn5 := findStateIdxList_sound (p := 5) (by decide) states5_completeFast wr (stateValid513_res (Or.inr (Or.inl rfl)) hvq wr hwsr)
      have hn13 := findStateIdxList_sound (p := 13) (by decide) states13_completeFast wr (stateValid513_res (Or.inr (Or.inr rfl)) hvq wr hwsr)
      have he5 : findStateIdxList states5List (canonProjIntP 5 wr) = nextIdxList 5 states5List ops3List orx br.opR (states5List.getD c.s5 zeroStateData).sigma := by rw [h5]; rfl
      have he13 : findStateIdxList states13List (canonProjIntP 13 wr) = nextIdxList 13 states13List ops3List orx br.opR (states13List.getD c.s13 zeroStateData).sigma := by rw [h13]; rfl
      exact hwstar _ _ hokr.1.1 hokr.1.2 hokr.2 wr hwwr hwsr (he5 ▸ hn5.2) (he13 ▸ hn13.2)
    · exfalso
      have hfk := List.all_eq_true.mp hrefr r hr_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfk
      rw [hr1, hr2, hr3] at hfk
      have hforms : ∀ f ∈ tWalls ++ smWalls (o3zMat o1) (ops.getD (sts.getD c.sk zeroStateData).op0 zeroOpData).mat ++
          smWalls (o3zMat o2) (ops.getD (sts.getD c.sk zeroStateData).op1 zeroOpData).mat ++
          smWalls (o3zMat orx) (ops3List.getD br.opR zeroOpData).mat, 0 ≤ dot3 f v := by
        intro f hf
        rcases List.mem_append.mp hf with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact tWalls_nonneg v hweyl f h1
            · exact smWalls_nonneg _ _ v hmw1 f h2
          · exact smWalls_nonneg _ _ v hmw2 f h3
        · exact smWalls_nonneg _ _ v hmwr f h4
      exact farkas_impossible _ r.2.2.2 v hv1_pos (by omega) hweyl.1 hforms hfk.2

/-! #### Tier 5: Single-Wave Fixed-Point Escape (`it1`) -/

structure It1Cert where
  s5 : ℕ
  s13 : ℕ
  sk : ℕ
  opk : ℕ

def checkIt1Avoid (p : ℕ) (ops : List OpData) (sts : List StateData) (inWStar : ℕ → ℕ → Bool)
    (avoid : List (ℕ × ℕ × ℕ)) (c : It1Cert) : Bool :=
  let st5 := states5List.getD c.s5 zeroStateData
  let st13 := states13List.getD c.s13 zeroStateData
  let stk := sts.getD c.sk zeroStateData
  c.sk < sts.length &&
  (stk.op0 == c.opk || stk.op1 == c.opk) &&
  (ops.getD c.opk zeroOpData).cch.all fun oi =>
    let n5 := nextIdxList 5 states5List ops oi c.opk st5.sigma
    let n13 := nextIdxList 13 states13List ops oi c.opk st13.sigma
    (n5 < 15 && n13 < 91 && inWStar n5 n13) ||
    (tangentLinePtsP p (ops.getD c.opk zeroOpData) stk.sigma).all fun τ =>
      let nk := nextSelfList p sts oi τ
      n5 < 15 && n13 < 91 && nk < sts.length && !avoid.contains (n5, n13, nk)

theorem killer_it1_sound {p : ℕ} {ops : List OpData} {sts : List StateData} {inWStar : ℕ → ℕ → Bool}
    {avoid : List (ℕ × ℕ × ℕ)} {c : It1Cert} {n : ℕ}
    (hp : isExtSplitPrime p = true) (hp5 : p ≠ 5) (hp13 : p ≠ 13)
    (hops : ops.all (checkOpValid p) = true) (hsts : sts.all (checkStateValid p ops) = true)
    (hcomp : checkStatesCompleteFast p sts = true)
    (hwstar : ∀ a b, a < 15 → b < 91 → inWStar a b = true → ∀ w : ℤ × ℤ × ℤ,
      (0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjIntP 5 w = (states5List.getD a zeroStateData).sigma →
      canonProjIntP 13 w = (states13List.getD b zeroStateData).sigma → Conjecture5At 3 n)
    (hnon_avoid : ∀ a b k, a < 15 → b < 91 → k < sts.length → (a, b, k) ∉ avoid → ∀ w : ℤ × ℤ × ℤ,
      (0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjIntP 5 w = (states5List.getD a zeroStateData).sigma →
      canonProjIntP 13 w = (states13List.getD b zeroStateData).sigma →
      canonProjIntP p w = (sts.getD k zeroStateData).sigma → Conjecture5At 3 n)
    (hchk : checkIt1Avoid p ops sts inWStar avoid c = true)
    (hvq : stateValid513 n) (hresP : validResQ p (2 * (6 * n + 1)) = true)
    (v : ℤ × ℤ × ℤ) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjIntP 5 v = (states5List.getD c.s5 zeroStateData).sigma)
    (hv13 : canonProjIntP 13 v = (states13List.getD c.s13 zeroStateData).sigma)
    (hvk : canonProjIntP p v = (sts.getD c.sk zeroStateData).sigma) :
    Conjecture5At 3 n := by
  simp only [checkIt1Avoid, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hsk, hopm⟩, hcchk⟩
  obtain ⟨oi, w', _, hcch, hww, _, hws, hoth, τ, hτ, _, hτeq⟩ :=
    jump_step_soundP hp hops hsts hsk hopm n v hweyl hsph (ndvd_of_validResQ hp hresP) hvk
  have h5 := hoth 5 (by decide) hp5.symm (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inl rfl)) hvq v hsph))
  have h13 := hoth 13 (by decide) hp13.symm (canonProjIntP_ne_zero_of_res (by decide) v (stateValid513_res (Or.inr (Or.inr rfl)) hvq v hsph))
  rw [hv5] at h5; rw [hv13] at h13
  have hn5 := findStateIdxList_sound (p := 5) (by decide) states5_completeFast w' (stateValid513_res (Or.inr (Or.inl rfl)) hvq w' hws)
  have hn13 := findStateIdxList_sound (p := 13) (by decide) states13_completeFast w' (stateValid513_res (Or.inr (Or.inr rfl)) hvq w' hws)
  have hnk := findStateIdxList_sound hp hcomp w' (sphere_res_of_mod hp w' hws hresP)
  have he5 : findStateIdxList states5List (canonProjIntP 5 w') = nextIdxList 5 states5List ops oi c.opk (states5List.getD c.s5 zeroStateData).sigma := by rw [h5]; rfl
  have he13 : findStateIdxList states13List (canonProjIntP 13 w') = nextIdxList 13 states13List ops oi c.opk (states13List.getD c.s13 zeroStateData).sigma := by rw [h13]; rfl
  have hek : findStateIdxList sts (canonProjIntP p w') = nextSelfList p sts oi τ := by rw [hτeq]; rfl
  have hrow := List.all_eq_true.mp hcchk oi hcch
  simp only [Bool.or_eq_true] at hrow
  rcases hrow with hws_ok | hav_all
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hws_ok
    exact hwstar _ _ hws_ok.1.1 hws_ok.1.2 hws_ok.2 w' hww hws (he5 ▸ hn5.2) (he13 ▸ hn13.2)
  · have hτok := List.all_eq_true.mp hav_all τ hτ
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hτok
    have hnot : (nextIdxList 5 states5List ops oi c.opk (states5List.getD c.s5 zeroStateData).sigma,
                 nextIdxList 13 states13List ops oi c.opk (states13List.getD c.s13 zeroStateData).sigma,
                 nextSelfList p sts oi τ) ∉ avoid := by
      intro hmem
      have : avoid.contains _ = true := List.contains_iff_mem.mpr hmem
      rw [hτok.2] at this; exact Bool.false_ne_true this
    exact hnon_avoid _ _ _ hτok.1.1.1 hτok.1.1.2 hτok.1.2 hnot w' hww hws (he5 ▸ hn5.2) (he13 ▸ hn13.2) (hek ▸ hnk.2)

end OeisA160324.SplitWalk513
