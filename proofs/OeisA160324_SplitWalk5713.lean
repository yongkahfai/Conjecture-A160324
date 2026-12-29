module

public import OeisA160324_SplitWalkCore
public import OeisA160324_SplitWalkW4_S1
public import OeisA160324_SplitWalkW4_S2
public import OeisA160324_SplitWalkW4_S3
public import OeisA160324_SplitWalkW4_S4
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Phase 8 (`v7.0`) — Split-Prime Same-Sphere Walk Theorem on `{5, 7, 13}`

Proves unconditionally (zero `sorry`, zero `native_decide`, standard Lean axioms only):
- `OeisA160324.conjecture5_m3_split_5_7_13` (`36 / 455 ≈ 7.912%` of all `ℕ`, `r = 0`),
- `OeisA160324.conjecture1_split_5_7_13` (`0 < a n` on the same `36 / 455` class),
- `OeisA160324.conjecture1_infinitely_many_primes` (infinitely many primes `6n + 1` with `0 < a n`).
-/

@[expose] public section

namespace OeisA160324.SplitWalk5713

/-! ### Section 1: Generic Decoupled & Multi-Matrix Jump Helpers -/

def nextStateIdx (q p oi opIdx sIdx : ℕ) : ℕ :=
  let sq := (stateData q sIdx).sigma
  let img := canonProjInt q (matApply (matMul (o3zMat oi) (opMat p opIdx)) ((sq.1 : ℤ), (sq.2.1 : ℤ), (sq.2.2 : ℤ)))
  findStateIdx q img

def nextSelfIdx (p oi : ℕ) (τ : ℕ × ℕ × ℕ) : ℕ :=
  let img := canonProjInt p (matApply (o3zMat oi) ((τ.1 : ℤ), (τ.2.1 : ℤ), (τ.2.2 : ℤ)))
  findStateIdx p img

private lemma findIdx_sat {α : Type} (l : List α) (p : α → Bool) (h : ∃ x ∈ l, p x = true) :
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

lemma findStateIdx_sound {q : ℕ} (hq : isSplitPrime q = true) (v : ℤ × ℤ × ℤ)
    (hres : validSphereRes q ((v.1 % q).toNat) ((v.2.1 % q).toNat) ((v.2.2 % q).toNat) = true) :
    findStateIdx q (canonProjInt q v) < (statesOf q).length ∧
    canonProjInt q v = (stateData q (findStateIdx q (canonProjInt q v))).sigma := by
  obtain ⟨k, hk, heq⟩ := exists_state_of_sphere hq v hres
  have hmem : ∃ st ∈ statesOf q, (st.sigma == canonProjInt q v) = true := by
    refine ⟨(statesOf q)[k], List.getElem_mem hk, ?_⟩
    rw [beq_iff_eq]
    have hkd : stateData q k = (statesOf q)[k] := by unfold stateData; exact List.getD_eq_getElem _ _ hk
    rw [← hkd]; exact heq.symm
  obtain ⟨hlt, hspec⟩ := findIdx_sat (statesOf q) (fun st => st.sigma == canonProjInt q v) hmem
  change findStateIdx q (canonProjInt q v) < (statesOf q).length ∧ _
  refine ⟨hlt, ?_⟩
  rw [beq_iff_eq] at hspec
  unfold stateData findStateIdx; rw [List.getD_eq_getElem _ _ hlt]
  exact hspec.symm

lemma validSphereRes_of_sphere {q : ℕ} (hq : isSplitPrime q = true) (n : ℕ) (v : ℤ × ℤ × ℤ)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hres : match q with
      | 3 => (6 * n + 1) % 3 = 1
      | 5 => (6 * n + 1) % 5 = 2 ∨ (6 * n + 1) % 5 = 3
      | 7 => (6 * n + 1) % 7 = 3 ∨ (6 * n + 1) % 7 = 5 ∨ (6 * n + 1) % 7 = 6
      | 13 => (6 * n + 1) % 13 = 2 ∨ (6 * n + 1) % 13 = 5 ∨ (6 * n + 1) % 13 = 6 ∨
              (6 * n + 1) % 13 = 7 ∨ (6 * n + 1) % 13 = 8 ∨ (6 * n + 1) % 13 = 11
      | _ => False) :
    validSphereRes q ((v.1 % q).toNat) ((v.2.1 % q).toNat) ((v.2.2 % q).toNat) = true := by
  have hmod : ∀ (m : ℕ), 0 < m → ((v.1 % (m : ℤ)).toNat * (v.1 % (m : ℤ)).toNat +
      (v.2.1 % (m : ℤ)).toNat * (v.2.1 % (m : ℤ)).toNat +
      (v.2.2 % (m : ℤ)).toNat * (v.2.2 % (m : ℤ)).toNat) % m = (2 * (6 * n + 1)) % m := by
    intro m hm
    have h1 := int_mod_toNat_cast hm v.1
    have h2 := int_mod_toNat_cast hm v.2.1
    have h3 := int_mod_toNat_cast hm v.2.2
    have hz : (((v.1 % (m : ℤ)).toNat * (v.1 % (m : ℤ)).toNat +
        (v.2.1 % (m : ℤ)).toNat * (v.2.1 % (m : ℤ)).toNat +
        (v.2.2 % (m : ℤ)).toNat * (v.2.2 % (m : ℤ)).toNat : ℕ) : ℤ) % m = ((2 * (6 * n + 1) : ℕ) : ℤ) % m := by
      push_cast; rw [h1, h2, h3]
      have hcast : ((2 * (6 * n + 1) : ℕ) : ℤ) = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 := by push_cast; linarith
      rw [show (2 * (6 * (n : ℤ) + 1) : ℤ) = ((2 * (6 * n + 1) : ℕ) : ℤ) by push_cast; ring, hcast]
      simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]
    exact_mod_cast hz
  simp only [isSplitPrime, Bool.or_eq_true, beq_iff_eq] at hq
  rcases hq with ((rfl | rfl) | rfl) | rfl
  · have hm := hmod 3 (by norm_num); simp only [validSphereRes]; rw [hm]; rw [show 2 * (6 * n + 1) % 3 = 2 by omega]; decide
  · have hm := hmod 5 (by norm_num); simp only [validSphereRes]; rw [hm]
    rcases hres with h | h
    · rw [show 2 * (6 * n + 1) % 5 = 4 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 5 = 1 by omega]; decide
  · have hm := hmod 7 (by norm_num); simp only [validSphereRes]; rw [hm]
    rcases hres with h | h | h
    · rw [show 2 * (6 * n + 1) % 7 = 6 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 7 = 3 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 7 = 5 by omega]; decide
  · have hm := hmod 13 (by norm_num); simp only [validSphereRes]; rw [hm]
    rcases hres with h | h | h | h | h | h
    · rw [show 2 * (6 * n + 1) % 13 = 4 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 10 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 12 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 1 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 3 by omega]; decide
    · rw [show 2 * (6 * n + 1) % 13 = 9 by omega]; decide

def stateValidQ (n : ℕ) : Prop :=
  (6 * n + 1) % 3 = 1 ∧
  ((6 * n + 1) % 5 = 2 ∨ (6 * n + 1) % 5 = 3) ∧
  ((6 * n + 1) % 7 = 3 ∨ (6 * n + 1) % 7 = 5 ∨ (6 * n + 1) % 7 = 6) ∧
  ((6 * n + 1) % 13 = 2 ∨ (6 * n + 1) % 13 = 5 ∨ (6 * n + 1) % 13 = 6 ∨
   (6 * n + 1) % 13 = 7 ∨ (6 * n + 1) % 13 = 8 ∨ (6 * n + 1) % 13 = 11)

lemma stateValidQ_ndvd {p n : ℕ} (hp : isSplitPrime p = true) (hv : stateValidQ n) :
    ¬ (p : ℤ) ∣ 2 * (6 * (n : ℤ) + 1) := by
  rcases hv with ⟨h3, h5, h7, h13⟩
  intro hdvd
  have hnat : p ∣ 2 * (6 * n + 1) := Int.natCast_dvd_natCast.mp (by push_cast; exact hdvd)
  have hmod0 : (2 * (6 * n + 1)) % p = 0 := Nat.mod_eq_zero_of_dvd hnat
  simp only [isSplitPrime, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with ((rfl | rfl) | rfl) | rfl
  · omega
  · rcases h5 with h | h <;> omega
  · rcases h7 with h | h | h <;> omega
  · rcases h13 with h | h | h | h | h | h <;> omega

lemma stateValidQ_res {q n : ℕ} (hq : isSplitPrime q = true) (hv : stateValidQ n) (v : ℤ × ℤ × ℤ)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1)) :
    validSphereRes q ((v.1 % q).toNat) ((v.2.1 % q).toNat) ((v.2.2 % q).toNat) = true := by
  rcases hv with ⟨h3, h5, h7, h13⟩
  refine validSphereRes_of_sphere hq n v hsph ?_
  simp only [isSplitPrime, Bool.or_eq_true, beq_iff_eq] at hq
  rcases hq with ((rfl | rfl) | rfl) | rfl
  · exact h3
  · exact h5
  · exact h7
  · exact h13

lemma stateValidQ_nonzero {q n : ℕ} (hq : isSplitPrime q = true) (hv : stateValidQ n) (v : ℤ × ℤ × ℤ)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1)) :
    canonProjInt q v ≠ (0, 0, 0) := by
  have hres := stateValidQ_res hq hv v hsph
  obtain ⟨idx, hidx, heq⟩ := exists_state_of_sphere hq v hres
  rw [heq]; exact state_sigma_ne_zero hq hidx

private lemma statesP_ok' {p : ℕ} (hp : isSplitPrime p = true) : checkStatesP p = true := by
  simp only [isSplitPrime, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with ((rfl | rfl) | rfl) | rfl
  · exact states3_valid
  · exact states5_valid
  · exact states7_valid
  · exact states13_valid

lemma op_div_sig_of_mem {p sIdx opIdx : ℕ} (hp : isSplitPrime p = true) (hs : sIdx < (statesOf p).length)
    (hmem : opIdx = (stateData p sIdx).op0 ∨ opIdx = (stateData p sIdx).op1) :
    opIdx < (opsOf p).length ∧
    (p : ℤ) ∣ (opMat p opIdx).s (stateData p sIdx).sigma.1 (stateData p sIdx).sigma.2.1 (stateData p sIdx).sigma.2.2 ∧
    (p : ℤ) ∣ (opMat p opIdx).t (stateData p sIdx).sigma.1 (stateData p sIdx).sigma.2.1 (stateData p sIdx).sigma.2.2 ∧
    (p : ℤ) ∣ (opMat p opIdx).u (stateData p sIdx).sigma.1 (stateData p sIdx).sigma.2.1 (stateData p sIdx).sigma.2.2 := by
  have hst := List.all_eq_true.mp (statesP_ok' hp) (stateData p sIdx) (by unfold stateData; rw [List.getD_eq_getElem _ _ hs]; exact List.getElem_mem hs)
  simp only [Bool.and_eq_true, decide_eq_true_eq, opDivsSig] at hst
  rcases hst with ⟨⟨⟨⟨⟨h0, h1⟩, _⟩, hd0⟩, hd1⟩, _⟩
  rcases hmem with rfl | rfl
  · exact ⟨h0, Int.dvd_of_emod_eq_zero hd0.1.1, Int.dvd_of_emod_eq_zero hd0.1.2, Int.dvd_of_emod_eq_zero hd0.2⟩
  · exact ⟨h1, Int.dvd_of_emod_eq_zero hd1.1.1, Int.dvd_of_emod_eq_zero hd1.1.2, Int.dvd_of_emod_eq_zero hd1.2⟩

lemma op_has_state_mem {p sIdx opIdx : ℕ} (_hp : isSplitPrime p = true) (_hs : sIdx < (statesOf p).length)
    (h : ((stateData p sIdx).op0 == opIdx || (stateData p sIdx).op1 == opIdx) = true) :
    opIdx = (stateData p sIdx).op0 ∨ opIdx = (stateData p sIdx).op1 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h.imp Eq.symm Eq.symm

private lemma apply_jump_57 {p sIdx opIdx s5 s7 n : ℕ}
    (hp : isSplitPrime p = true) (hs : sIdx < (statesOf p).length)
    (hop_mem : ((stateData p sIdx).op0 == opIdx || (stateData p sIdx).op1 == opIdx) = true)
    (hvq : stateValidQ n) (v : ℤ × ℤ × ℤ)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hsig : canonProjInt p v = (stateData p sIdx).sigma)
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma)
    (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) :
    ∃ (oi : ℕ) (w' : ℤ × ℤ × ℤ),
      oi < 48 ∧ oi ∈ (opData p opIdx).cch ∧
      (0 ≤ w'.2.2 ∧ w'.2.2 ≤ w'.2.1 ∧ w'.2.1 ≤ w'.1) ∧
      (let mw := matApply (o3zMat oi) (matApply (opMat p opIdx) v); 0 ≤ mw.2.2 ∧ mw.2.2 ≤ mw.2.1 ∧ mw.2.1 ≤ mw.1) ∧
      w'.1 ^ 2 + w'.2.1 ^ 2 + w'.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) ∧
      (p ≠ 5 → canonProjInt 5 w' = canonProjInt 5 (matApply (matMul (o3zMat oi) (opMat p opIdx)) (((stateData 5 s5).sigma.1 : ℤ), ((stateData 5 s5).sigma.2.1 : ℤ), ((stateData 5 s5).sigma.2.2 : ℤ)))) ∧
      (p ≠ 7 → canonProjInt 7 w' = canonProjInt 7 (matApply (matMul (o3zMat oi) (opMat p opIdx)) (((stateData 7 s7).sigma.1 : ℤ), ((stateData 7 s7).sigma.2.1 : ℤ), ((stateData 7 s7).sigma.2.2 : ℤ)))) ∧
      (∃ τ ∈ tangentLinePts p (opData p opIdx) (stateData p sIdx).sigma,
        τ ≠ (0, 0, 0) ∧
        canonProjInt p w' = canonProjInt p (matApply (o3zMat oi) ((τ.1 : ℤ), (τ.2.1 : ℤ), (τ.2.2 : ℤ)))) := by
  have hdiv_all := op_divs_of_state hp hs v hsig
  have hmem := op_has_state_mem hp hs hop_mem
  have hdsig := op_div_sig_of_mem hp hs hmem
  have hdiv_v : (p : ℤ) ∣ (opMat p opIdx).s v.1 v.2.1 v.2.2 ∧
      (p : ℤ) ∣ (opMat p opIdx).t v.1 v.2.1 v.2.2 ∧
      (p : ℤ) ∣ (opMat p opIdx).u v.1 v.2.1 v.2.2 := by
    rcases hmem with rfl | rfl
    · exact ⟨hdiv_all.1.2.1, hdiv_all.1.2.2.1, hdiv_all.1.2.2.2⟩
    · exact ⟨hdiv_all.2.2.1, hdiv_all.2.2.2.1, hdiv_all.2.2.2.2⟩
  obtain ⟨oi, w', hoi, hcch, hww, hmw, hws, hother, htl⟩ := jump_step_sound hp hdsig.1 hs n v hweyl hsph (stateValidQ_ndvd hp hvq) hsig hdiv_v hdsig.2
  refine ⟨oi, w', hoi, hcch, hww, hmw, hws, ?_, ?_, htl⟩
  · intro hne; have h := hother 5 (by decide) hne.symm (stateValidQ_nonzero (by decide) hvq v hsph); rwa [hv5] at h
  · intro hne; have h := hother 7 (by decide) hne.symm (stateValidQ_nonzero (by decide) hvq v hsph); rwa [hv7] at h

/-! ### Section 2: `W₄` Bitmask (`391` States) Connected to Shards `S1..S4` -/

def w4AllKeys : List (ℕ × ℕ) := shard1Keys ++ shard2Keys ++ shard3Keys ++ shard4Keys

def w4Row (s5 : ℕ) : ℕ := match s5 with | 0 => 234864639 | 1 => 268427263 | 2 => 268435450 | 3 => 268435183 | 4 => 201326079 | 5 => 268434423 | 6 => 267386607 | 7 => 234209215 | 8 => 268435455 | 9 => 268434431 | 10 => 234881023 | 11 => 268434303 | 12 => 268402175 | 13 => 268435389 | 14 => 201324543 | _ => 0
def inW4 (s5 s7 : ℕ) : Bool := (w4Row s5).testBit s7

private lemma w4_mask_ok :
    ((List.range 15).all fun s5 => (List.range 28).all fun s7 => !inW4 s5 s7 || w4AllKeys.contains (s5, s7)) = true := by
  decide +kernel

lemma w4_sound {s5 s7 : ℕ} (hs5 : s5 < 15) (hs7 : s7 < 28) (hin : inW4 s5 s7 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma)
    (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp w4_mask_ok s5 (List.mem_range.mpr hs5)) s7 (List.mem_range.mpr hs7)
  simp only [hin, Bool.not_true, Bool.false_or, List.contains_iff_mem, w4AllKeys, List.mem_append] at hc
  rcases hc with ((h1 | h2) | h3) | h4
  · exact shard1_sound s5 s7 h1 n v hweyl hsph hv5 hv7
  · exact shard2_sound s5 s7 h2 n v hweyl hsph hv5 hv7
  · exact shard3_sound s5 s7 h3 n v hweyl hsph hv5 hv7
  · exact shard4_sound s5 s7 h4 n v hweyl hsph hv5 hv7

/-! ### Section 3: Layer 2 (`391 → 409`, 7 Decoupled Hops) -/

def checkA5To (pred : ℕ → ℕ → Bool) (s5 s7 op5 : ℕ) : Bool :=
  ((stateData 5 s5).op0 == op5 || (stateData 5 s5).op1 == op5) &&
  (opData 5 op5).cch.all fun oi =>
    let n7 := nextStateIdx 7 5 oi op5 s7
    (tangentLinePts 5 (opData 5 op5) (stateData 5 s5).sigma).all fun τ =>
      let n5 := nextSelfIdx 5 oi τ
      n5 < 15 && n7 < 28 && pred n5 n7

def checkB7To (pred : ℕ → ℕ → Bool) (s5 s7 op7 : ℕ) : Bool :=
  ((stateData 7 s7).op0 == op7 || (stateData 7 s7).op1 == op7) &&
  (opData 7 op7).cch.all fun oi =>
    let n5 := nextStateIdx 5 7 oi op7 s5
    (tangentLinePts 7 (opData 7 op7) (stateData 7 s7).sigma).all fun τ =>
      let n7 := nextSelfIdx 7 oi τ
      n5 < 15 && n7 < 28 && pred n5 n7

def checkR3To (pred : ℕ → ℕ → Bool) (s5 s7 : ℕ) (ops : List ℕ) : Bool :=
  Nat.beq ops.length 6 &&
  (List.range 6).all fun s3 =>
    let op3 := ops.getD s3 0
    ((stateData 3 s3).op0 == op3 || (stateData 3 s3).op1 == op3) &&
    (opData 3 op3).cch.all fun oi =>
      let n5 := nextStateIdx 5 3 oi op3 s5
      let n7 := nextStateIdx 7 3 oi op3 s7
      n5 < 15 && n7 < 28 && pred n5 n7

def checkC13To (pred : ℕ → ℕ → Bool) (s5 s7 s13 op13 : ℕ) : Bool :=
  ((stateData 13 s13).op0 == op13 || (stateData 13 s13).op1 == op13) &&
  (opData 13 op13).cch.all fun oi =>
    let n5 := nextStateIdx 5 13 oi op13 s5
    let n7 := nextStateIdx 7 13 oi op13 s7
    n5 < 15 && n7 < 28 && pred n5 n7

lemma len5 : (statesOf 5).length = 15 := by decide +kernel
lemma len7 : (statesOf 7).length = 28 := by decide +kernel
lemma len3 : (statesOf 3).length = 6 := by decide +kernel
lemma len13 : (statesOf 13).length = 91 := by decide +kernel

private lemma a5_to_sound {pred : ℕ → ℕ → Bool} {s5 s7 op5 n : ℕ}
    (hpred : ∀ a b, a < 15 → b < 28 → pred a b = true → ∀ w : ℤ × ℤ × ℤ,
      (0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjInt 5 w = (stateData 5 a).sigma → canonProjInt 7 w = (stateData 7 b).sigma → Conjecture5At 3 n)
    (hs5 : s5 < 15) (hchk : checkA5To pred s5 s7 op5 = true)
    (hvq : stateValidQ n) (v : ℤ × ℤ × ℤ)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma)
    (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n := by
  simp only [checkA5To, Bool.and_eq_true] at hchk
  obtain ⟨oi, w', _, hcch, hww, _, hws, _, h7, τ, hτ, _, hτeq⟩ :=
    apply_jump_57 (p := 5) (by decide) (len5 ▸ hs5) hchk.1 hvq v hweyl hsph hv5 hv5 hv7
  have hall := List.all_eq_true.mp (List.all_eq_true.mp hchk.2 oi hcch) τ hτ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  have hn5 := findStateIdx_sound (q := 5) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
  have hn7 := findStateIdx_sound (q := 7) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
  have he5 : findStateIdx 5 (canonProjInt 5 w') = nextSelfIdx 5 oi τ := by rw [hτeq]; rfl
  have he7 : findStateIdx 7 (canonProjInt 7 w') = nextStateIdx 7 5 oi op5 s7 := by rw [h7 (by decide)]; rfl
  exact hpred _ _ hall.1.1 hall.1.2 hall.2 w' hww hws (he5 ▸ hn5.2) (he7 ▸ hn7.2)

private lemma b7_to_sound {pred : ℕ → ℕ → Bool} {s5 s7 op7 n : ℕ}
    (hpred : ∀ a b, a < 15 → b < 28 → pred a b = true → ∀ w : ℤ × ℤ × ℤ,
      (0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjInt 5 w = (stateData 5 a).sigma → canonProjInt 7 w = (stateData 7 b).sigma → Conjecture5At 3 n)
    (hs7 : s7 < 28) (hchk : checkB7To pred s5 s7 op7 = true)
    (hvq : stateValidQ n) (v : ℤ × ℤ × ℤ)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma)
    (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n := by
  simp only [checkB7To, Bool.and_eq_true] at hchk
  obtain ⟨oi, w', _, hcch, hww, _, hws, h5, _, τ, hτ, _, hτeq⟩ :=
    apply_jump_57 (p := 7) (by decide) (len7 ▸ hs7) hchk.1 hvq v hweyl hsph hv7 hv5 hv7
  have hall := List.all_eq_true.mp (List.all_eq_true.mp hchk.2 oi hcch) τ hτ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  have hn5 := findStateIdx_sound (q := 5) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
  have hn7 := findStateIdx_sound (q := 7) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
  have he5 : findStateIdx 5 (canonProjInt 5 w') = nextStateIdx 5 7 oi op7 s5 := by rw [h5 (by decide)]; rfl
  have he7 : findStateIdx 7 (canonProjInt 7 w') = nextSelfIdx 7 oi τ := by rw [hτeq]; rfl
  exact hpred _ _ hall.1.1 hall.1.2 hall.2 w' hww hws (he5 ▸ hn5.2) (he7 ▸ hn7.2)

private lemma r3_to_sound {pred : ℕ → ℕ → Bool} {s5 s7 n : ℕ} {ops : List ℕ}
    (hpred : ∀ a b, a < 15 → b < 28 → pred a b = true → ∀ w : ℤ × ℤ × ℤ,
      (0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjInt 5 w = (stateData 5 a).sigma → canonProjInt 7 w = (stateData 7 b).sigma → Conjecture5At 3 n)
    (hchk : checkR3To pred s5 s7 ops = true)
    (hvq : stateValidQ n) (v : ℤ × ℤ × ℤ)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma)
    (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n := by
  simp only [checkR3To, Bool.and_eq_true, Nat.beq_eq] at hchk
  have hs3_ex := findStateIdx_sound (q := 3) (by decide) v (stateValidQ_res (by decide) hvq v hsph)
  set s3 := findStateIdx 3 (canonProjInt 3 v)
  have hs3_lt : s3 < 6 := len3 ▸ hs3_ex.1
  have hrow := List.all_eq_true.mp hchk.2 s3 (List.mem_range.mpr hs3_lt)
  simp only [Bool.and_eq_true] at hrow
  obtain ⟨oi, w', _, hcch, hww, _, hws, h5, h7, _⟩ :=
    apply_jump_57 (p := 3) (by decide) hs3_ex.1 hrow.1 hvq v hweyl hsph hs3_ex.2 hv5 hv7
  have hall := List.all_eq_true.mp hrow.2 oi hcch
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  have hn5 := findStateIdx_sound (q := 5) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
  have hn7 := findStateIdx_sound (q := 7) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
  have he5 : findStateIdx 5 (canonProjInt 5 w') = nextStateIdx 5 3 oi (ops.getD s3 0) s5 := by rw [h5 (by decide)]; rfl
  have he7 : findStateIdx 7 (canonProjInt 7 w') = nextStateIdx 7 3 oi (ops.getD s3 0) s7 := by rw [h7 (by decide)]; rfl
  exact hpred _ _ hall.1.1 hall.1.2 hall.2 w' hww hws (he5 ▸ hn5.2) (he7 ▸ hn7.2)

private lemma c13_to_sound {pred : ℕ → ℕ → Bool} {s5 s7 s13 op13 n : ℕ}
    (hpred : ∀ a b, a < 15 → b < 28 → pred a b = true → ∀ w : ℤ × ℤ × ℤ,
      (0 ≤ w.2.2 ∧ w.2.2 ≤ w.2.1 ∧ w.2.1 ≤ w.1) →
      w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjInt 5 w = (stateData 5 a).sigma → canonProjInt 7 w = (stateData 7 b).sigma → Conjecture5At 3 n)
    (hs13 : s13 < 91) (hchk : checkC13To pred s5 s7 s13 op13 = true)
    (hvq : stateValidQ n) (v : ℤ × ℤ × ℤ)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma)
    (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma)
    (hv13 : canonProjInt 13 v = (stateData 13 s13).sigma) : Conjecture5At 3 n := by
  simp only [checkC13To, Bool.and_eq_true] at hchk
  obtain ⟨oi, w', _, hcch, hww, _, hws, h5, h7, _⟩ :=
    apply_jump_57 (p := 13) (by decide) (len13 ▸ hs13) hchk.1 hvq v hweyl hsph hv13 hv5 hv7
  have hall := List.all_eq_true.mp hchk.2 oi hcch
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  have hn5 := findStateIdx_sound (q := 5) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
  have hn7 := findStateIdx_sound (q := 7) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
  have he5 : findStateIdx 5 (canonProjInt 5 w') = nextStateIdx 5 13 oi op13 s5 := by rw [h5 (by decide)]; rfl
  have he7 : findStateIdx 7 (canonProjInt 7 w') = nextStateIdx 7 13 oi op13 s7 := by rw [h7 (by decide)]; rfl
  exact hpred _ _ hall.1.1 hall.1.2 hall.2 w' hww hws (he5 ▸ hn5.2) (he7 ▸ hn7.2)

def inWAt0 : ℕ → ℕ → Bool := inW4
private lemma wAt0_sound {s5 s7 : ℕ} (h5 : s5 < 15) (h7 : s7 < 28) (hin : inWAt0 s5 s7 = true) :
    ∀ n (v : ℤ × ℤ × ℤ), stateValidQ n → (0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1) →
      v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) →
      canonProjInt 5 v = (stateData 5 s5).sigma → canonProjInt 7 v = (stateData 7 s7).sigma → Conjecture5At 3 n :=
  fun n v _ hw hs h5e h7e => w4_sound h5 h7 hin n v hw hs h5e h7e

def wRow1 (s5 : ℕ) : ℕ := match s5 with | 0 => 234864639 | 1 => 268427263 | 2 => 268435451 | 3 => 268435199 | 4 => 201326591 | 5 => 268435447 | 6 => 267386863 | 7 => 234209279 | 8 => 268435455 | 9 => 268434431 | 10 => 268435455 | 11 => 268434303 | 12 => 268402175 | 13 => 268435389 | 14 => 201324543 | _ => 0
def inWAt1 (s5 s7 : ℕ) : Bool := (wRow1 s5).testBit s7
private lemma hop1_checks : (checkR3To inWAt0 2 0 [1, 2, 2, 1, 1, 3] && checkR3To inWAt0 3 4 [1, 0, 2, 0, 1, 0] && checkA5To inWAt0 4 9 4 && checkA5To inWAt0 5 10 4 && checkB7To inWAt0 6 8 3 && checkR3To inWAt0 7 6 [1, 2, 2, 1, 1, 3] && checkR3To inWAt0 10 25 [1, 0, 3, 0, 1, 0]) = true := by decide +kernel
private lemma hop1_cover : ((List.range 15).all fun s5 => (List.range 28).all fun s7 =>
    !inWAt1 s5 s7 || (inWAt0 s5 s7 || ((Nat.beq s5 2 && Nat.beq s7 0) || (Nat.beq s5 3 && Nat.beq s7 4) || (Nat.beq s5 4 && Nat.beq s7 9) || (Nat.beq s5 5 && Nat.beq s7 10) || (Nat.beq s5 6 && Nat.beq s7 8) || (Nat.beq s5 7 && Nat.beq s7 6) || (Nat.beq s5 10 && Nat.beq s7 25)))) = true := by decide +kernel
private lemma wAt1_sound {s5 s7 : ℕ} (h5 : s5 < 15) (h7 : s7 < 28) (hin : inWAt1 s5 s7 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n := by
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hop1_cover s5 (List.mem_range.mpr h5)) s7 (List.mem_range.mpr h7)
  have hck := hop1_checks
  simp only [Bool.and_eq_true] at hck
  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hcov
  rcases hcov with hprev | ((((((he0 | he1) | he2) | he3) | he4) | he5) | he6)
  · exact wAt0_sound h5 h7 hprev n v hvq hweyl hsph hv5 hv7
  · rcases he0 with ⟨rfl, rfl⟩
    exact r3_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt0_sound ha hb h' n w hvq hw hs h5' h7') hck.1.1.1.1.1.1 hvq v hweyl hsph hv5 hv7
  · rcases he1 with ⟨rfl, rfl⟩
    exact r3_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt0_sound ha hb h' n w hvq hw hs h5' h7') hck.1.1.1.1.1.2 hvq v hweyl hsph hv5 hv7
  · rcases he2 with ⟨rfl, rfl⟩
    exact a5_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt0_sound ha hb h' n w hvq hw hs h5' h7') (by decide) hck.1.1.1.1.2 hvq v hweyl hsph hv5 hv7
  · rcases he3 with ⟨rfl, rfl⟩
    exact a5_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt0_sound ha hb h' n w hvq hw hs h5' h7') (by decide) hck.1.1.1.2 hvq v hweyl hsph hv5 hv7
  · rcases he4 with ⟨rfl, rfl⟩
    exact b7_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt0_sound ha hb h' n w hvq hw hs h5' h7') (by decide) hck.1.1.2 hvq v hweyl hsph hv5 hv7
  · rcases he5 with ⟨rfl, rfl⟩
    exact r3_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt0_sound ha hb h' n w hvq hw hs h5' h7') hck.1.2 hvq v hweyl hsph hv5 hv7
  · rcases he6 with ⟨rfl, rfl⟩
    exact r3_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt0_sound ha hb h' n w hvq hw hs h5' h7') hck.2 hvq v hweyl hsph hv5 hv7

def wRow2 (s5 : ℕ) : ℕ := match s5 with | 0 => 234864639 | 1 => 268427263 | 2 => 268435451 | 3 => 268435199 | 4 => 268435455 | 5 => 268435447 | 6 => 267386863 | 7 => 234209279 | 8 => 268435455 | 9 => 268434431 | 10 => 268435455 | 11 => 268434303 | 12 => 268402175 | 13 => 268435391 | 14 => 268435455 | _ => 0
def inWAt2 (s5 s7 : ℕ) : Bool := (wRow2 s5).testBit s7
private lemma hop2_checks : (checkB7To inWAt1 4 26 7 && checkA5To inWAt1 13 1 3 && checkA5To inWAt1 14 11 5 && checkA5To inWAt1 14 26 5) = true := by decide +kernel
private lemma hop2_cover : ((List.range 15).all fun s5 => (List.range 28).all fun s7 =>
    !inWAt2 s5 s7 || (inWAt1 s5 s7 || ((Nat.beq s5 4 && Nat.beq s7 26) || (Nat.beq s5 13 && Nat.beq s7 1) || (Nat.beq s5 14 && Nat.beq s7 11) || (Nat.beq s5 14 && Nat.beq s7 26)))) = true := by decide +kernel
private lemma wAt2_sound {s5 s7 : ℕ} (h5 : s5 < 15) (h7 : s7 < 28) (hin : inWAt2 s5 s7 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n := by
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hop2_cover s5 (List.mem_range.mpr h5)) s7 (List.mem_range.mpr h7)
  have hck := hop2_checks
  simp only [Bool.and_eq_true] at hck
  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hcov
  rcases hcov with hprev | (((he0 | he1) | he2) | he3)
  · exact wAt1_sound h5 h7 hprev n v hvq hweyl hsph hv5 hv7
  · rcases he0 with ⟨rfl, rfl⟩
    exact b7_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt1_sound ha hb h' n w hvq hw hs h5' h7') (by decide) hck.1.1.1 hvq v hweyl hsph hv5 hv7
  · rcases he1 with ⟨rfl, rfl⟩
    exact a5_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt1_sound ha hb h' n w hvq hw hs h5' h7') (by decide) hck.1.1.2 hvq v hweyl hsph hv5 hv7
  · rcases he2 with ⟨rfl, rfl⟩
    exact a5_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt1_sound ha hb h' n w hvq hw hs h5' h7') (by decide) hck.1.2 hvq v hweyl hsph hv5 hv7
  · rcases he3 with ⟨rfl, rfl⟩
    exact a5_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt1_sound ha hb h' n w hvq hw hs h5' h7') (by decide) hck.2 hvq v hweyl hsph hv5 hv7

def wRow3 (s5 : ℕ) : ℕ := match s5 with | 0 => 234864639 | 1 => 268427263 | 2 => 268435451 | 3 => 268435199 | 4 => 268435455 | 5 => 268435447 | 6 => 267386879 | 7 => 234209279 | 8 => 268435455 | 9 => 268434431 | 10 => 268435455 | 11 => 268434303 | 12 => 268402175 | 13 => 268435391 | 14 => 268435455 | _ => 0
def inWAt3 (s5 s7 : ℕ) : Bool := (wRow3 s5).testBit s7
private lemma hop3_checks : (checkA5To inWAt2 6 4 4) = true := by decide +kernel
private lemma hop3_cover : ((List.range 15).all fun s5 => (List.range 28).all fun s7 =>
    !inWAt3 s5 s7 || (inWAt2 s5 s7 || ((Nat.beq s5 6 && Nat.beq s7 4)))) = true := by decide +kernel
private lemma wAt3_sound {s5 s7 : ℕ} (h5 : s5 < 15) (h7 : s7 < 28) (hin : inWAt3 s5 s7 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n := by
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hop3_cover s5 (List.mem_range.mpr h5)) s7 (List.mem_range.mpr h7)
  have hck := hop3_checks
  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hcov
  rcases hcov with hprev | he0
  · exact wAt2_sound h5 h7 hprev n v hvq hweyl hsph hv5 hv7
  · rcases he0 with ⟨rfl, rfl⟩
    exact a5_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt2_sound ha hb h' n w hvq hw hs h5' h7') (by decide) hck hvq v hweyl hsph hv5 hv7

def wRow4 (s5 : ℕ) : ℕ := match s5 with | 0 => 234864639 | 1 => 268435455 | 2 => 268435451 | 3 => 268435199 | 4 => 268435455 | 5 => 268435447 | 6 => 267386879 | 7 => 234209279 | 8 => 268435455 | 9 => 268435455 | 10 => 268435455 | 11 => 268434303 | 12 => 268402175 | 13 => 268435391 | 14 => 268435455 | _ => 0
def inWAt4 (s5 s7 : ℕ) : Bool := (wRow4 s5).testBit s7
private lemma hop4_checks : (checkR3To inWAt3 1 13 [3, 0, 2, 0, 2, 0] && checkR3To inWAt3 9 10 [1, 0, 2, 0, 1, 0]) = true := by decide +kernel
private lemma hop4_cover : ((List.range 15).all fun s5 => (List.range 28).all fun s7 =>
    !inWAt4 s5 s7 || (inWAt3 s5 s7 || ((Nat.beq s5 1 && Nat.beq s7 13) || (Nat.beq s5 9 && Nat.beq s7 10)))) = true := by decide +kernel
private lemma wAt4_sound {s5 s7 : ℕ} (h5 : s5 < 15) (h7 : s7 < 28) (hin : inWAt4 s5 s7 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n := by
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hop4_cover s5 (List.mem_range.mpr h5)) s7 (List.mem_range.mpr h7)
  have hck := hop4_checks
  simp only [Bool.and_eq_true] at hck
  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hcov
  rcases hcov with hprev | (he0 | he1)
  · exact wAt3_sound h5 h7 hprev n v hvq hweyl hsph hv5 hv7
  · rcases he0 with ⟨rfl, rfl⟩
    exact r3_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt3_sound ha hb h' n w hvq hw hs h5' h7') hck.1 hvq v hweyl hsph hv5 hv7
  · rcases he1 with ⟨rfl, rfl⟩
    exact r3_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt3_sound ha hb h' n w hvq hw hs h5' h7') hck.2 hvq v hweyl hsph hv5 hv7

def wRow5 (s5 : ℕ) : ℕ := match s5 with | 0 => 268419071 | 1 => 268435455 | 2 => 268435451 | 3 => 268435199 | 4 => 268435455 | 5 => 268435447 | 6 => 267386879 | 7 => 234209279 | 8 => 268435455 | 9 => 268435455 | 10 => 268435455 | 11 => 268434303 | 12 => 268402175 | 13 => 268435391 | 14 => 268435455 | _ => 0
def inWAt5 (s5 s7 : ℕ) : Bool := (wRow5 s5).testBit s7
private lemma hop5_checks : (checkB7To inWAt4 0 25 1) = true := by decide +kernel
private lemma hop5_cover : ((List.range 15).all fun s5 => (List.range 28).all fun s7 =>
    !inWAt5 s5 s7 || (inWAt4 s5 s7 || ((Nat.beq s5 0 && Nat.beq s7 25)))) = true := by decide +kernel
private lemma wAt5_sound {s5 s7 : ℕ} (h5 : s5 < 15) (h7 : s7 < 28) (hin : inWAt5 s5 s7 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n := by
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hop5_cover s5 (List.mem_range.mpr h5)) s7 (List.mem_range.mpr h7)
  have hck := hop5_checks
  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hcov
  rcases hcov with hprev | he0
  · exact wAt4_sound h5 h7 hprev n v hvq hweyl hsph hv5 hv7
  · rcases he0 with ⟨rfl, rfl⟩
    exact b7_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt4_sound ha hb h' n w hvq hw hs h5' h7') (by decide) hck hvq v hweyl hsph hv5 hv7

def wRow6 (s5 : ℕ) : ℕ := match s5 with | 0 => 268419071 | 1 => 268435455 | 2 => 268435451 | 3 => 268435455 | 4 => 268435455 | 5 => 268435447 | 6 => 267386879 | 7 => 234209279 | 8 => 268435455 | 9 => 268435455 | 10 => 268435455 | 11 => 268434303 | 12 => 268402175 | 13 => 268435391 | 14 => 268435455 | _ => 0
def inWAt6 (s5 s7 : ℕ) : Bool := (wRow6 s5).testBit s7
private lemma hop6_checks : (checkR3To inWAt5 3 8 [3, 0, 2, 0, 2, 0]) = true := by decide +kernel
private lemma hop6_cover : ((List.range 15).all fun s5 => (List.range 28).all fun s7 =>
    !inWAt6 s5 s7 || (inWAt5 s5 s7 || ((Nat.beq s5 3 && Nat.beq s7 8)))) = true := by decide +kernel
private lemma wAt6_sound {s5 s7 : ℕ} (h5 : s5 < 15) (h7 : s7 < 28) (hin : inWAt6 s5 s7 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n := by
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hop6_cover s5 (List.mem_range.mpr h5)) s7 (List.mem_range.mpr h7)
  have hck := hop6_checks
  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hcov
  rcases hcov with hprev | he0
  · exact wAt5_sound h5 h7 hprev n v hvq hweyl hsph hv5 hv7
  · rcases he0 with ⟨rfl, rfl⟩
    exact r3_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt5_sound ha hb h' n w hvq hw hs h5' h7') hck hvq v hweyl hsph hv5 hv7

def wRow7 (s5 : ℕ) : ℕ := match s5 with | 0 => 268419071 | 1 => 268435455 | 2 => 268435455 | 3 => 268435455 | 4 => 268435455 | 5 => 268435447 | 6 => 267386879 | 7 => 234225663 | 8 => 268435455 | 9 => 268435455 | 10 => 268435455 | 11 => 268434303 | 12 => 268402175 | 13 => 268435391 | 14 => 268435455 | _ => 0
def inWAt7 (s5 s7 : ℕ) : Bool := (wRow7 s5).testBit s7
private lemma hop7_checks : (checkR3To inWAt6 2 2 [1, 2, 2, 1, 1, 3] && checkR3To inWAt6 7 14 [1, 2, 2, 1, 1, 3]) = true := by decide +kernel
private lemma hop7_cover : ((List.range 15).all fun s5 => (List.range 28).all fun s7 =>
    !inWAt7 s5 s7 || (inWAt6 s5 s7 || ((Nat.beq s5 2 && Nat.beq s7 2) || (Nat.beq s5 7 && Nat.beq s7 14)))) = true := by decide +kernel
private lemma wAt7_sound {s5 s7 : ℕ} (h5 : s5 < 15) (h7 : s7 < 28) (hin : inWAt7 s5 s7 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n := by
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hop7_cover s5 (List.mem_range.mpr h5)) s7 (List.mem_range.mpr h7)
  have hck := hop7_checks
  simp only [Bool.and_eq_true] at hck
  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hcov
  rcases hcov with hprev | (he0 | he1)
  · exact wAt6_sound h5 h7 hprev n v hvq hweyl hsph hv5 hv7
  · rcases he0 with ⟨rfl, rfl⟩
    exact r3_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt6_sound ha hb h' n w hvq hw hs h5' h7') hck.1 hvq v hweyl hsph hv5 hv7
  · rcases he1 with ⟨rfl, rfl⟩
    exact r3_to_sound (fun a b ha hb h' w hw hs h5' h7' => wAt6_sound ha hb h' n w hvq hw hs h5' h7') hck.2 hvq v hweyl hsph hv5 hv7

def inWStar : ℕ → ℕ → Bool := inWAt7
lemma wstar_sound {s5 s7 : ℕ} (h5 : s5 < 15) (h7 : s7 < 28) (hin : inWStar s5 s7 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n :=
  wAt7_sound h5 h7 hin n v hvq hweyl hsph hv5 hv7

/-! ### Section 5: Layer 3 — `7` Multi-Matrix Closed-Cone Farkas Triples -/

private def checkBadOk (p sIdx opIdx : ℕ) (s5 s7 : ℕ) (bad : List ℕ) : Bool :=
  ((stateData p sIdx).op0 == opIdx || (stateData p sIdx).op1 == opIdx) &&
  (opData p opIdx).cch.all fun oi =>
    bad.contains oi ||
    if p == 5 then
      let n7 := nextStateIdx 7 5 oi opIdx s7
      (tangentLinePts 5 (opData 5 opIdx) (stateData 5 s5).sigma).all fun τ =>
        let n5 := nextSelfIdx 5 oi τ
        n5 < 15 && n7 < 28 && inWStar n5 n7
    else if p == 7 then
      let n5 := nextStateIdx 5 7 oi opIdx s5
      (tangentLinePts 7 (opData 7 opIdx) (stateData 7 s7).sigma).all fun τ =>
        let n7 := nextSelfIdx 7 oi τ
        n5 < 15 && n7 < 28 && inWStar n5 n7
    else
      let n5 := nextStateIdx 5 p oi opIdx s5
      let n7 := nextStateIdx 7 p oi opIdx s7
      n5 < 15 && n7 < 28 && inWStar n5 n7

private lemma bad_jump_c13 {s5 s7 s13 op13 n : ℕ} {bad : List ℕ}
    (hs13 : s13 < 91) (hchk : checkBadOk 13 s13 op13 s5 s7 bad = true)
    (hvq : stateValidQ n) (v : ℤ × ℤ × ℤ) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma)
    (hv13 : canonProjInt 13 v = (stateData 13 s13).sigma) :
    Conjecture5At 3 n ∨ (∃ oi ∈ bad, ∀ f ∈ smWalls (o3zMat oi) (opMat 13 op13), 0 ≤ dot3 f v) := by
  simp only [checkBadOk, Bool.and_eq_true] at hchk
  obtain ⟨oi, w', _, hcch, hww, hmw, hws, h5, h7, _⟩ :=
    apply_jump_57 (p := 13) (by decide) (len13 ▸ hs13) hchk.1 hvq v hweyl hsph hv13 hv5 hv7
  have hrow := List.all_eq_true.mp hchk.2 oi hcch
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hrow
  rcases hrow with hbad | hok
  · exact Or.inr ⟨oi, hbad, smWalls_nonneg (o3zMat oi) (opMat 13 op13) v hmw⟩
  · left
    simp only [show ((13 == 5) = false) by decide, show ((13 == 7) = false) by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hn5 := findStateIdx_sound (q := 5) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
    have hn7 := findStateIdx_sound (q := 7) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
    exact wstar_sound hok.1.1 hok.1.2 hok.2 n w' hvq hww hws (by rw [show findStateIdx 5 (canonProjInt 5 w') = nextStateIdx 5 13 oi op13 s5 by rw [h5 (by decide)]; rfl] at hn5; exact hn5.2) (by rw [show findStateIdx 7 (canonProjInt 7 w') = nextStateIdx 7 13 oi op13 s7 by rw [h7 (by decide)]; rfl] at hn7; exact hn7.2)

private lemma bad_jump_a5 {s5 s7 op5 n : ℕ} {bad : List ℕ}
    (hs5 : s5 < 15) (hchk : checkBadOk 5 s5 op5 s5 s7 bad = true)
    (hvq : stateValidQ n) (v : ℤ × ℤ × ℤ) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) :
    Conjecture5At 3 n ∨ (∃ oi ∈ bad, ∀ f ∈ smWalls (o3zMat oi) (opMat 5 op5), 0 ≤ dot3 f v) := by
  simp only [checkBadOk, Bool.and_eq_true] at hchk
  obtain ⟨oi, w', _, hcch, hww, hmw, hws, _, h7, τ, hτ, _, hτeq⟩ :=
    apply_jump_57 (p := 5) (by decide) (len5 ▸ hs5) hchk.1 hvq v hweyl hsph hv5 hv5 hv7
  have hrow := List.all_eq_true.mp hchk.2 oi hcch
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hrow
  rcases hrow with hbad | hok
  · exact Or.inr ⟨oi, hbad, smWalls_nonneg (o3zMat oi) (opMat 5 op5) v hmw⟩
  · left
    simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true] at hok
    have ht := hok τ hτ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have hn5 := findStateIdx_sound (q := 5) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
    have hn7 := findStateIdx_sound (q := 7) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
    exact wstar_sound ht.1.1 ht.1.2 ht.2 n w' hvq hww hws (by rw [show findStateIdx 5 (canonProjInt 5 w') = nextSelfIdx 5 oi τ by rw [hτeq]; rfl] at hn5; exact hn5.2) (by rw [show findStateIdx 7 (canonProjInt 7 w') = nextStateIdx 7 5 oi op5 s7 by rw [h7 (by decide)]; rfl] at hn7; exact hn7.2)

private lemma bad_jump_b7 {s5 s7 op7 n : ℕ} {bad : List ℕ}
    (hs7 : s7 < 28) (hchk : checkBadOk 7 s7 op7 s5 s7 bad = true)
    (hvq : stateValidQ n) (v : ℤ × ℤ × ℤ) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) :
    Conjecture5At 3 n ∨ (∃ oi ∈ bad, ∀ f ∈ smWalls (o3zMat oi) (opMat 7 op7), 0 ≤ dot3 f v) := by
  simp only [checkBadOk, Bool.and_eq_true] at hchk
  obtain ⟨oi, w', _, hcch, hww, hmw, hws, h5, _, τ, hτ, _, hτeq⟩ :=
    apply_jump_57 (p := 7) (by decide) (len7 ▸ hs7) hchk.1 hvq v hweyl hsph hv7 hv5 hv7
  have hrow := List.all_eq_true.mp hchk.2 oi hcch
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hrow
  rcases hrow with hbad | hok
  · exact Or.inr ⟨oi, hbad, smWalls_nonneg (o3zMat oi) (opMat 7 op7) v hmw⟩
  · left
    simp only [show ((7 == 5) = false) by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, List.all_eq_true] at hok
    have ht := hok τ hτ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have hn5 := findStateIdx_sound (q := 5) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
    have hn7 := findStateIdx_sound (q := 7) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
    exact wstar_sound ht.1.1 ht.1.2 ht.2 n w' hvq hww hws (by rw [show findStateIdx 5 (canonProjInt 5 w') = nextStateIdx 5 7 oi op7 s5 by rw [h5 (by decide)]; rfl] at hn5; exact hn5.2) (by rw [show findStateIdx 7 (canonProjInt 7 w') = nextSelfIdx 7 oi τ by rw [hτeq]; rfl] at hn7; exact hn7.2)

private lemma bad_jump_r3 {s5 s7 s3 op3 n : ℕ} {bad : List ℕ}
    (hs3 : s3 < 6) (hchk : checkBadOk 3 s3 op3 s5 s7 bad = true)
    (hvq : stateValidQ n) (v : ℤ × ℤ × ℤ) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv3 : canonProjInt 3 v = (stateData 3 s3).sigma)
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) :
    Conjecture5At 3 n ∨ (∃ oi ∈ bad, ∀ f ∈ smWalls (o3zMat oi) (opMat 3 op3), 0 ≤ dot3 f v) := by
  simp only [checkBadOk, Bool.and_eq_true] at hchk
  obtain ⟨oi, w', _, hcch, hww, hmw, hws, h5, h7, _⟩ :=
    apply_jump_57 (p := 3) (by decide) (len3 ▸ hs3) hchk.1 hvq v hweyl hsph hv3 hv5 hv7
  have hrow := List.all_eq_true.mp hchk.2 oi hcch
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hrow
  rcases hrow with hbad | hok
  · exact Or.inr ⟨oi, hbad, smWalls_nonneg (o3zMat oi) (opMat 3 op3) v hmw⟩
  · left
    simp only [show ((3 == 5) = false) by decide, show ((3 == 7) = false) by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hn5 := findStateIdx_sound (q := 5) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
    have hn7 := findStateIdx_sound (q := 7) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
    exact wstar_sound hok.1.1 hok.1.2 hok.2 n w' hvq hww hws (by rw [show findStateIdx 5 (canonProjInt 5 w') = nextStateIdx 5 3 oi op3 s5 by rw [h5 (by decide)]; rfl] at hn5; exact hn5.2) (by rw [show findStateIdx 7 (canonProjInt 7 w') = nextStateIdx 7 3 oi op3 s7 by rw [h7 (by decide)]; rfl] at hn7; exact hn7.2)

private lemma sphere_v1_pos {n : ℕ} {v : ℤ × ℤ × ℤ} (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1)) : 1 ≤ v.1 := by
  by_contra hle
  have : v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0 := ⟨by omega, by omega, by omega⟩
  rw [this.1, this.2.1, this.2.2] at hsph; omega

private lemma farkas_2 {o1 o2 c1 c2 : ℕ} {terms : List (ℕ × ℕ)} {v : ℤ × ℤ × ℤ}
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1) (hv1 : 1 ≤ v.1)
    (h1 : ∀ f ∈ smWalls (o3zMat o1) (opMat 13 c1), 0 ≤ dot3 f v)
    (h2 : ∀ f ∈ smWalls (o3zMat o2) (opMat 13 c2), 0 ≤ dot3 f v)
    (hf : checkFarkas (tWalls ++ smWalls (o3zMat o1) (opMat 13 c1) ++ smWalls (o3zMat o2) (opMat 13 c2)) terms = true) : False := by
  refine farkas_impossible _ terms v hv1 (by omega) hweyl.1 ?_ hf
  intro f hmem; simp only [List.mem_append] at hmem
  rcases hmem with (ht | h1') | h2'
  · exact tWalls_nonneg v hweyl f ht
  · exact h1 f h1'
  · exact h2 f h2'

private lemma farkas_3 {px o1 o2 ox c1 c2 cx : ℕ} {terms : List (ℕ × ℕ)} {v : ℤ × ℤ × ℤ}
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1) (hv1 : 1 ≤ v.1)
    (h1 : ∀ f ∈ smWalls (o3zMat o1) (opMat 13 c1), 0 ≤ dot3 f v)
    (h2 : ∀ f ∈ smWalls (o3zMat o2) (opMat 13 c2), 0 ≤ dot3 f v)
    (h3 : ∀ f ∈ smWalls (o3zMat ox) (opMat px cx), 0 ≤ dot3 f v)
    (hf : checkFarkas (tWalls ++ smWalls (o3zMat o1) (opMat 13 c1) ++ smWalls (o3zMat o2) (opMat 13 c2) ++ smWalls (o3zMat ox) (opMat px cx)) terms = true) : False := by
  refine farkas_impossible _ terms v hv1 (by omega) hweyl.1 ?_ hf
  intro f hmem; simp only [List.mem_append] at hmem
  rcases hmem with ((ht | h1') | h2') | h3'
  · exact tWalls_nonneg v hweyl f ht
  · exact h1 f h1'
  · exact h2 f h2'
  · exact h3 f h3'

private lemma l3_fk_0_14_11_ck1 : checkBadOk 13 11 11 0 14 [44] = true := by decide +kernel
private lemma l3_fk_0_14_11_ck2 : checkBadOk 13 11 13 0 14 [19] = true := by decide +kernel
private lemma l3_fk_0_14_11_s3_0 : checkBadOk 3 0 1 0 14 [] = true := by decide +kernel
private lemma l3_fk_0_14_11_s3_1 : checkBadOk 3 1 0 0 14 [] = true := by decide +kernel
private lemma l3_fk_0_14_11_s3_2 : checkBadOk 3 2 3 0 14 [22] = true := by decide +kernel
private lemma l3_fk_0_14_11_s3_3 : checkBadOk 3 3 0 0 14 [] = true := by decide +kernel
private lemma l3_fk_0_14_11_s3_4 : checkBadOk 3 4 1 0 14 [] = true := by decide +kernel
private lemma l3_fk_0_14_11_s3_5 : checkBadOk 3 5 0 0 14 [] = true := by decide +kernel
private lemma l3_fk_0_14_11 (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 0).sigma) (hv7 : canonProjInt 7 v = (stateData 7 14).sigma)
    (hv13 : canonProjInt 13 v = (stateData 13 11).sigma) : Conjecture5At 3 n := by
  rcases bad_jump_c13 (by decide) l3_fk_0_14_11_ck1 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o1, ho1, hw1⟩; · exact h
  rcases bad_jump_c13 (by decide) l3_fk_0_14_11_ck2 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o2, ho2, hw2⟩; · exact h
  have hv1 := sphere_v1_pos hweyl hsph
  have hs3_ex := findStateIdx_sound (q := 3) (by decide) v (stateValidQ_res (by decide) hvq v hsph)
  set s3 := findStateIdx 3 (canonProjInt 3 v)
  have hs3_lt : s3 < 6 := len3 ▸ hs3_ex.1
  interval_cases s3
  · rcases bad_jump_r3 (by decide) l3_fk_0_14_11_s3_0 hvq v hweyl hsph hs3_ex.2 hv5 hv7 with h | ⟨_, hbad, _⟩
    · exact h
    · simp at hbad
  · rcases bad_jump_r3 (by decide) l3_fk_0_14_11_s3_1 hvq v hweyl hsph hs3_ex.2 hv5 hv7 with h | ⟨_, hbad, _⟩
    · exact h
    · simp at hbad
  · rcases bad_jump_r3 (by decide) l3_fk_0_14_11_s3_2 hvq v hweyl hsph hs3_ex.2 hv5 hv7 with h | ⟨ox, hox, hwx⟩
    · exact h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho1 ho2 hox
      subst ho1 ho2 hox
      exact False.elim (farkas_3 (px := 3) (o1 := 44) (o2 := 19) (ox := 22) (c1 := 11) (c2 := 13) (cx := 3) (terms := [(4, 1), (5, 1), (9, 3)]) hweyl hv1 hw1 hw2 hwx (by decide +kernel))
  · rcases bad_jump_r3 (by decide) l3_fk_0_14_11_s3_3 hvq v hweyl hsph hs3_ex.2 hv5 hv7 with h | ⟨_, hbad, _⟩
    · exact h
    · simp at hbad
  · rcases bad_jump_r3 (by decide) l3_fk_0_14_11_s3_4 hvq v hweyl hsph hs3_ex.2 hv5 hv7 with h | ⟨_, hbad, _⟩
    · exact h
    · simp at hbad
  · rcases bad_jump_r3 (by decide) l3_fk_0_14_11_s3_5 hvq v hweyl hsph hs3_ex.2 hv5 hv7 with h | ⟨_, hbad, _⟩
    · exact h
    · simp at hbad

private lemma l3_fk_0_14_39_ck1 : checkBadOk 13 39 11 0 14 [44] = true := by decide +kernel
private lemma l3_fk_0_14_39_ck2 : checkBadOk 13 39 12 0 14 [7, 23] = true := by decide +kernel
private lemma l3_fk_0_14_39_ckx : checkBadOk 7 14 7 0 14 [47] = true := by decide +kernel
private lemma l3_fk_0_14_39 (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 0).sigma) (hv7 : canonProjInt 7 v = (stateData 7 14).sigma)
    (hv13 : canonProjInt 13 v = (stateData 13 39).sigma) : Conjecture5At 3 n := by
  rcases bad_jump_c13 (by decide) l3_fk_0_14_39_ck1 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o1, ho1, hw1⟩; · exact h
  rcases bad_jump_c13 (by decide) l3_fk_0_14_39_ck2 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o2, ho2, hw2⟩; · exact h
  rcases bad_jump_b7 (by decide) l3_fk_0_14_39_ckx hvq v hweyl hsph hv5 hv7 with h | ⟨ox, hox, hwx⟩; · exact h
  have hv1 := sphere_v1_pos hweyl hsph
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho1 ho2 hox
  rcases ho1 with rfl
  rcases ho2 with (rfl | rfl)
  · rcases hox with rfl
    exact False.elim (farkas_3 (px := 7) (o1 := 44) (o2 := 7) (ox := 47) (c1 := 11) (c2 := 12) (cx := 7) (terms := [(1, 94), (6, 8), (11, 17)]) hweyl hv1 hw1 hw2 hwx (by decide +kernel))
  · rcases hox with rfl
    exact False.elim (farkas_3 (px := 7) (o1 := 44) (o2 := 23) (ox := 47) (c1 := 11) (c2 := 12) (cx := 7) (terms := [(4, 14), (8, 38), (11, 55)]) hweyl hv1 hw1 hw2 hwx (by decide +kernel))

private lemma l3_fk_6_20_71_ck1 : checkBadOk 13 71 3 6 20 [47] = true := by decide +kernel
private lemma l3_fk_6_20_71_ck2 : checkBadOk 13 71 6 6 20 [18, 25] = true := by decide +kernel
private lemma l3_fk_6_20_71_ckx : checkBadOk 5 6 4 6 20 [23] = true := by decide +kernel
private lemma l3_fk_6_20_71 (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 6).sigma) (hv7 : canonProjInt 7 v = (stateData 7 20).sigma)
    (hv13 : canonProjInt 13 v = (stateData 13 71).sigma) : Conjecture5At 3 n := by
  rcases bad_jump_c13 (by decide) l3_fk_6_20_71_ck1 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o1, ho1, hw1⟩; · exact h
  rcases bad_jump_c13 (by decide) l3_fk_6_20_71_ck2 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o2, ho2, hw2⟩; · exact h
  rcases bad_jump_a5 (by decide) l3_fk_6_20_71_ckx hvq v hweyl hsph hv5 hv7 with h | ⟨ox, hox, hwx⟩; · exact h
  have hv1 := sphere_v1_pos hweyl hsph
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho1 ho2 hox
  rcases ho1 with rfl
  rcases ho2 with (rfl | rfl)
  · rcases hox with rfl
    exact False.elim (farkas_3 (px := 5) (o1 := 47) (o2 := 18) (ox := 23) (c1 := 3) (c2 := 6) (cx := 4) (terms := [(6, 84), (7, 109), (10, 247)]) hweyl hv1 hw1 hw2 hwx (by decide +kernel))
  · rcases hox with rfl
    exact False.elim (farkas_3 (px := 5) (o1 := 47) (o2 := 25) (ox := 23) (c1 := 3) (c2 := 6) (cx := 4) (terms := [(1, 25), (6, 9), (10, 22)]) hweyl hv1 hw1 hw2 hwx (by decide +kernel))

private lemma l3_fk_7_25_78_ck1 : checkBadOk 13 78 4 7 25 [47] = true := by decide +kernel
private lemma l3_fk_7_25_78_ck2 : checkBadOk 13 78 6 7 25 [41] = true := by decide +kernel
private lemma l3_fk_7_25_78_ckx : checkBadOk 5 7 0 7 25 [5, 6, 38] = true := by decide +kernel
private lemma l3_fk_7_25_78 (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 7).sigma) (hv7 : canonProjInt 7 v = (stateData 7 25).sigma)
    (hv13 : canonProjInt 13 v = (stateData 13 78).sigma) : Conjecture5At 3 n := by
  rcases bad_jump_c13 (by decide) l3_fk_7_25_78_ck1 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o1, ho1, hw1⟩; · exact h
  rcases bad_jump_c13 (by decide) l3_fk_7_25_78_ck2 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o2, ho2, hw2⟩; · exact h
  rcases bad_jump_a5 (by decide) l3_fk_7_25_78_ckx hvq v hweyl hsph hv5 hv7 with h | ⟨ox, hox, hwx⟩; · exact h
  have hv1 := sphere_v1_pos hweyl hsph
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho1 ho2 hox
  rcases ho1 with rfl
  rcases ho2 with rfl
  rcases hox with (rfl | (rfl | rfl))
  ·
    exact False.elim (farkas_3 (px := 5) (o1 := 47) (o2 := 41) (ox := 5) (c1 := 4) (c2 := 6) (cx := 0) (terms := [(1, 32), (3, 3), (10, 11)]) hweyl hv1 hw1 hw2 hwx (by decide +kernel))
  ·
    exact False.elim (farkas_3 (px := 5) (o1 := 47) (o2 := 41) (ox := 6) (c1 := 4) (c2 := 6) (cx := 0) (terms := [(0, 17), (3, 3), (11, 7)]) hweyl hv1 hw1 hw2 hwx (by decide +kernel))
  ·
    exact False.elim (farkas_3 (px := 5) (o1 := 47) (o2 := 41) (ox := 38) (c1 := 4) (c2 := 6) (cx := 0) (terms := [(0, 13), (6, 1), (9, 5)]) hweyl hv1 hw1 hw2 hwx (by decide +kernel))

private lemma l3_fk_11_7_60_ck1 : checkBadOk 13 60 4 11 7 [39, 47] = true := by decide +kernel
private lemma l3_fk_11_7_60_ck2 : checkBadOk 13 60 9 11 7 [31] = true := by decide +kernel
private lemma l3_fk_11_7_60_ckx : checkBadOk 5 11 2 11 7 [39] = true := by decide +kernel
private lemma l3_fk_11_7_60 (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 11).sigma) (hv7 : canonProjInt 7 v = (stateData 7 7).sigma)
    (hv13 : canonProjInt 13 v = (stateData 13 60).sigma) : Conjecture5At 3 n := by
  rcases bad_jump_c13 (by decide) l3_fk_11_7_60_ck1 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o1, ho1, hw1⟩; · exact h
  rcases bad_jump_c13 (by decide) l3_fk_11_7_60_ck2 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o2, ho2, hw2⟩; · exact h
  rcases bad_jump_a5 (by decide) l3_fk_11_7_60_ckx hvq v hweyl hsph hv5 hv7 with h | ⟨ox, hox, hwx⟩; · exact h
  have hv1 := sphere_v1_pos hweyl hsph
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho1 ho2 hox
  rcases ho1 with (rfl | rfl)
  · rcases ho2 with rfl
    rcases hox with rfl
    exact False.elim (farkas_2 (o1 := 39) (o2 := 31) (c1 := 4) (c2 := 9) (terms := [(1, 64), (4, 4), (8, 5)]) hweyl hv1 hw1 hw2 (by decide +kernel))
  · rcases ho2 with rfl
    rcases hox with rfl
    exact False.elim (farkas_3 (px := 5) (o1 := 47) (o2 := 31) (ox := 39) (c1 := 4) (c2 := 9) (cx := 2) (terms := [(3, 48), (8, 25), (10, 84)]) hweyl hv1 hw1 hw2 hwx (by decide +kernel))

private lemma l3_fk_12_15_47_ck1 : checkBadOk 13 47 2 12 15 [35] = true := by decide +kernel
private lemma l3_fk_12_15_47_ck2 : checkBadOk 13 47 12 12 15 [22, 23] = true := by decide +kernel
private lemma l3_fk_12_15_47_ckx : checkBadOk 5 12 3 12 15 [29] = true := by decide +kernel
private lemma l3_fk_12_15_47 (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 12).sigma) (hv7 : canonProjInt 7 v = (stateData 7 15).sigma)
    (hv13 : canonProjInt 13 v = (stateData 13 47).sigma) : Conjecture5At 3 n := by
  rcases bad_jump_c13 (by decide) l3_fk_12_15_47_ck1 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o1, ho1, hw1⟩; · exact h
  rcases bad_jump_c13 (by decide) l3_fk_12_15_47_ck2 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o2, ho2, hw2⟩; · exact h
  rcases bad_jump_a5 (by decide) l3_fk_12_15_47_ckx hvq v hweyl hsph hv5 hv7 with h | ⟨ox, hox, hwx⟩; · exact h
  have hv1 := sphere_v1_pos hweyl hsph
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho1 ho2 hox
  rcases ho1 with rfl
  rcases ho2 with (rfl | rfl)
  · rcases hox with rfl
    exact False.elim (farkas_3 (px := 5) (o1 := 35) (o2 := 22) (ox := 29) (c1 := 2) (c2 := 12) (cx := 3) (terms := [(1, 51), (8, 8), (9, 9)]) hweyl hv1 hw1 hw2 hwx (by decide +kernel))
  · rcases hox with rfl
    exact False.elim (farkas_3 (px := 5) (o1 := 35) (o2 := 23) (ox := 29) (c1 := 2) (c2 := 12) (cx := 3) (terms := [(4, 35), (9, 91), (10, 99)]) hweyl hv1 hw1 hw2 hwx (by decide +kernel))

private lemma l3_fk_13_6_40_ck1 : checkBadOk 13 40 0 13 6 [15] = true := by decide +kernel
private lemma l3_fk_13_6_40_ck2 : checkBadOk 13 40 7 13 6 [35] = true := by decide +kernel
private lemma l3_fk_13_6_40 (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 13).sigma) (hv7 : canonProjInt 7 v = (stateData 7 6).sigma)
    (hv13 : canonProjInt 13 v = (stateData 13 40).sigma) : Conjecture5At 3 n := by
  rcases bad_jump_c13 (by decide) l3_fk_13_6_40_ck1 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o1, ho1, hw1⟩; · exact h
  rcases bad_jump_c13 (by decide) l3_fk_13_6_40_ck2 hvq v hweyl hsph hv5 hv7 hv13 with h | ⟨o2, ho2, hw2⟩; · exact h
  have hv1 := sphere_v1_pos hweyl hsph
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho1 ho2
  exact False.elim (farkas_2 (o1 := 15) (o2 := 35) (c1 := 0) (c2 := 7) (terms := [(1, 209), (4, 25), (7, 24)]) hweyl hv1 (ho1 ▸ hw1) (ho2 ▸ hw2) (by decide +kernel))

/-! ### Section 6: Complete `38,220 / 38,220` Closure & Final Triple `(0, 14, 63)` -/

private def l3FkKeys : List (ℕ × ℕ × ℕ) := [(0, 14, 11), (0, 14, 39), (6, 20, 71), (7, 25, 78), (11, 7, 60), (12, 15, 47), (13, 6, 40)]

private def allDecInRange (s5 s7 : ℕ) (l : List (ℕ × ℕ)) (rem : List ℕ) : Bool :=
  match rem with
  | [] => true
  | c :: cs =>
    if l3FkKeys.contains (s5, s7, c) || (Nat.beq s5 0 && Nat.beq s7 14 && Nat.beq c 63) then
      allDecInRange s5 s7 l cs
    else
      match l with
      | [] => false
      | (x, _) :: xs => if Nat.beq x c then allDecInRange s5 s7 xs cs else false

private lemma allDecInRange_sound {s5 s7 : ℕ} {l : List (ℕ × ℕ)} {rem : List ℕ}
    (h : allDecInRange s5 s7 l rem = true) {c : ℕ} (hc : c ∈ rem) :
    l3FkKeys.contains (s5, s7, c) = true ∨ (s5 = 0 ∧ s7 = 14 ∧ c = 63) ∨ ∃ op, (c, op) ∈ l := by
  induction rem generalizing l with
  | nil => simp at hc
  | cons r rs ih =>
    unfold allDecInRange at h
    split at h
    · rename_i hskip
      rcases List.mem_cons.mp hc with rfl | hrs
      · simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hskip
        rcases hskip with hfk | ⟨⟨rfl, rfl⟩, rfl⟩
        · exact Or.inl hfk
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact ih h hrs
    · split at h
      · simp at h
      · rename_i x op xs
        split at h
        · rename_i heq
          have hxr : x = r := Nat.beq_eq.mp heq
          rcases List.mem_cons.mp hc with rfl | hrs
          · exact Or.inr (Or.inr ⟨op, by subst hxr; exact List.mem_cons_self⟩)
          · rcases ih h hrs with h1 | h2 | ⟨op', hop'⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨op', List.mem_cons_of_mem _ hop'⟩)
        · simp at h

def l3DecG0 : List (ℕ × ℕ) := [(0, 0), (1, 4), (2, 6), (3, 7), (4, 5), (5, 5), (6, 0), (7, 7), (8, 6), (9, 1), (10, 4), (12, 1), (13, 2), (14, 3), (15, 0), (16, 10), (17, 6), (18, 0), (19, 2), (20, 3), (21, 1), (22, 4), (23, 2), (24, 1), (25, 0), (26, 3), (27, 1), (28, 8), (29, 8), (30, 5), (31, 2), (32, 6), (33, 7), (34, 3), (35, 4), (36, 8), (37, 8), (38, 0), (40, 0), (41, 2), (42, 3), (43, 1), (44, 10), (45, 4), (46, 1), (47, 2), (48, 3), (49, 0), (50, 5), (51, 0), (52, 6), (53, 5), (54, 9), (55, 2), (56, 9), (57, 9), (58, 3), (59, 9), (60, 4), (61, 7), (62, 1), (64, 2), (65, 0), (66, 1), (67, 3), (68, 10), (69, 1), (70, 2), (71, 3), (72, 0), (73, 5), (74, 0), (75, 2), (76, 3), (77, 1), (78, 4), (79, 6), (80, 1), (81, 5), (82, 4), (83, 0), (84, 7), (85, 2), (86, 6), (87, 5), (88, 4), (89, 7), (90, 8)]
private lemma l3DecG0_ok : l3DecG0.all (fun (s13, op) => decide (s13 < 91) && checkC13To inWStar 0 14 s13 op) = true := by decide +kernel
private lemma cov_bad_0_14 : allDecInRange 0 14 l3DecG0 (List.range 91) = true := by decide +kernel
def l3DecG1 : List (ℕ × ℕ) := [(0, 0), (1, 4), (2, 6), (3, 7), (4, 5), (5, 5), (6, 0), (7, 7), (8, 6), (9, 1), (10, 4), (11, 11), (12, 1), (13, 2), (14, 3), (15, 0), (16, 10), (17, 6), (18, 0), (19, 2), (20, 3), (21, 1), (22, 4), (23, 2), (24, 1), (25, 0), (26, 3), (27, 1), (28, 8), (29, 8), (30, 5), (31, 2), (32, 6), (33, 7), (34, 3), (35, 4), (36, 8), (37, 8), (38, 0), (39, 11), (40, 0), (41, 2), (42, 3), (43, 1), (44, 10), (45, 4), (46, 1), (47, 2), (48, 3), (49, 0), (50, 5), (51, 0), (52, 6), (53, 5), (54, 9), (55, 2), (56, 9), (57, 9), (58, 3), (59, 9), (60, 4), (61, 7), (62, 1), (63, 12), (64, 2), (65, 0), (66, 1), (67, 3), (68, 10), (69, 1), (70, 2), (71, 3), (72, 0), (73, 5), (74, 0), (75, 2), (76, 3), (77, 1), (78, 4), (79, 6), (80, 1), (81, 5), (82, 4), (83, 0), (84, 7), (85, 2), (86, 6), (87, 5), (88, 4), (89, 7), (90, 8)]
private lemma l3DecG1_ok : l3DecG1.all (fun (s13, op) => decide (s13 < 91) && checkC13To inWStar 5 3 s13 op) = true := by decide +kernel
private lemma cov_bad_5_3 : allDecInRange 5 3 l3DecG1 (List.range 91) = true := by decide +kernel
def l3DecG2 : List (ℕ × ℕ) := [(0, 0), (1, 4), (2, 10), (3, 7), (4, 5), (5, 5), (6, 0), (7, 7), (8, 12), (9, 1), (10, 4), (11, 11), (12, 1), (13, 2), (14, 4), (15, 0), (16, 10), (17, 7), (18, 0), (19, 2), (20, 10), (21, 1), (22, 4), (23, 2), (24, 1), (25, 0), (26, 11), (27, 1), (28, 8), (29, 8), (30, 5), (31, 2), (32, 8), (33, 7), (34, 8), (35, 4), (36, 8), (37, 8), (38, 0), (39, 11), (40, 0), (41, 2), (42, 5), (43, 1), (44, 10), (45, 4), (46, 1), (47, 2), (48, 13), (49, 0), (50, 5), (51, 0), (52, 9), (53, 5), (54, 9), (55, 2), (56, 9), (57, 9), (58, 9), (59, 9), (60, 4), (61, 7), (62, 1), (63, 12), (64, 2), (65, 0), (66, 1), (67, 7), (68, 10), (69, 1), (70, 2), (72, 0), (73, 5), (74, 0), (75, 2), (76, 12), (77, 1), (78, 4), (79, 13), (80, 1), (81, 5), (82, 4), (83, 0), (84, 7), (85, 2), (86, 11), (87, 5), (88, 4), (89, 7), (90, 8)]
private lemma l3DecG2_ok : l3DecG2.all (fun (s13, op) => decide (s13 < 91) && checkC13To inWStar 6 20 s13 op) = true := by decide +kernel
private lemma cov_bad_6_20 : allDecInRange 6 20 l3DecG2 (List.range 91) = true := by decide +kernel
def l3DecG3 : List (ℕ × ℕ) := [(0, 0), (1, 4), (2, 6), (3, 7), (4, 5), (5, 5), (6, 0), (7, 7), (8, 6), (9, 1), (10, 4), (11, 11), (12, 1), (13, 2), (14, 4), (15, 0), (16, 10), (17, 6), (18, 0), (19, 2), (20, 10), (21, 1), (22, 4), (23, 2), (24, 1), (25, 0), (26, 11), (27, 1), (28, 8), (29, 8), (30, 5), (31, 2), (32, 6), (33, 7), (34, 8), (35, 4), (36, 8), (37, 8), (38, 0), (39, 11), (40, 0), (41, 2), (42, 5), (43, 1), (44, 10), (45, 4), (46, 1), (47, 2), (48, 13), (49, 0), (50, 5), (51, 0), (52, 6), (53, 5), (54, 9), (55, 2), (56, 9), (57, 9), (58, 9), (59, 9), (60, 4), (61, 7), (62, 1), (63, 12), (64, 2), (65, 0), (66, 1), (67, 7), (68, 10), (69, 1), (70, 2), (71, 6), (72, 0), (73, 5), (74, 0), (75, 2), (76, 12), (77, 1), (78, 4), (79, 6), (80, 1), (81, 5), (82, 4), (83, 0), (84, 7), (85, 2), (86, 6), (87, 5), (88, 4), (89, 7), (90, 8)]
private lemma l3DecG3_ok : l3DecG3.all (fun (s13, op) => decide (s13 < 91) && checkC13To inWStar 7 17 s13 op) = true := by decide +kernel
private lemma cov_bad_7_17 : allDecInRange 7 17 l3DecG3 (List.range 91) = true := by decide +kernel
def l3DecG4 : List (ℕ × ℕ) := [(0, 0), (1, 4), (2, 6), (3, 7), (4, 5), (5, 5), (6, 0), (7, 7), (8, 6), (9, 1), (10, 4), (11, 11), (12, 1), (13, 2), (14, 3), (15, 0), (16, 10), (17, 6), (18, 0), (19, 2), (20, 3), (21, 1), (22, 4), (23, 2), (24, 1), (25, 0), (26, 3), (27, 1), (28, 8), (29, 8), (30, 5), (31, 2), (32, 6), (33, 7), (34, 3), (35, 4), (36, 8), (37, 8), (38, 0), (39, 11), (40, 0), (41, 2), (42, 3), (43, 1), (44, 10), (45, 4), (46, 1), (47, 2), (48, 3), (49, 0), (50, 5), (51, 0), (52, 6), (53, 5), (54, 13), (55, 2), (56, 10), (57, 11), (58, 3), (59, 12), (60, 4), (61, 7), (62, 1), (63, 12), (64, 2), (65, 0), (66, 1), (67, 3), (68, 10), (69, 1), (70, 2), (71, 3), (72, 0), (73, 5), (74, 0), (75, 2), (76, 3), (77, 1), (78, 4), (79, 6), (80, 1), (81, 5), (82, 4), (83, 0), (84, 7), (85, 2), (86, 6), (87, 5), (88, 4), (89, 7), (90, 8)]
private lemma l3DecG4_ok : l3DecG4.all (fun (s13, op) => decide (s13 < 91) && checkC13To inWStar 7 19 s13 op) = true := by decide +kernel
private lemma cov_bad_7_19 : allDecInRange 7 19 l3DecG4 (List.range 91) = true := by decide +kernel
def l3DecG5 : List (ℕ × ℕ) := [(0, 0), (1, 12), (2, 10), (3, 7), (4, 5), (5, 5), (6, 0), (7, 7), (8, 12), (9, 1), (10, 11), (11, 11), (12, 1), (13, 2), (14, 3), (15, 0), (16, 10), (17, 7), (18, 0), (19, 2), (20, 3), (21, 1), (22, 5), (23, 2), (24, 1), (25, 0), (26, 3), (27, 1), (28, 8), (29, 8), (30, 5), (31, 2), (32, 8), (33, 7), (34, 3), (35, 8), (36, 8), (37, 8), (38, 0), (39, 11), (40, 0), (41, 2), (42, 3), (43, 1), (44, 10), (45, 7), (46, 1), (47, 2), (48, 3), (49, 0), (50, 5), (51, 0), (52, 9), (53, 5), (54, 9), (55, 2), (56, 9), (57, 9), (58, 3), (59, 9), (60, 9), (61, 7), (62, 1), (63, 12), (64, 2), (65, 0), (66, 1), (67, 3), (68, 10), (69, 1), (70, 2), (71, 3), (72, 0), (73, 5), (74, 0), (75, 2), (76, 3), (77, 1), (79, 13), (80, 1), (81, 5), (82, 10), (83, 0), (84, 7), (85, 2), (86, 11), (87, 5), (88, 13), (89, 7), (90, 8)]
private lemma l3DecG5_ok : l3DecG5.all (fun (s13, op) => decide (s13 < 91) && checkC13To inWStar 7 25 s13 op) = true := by decide +kernel
private lemma cov_bad_7_25 : allDecInRange 7 25 l3DecG5 (List.range 91) = true := by decide +kernel
def l3DecG6 : List (ℕ × ℕ) := [(0, 0), (1, 12), (2, 6), (3, 7), (4, 5), (5, 5), (6, 0), (7, 7), (8, 6), (9, 1), (10, 11), (11, 11), (12, 1), (13, 2), (14, 3), (15, 0), (16, 10), (17, 6), (18, 0), (19, 2), (20, 3), (21, 1), (22, 5), (23, 2), (24, 1), (25, 0), (26, 3), (27, 1), (28, 8), (29, 8), (30, 5), (31, 2), (32, 6), (33, 7), (34, 3), (35, 8), (36, 8), (37, 8), (38, 0), (39, 11), (40, 0), (41, 2), (42, 3), (43, 1), (44, 10), (45, 7), (46, 1), (47, 2), (48, 3), (49, 0), (50, 5), (51, 0), (52, 6), (53, 5), (54, 13), (55, 2), (56, 10), (57, 11), (58, 3), (59, 12), (61, 7), (62, 1), (63, 12), (64, 2), (65, 0), (66, 1), (67, 3), (68, 10), (69, 1), (70, 2), (71, 3), (72, 0), (73, 5), (74, 0), (75, 2), (76, 3), (77, 1), (78, 6), (79, 6), (80, 1), (81, 5), (82, 10), (83, 0), (84, 7), (85, 2), (86, 6), (87, 5), (88, 13), (89, 7), (90, 8)]
private lemma l3DecG6_ok : l3DecG6.all (fun (s13, op) => decide (s13 < 91) && checkC13To inWStar 11 7 s13 op) = true := by decide +kernel
private lemma cov_bad_11_7 : allDecInRange 11 7 l3DecG6 (List.range 91) = true := by decide +kernel
def l3DecG7 : List (ℕ × ℕ) := [(0, 0), (1, 4), (2, 10), (3, 7), (4, 5), (5, 5), (6, 0), (7, 7), (8, 12), (9, 1), (10, 4), (11, 11), (12, 1), (13, 2), (14, 3), (15, 0), (16, 10), (17, 7), (18, 0), (19, 2), (20, 3), (21, 1), (22, 4), (23, 2), (24, 1), (25, 0), (26, 3), (27, 1), (28, 8), (29, 8), (30, 5), (31, 2), (32, 8), (33, 7), (34, 3), (35, 4), (36, 8), (37, 8), (38, 0), (39, 11), (40, 0), (41, 2), (42, 3), (43, 1), (44, 10), (45, 4), (46, 1), (47, 2), (48, 3), (49, 0), (50, 5), (51, 0), (52, 9), (53, 5), (54, 9), (55, 2), (56, 9), (57, 9), (58, 3), (59, 9), (60, 4), (61, 7), (62, 1), (63, 12), (64, 2), (65, 0), (66, 1), (67, 3), (68, 10), (69, 1), (70, 2), (71, 3), (72, 0), (73, 5), (74, 0), (75, 2), (76, 3), (77, 1), (78, 4), (79, 13), (80, 1), (81, 5), (82, 4), (83, 0), (84, 7), (85, 2), (86, 11), (87, 5), (88, 4), (89, 7), (90, 8)]
private lemma l3DecG7_ok : l3DecG7.all (fun (s13, op) => decide (s13 < 91) && checkC13To inWStar 11 10 s13 op) = true := by decide +kernel
private lemma cov_bad_11_10 : allDecInRange 11 10 l3DecG7 (List.range 91) = true := by decide +kernel
def l3DecG8 : List (ℕ × ℕ) := [(0, 0), (1, 4), (2, 6), (3, 7), (4, 5), (5, 5), (6, 0), (7, 7), (8, 6), (9, 1), (10, 4), (11, 11), (12, 1), (13, 2), (14, 3), (15, 0), (16, 10), (17, 6), (18, 0), (19, 2), (20, 3), (21, 1), (22, 4), (23, 2), (24, 1), (25, 0), (26, 3), (27, 1), (28, 8), (29, 8), (30, 5), (31, 2), (32, 6), (33, 7), (34, 3), (35, 4), (36, 8), (37, 8), (38, 0), (39, 11), (40, 0), (41, 2), (42, 3), (43, 1), (44, 10), (45, 4), (46, 1), (47, 2), (48, 3), (49, 0), (50, 5), (51, 0), (52, 6), (53, 5), (54, 9), (55, 2), (56, 9), (57, 9), (58, 3), (59, 9), (60, 4), (61, 7), (62, 1), (63, 12), (64, 2), (65, 0), (66, 1), (67, 3), (68, 10), (69, 1), (70, 2), (71, 3), (72, 0), (73, 5), (74, 0), (75, 2), (76, 3), (77, 1), (78, 4), (79, 6), (80, 1), (81, 5), (82, 4), (83, 0), (84, 7), (85, 2), (86, 6), (87, 5), (88, 4), (89, 7), (90, 8)]
private lemma l3DecG8_ok : l3DecG8.all (fun (s13, op) => decide (s13 < 91) && checkC13To inWStar 12 9 s13 op) = true := by decide +kernel
private lemma cov_bad_12_9 : allDecInRange 12 9 l3DecG8 (List.range 91) = true := by decide +kernel
def l3DecG9 : List (ℕ × ℕ) := [(0, 0), (1, 4), (2, 6), (3, 7), (4, 5), (5, 5), (6, 0), (7, 7), (8, 6), (9, 1), (10, 4), (11, 11), (12, 1), (13, 5), (14, 3), (15, 0), (16, 10), (17, 6), (18, 0), (19, 11), (20, 3), (21, 1), (22, 4), (23, 10), (24, 1), (25, 0), (26, 3), (27, 1), (28, 8), (29, 8), (30, 5), (31, 8), (32, 6), (33, 7), (34, 3), (35, 4), (36, 8), (37, 8), (38, 0), (39, 11), (40, 0), (41, 4), (42, 3), (43, 1), (44, 10), (45, 4), (46, 1), (48, 3), (49, 0), (50, 5), (51, 0), (52, 6), (53, 5), (54, 9), (55, 9), (56, 9), (57, 9), (58, 3), (59, 9), (60, 4), (61, 7), (62, 1), (63, 13), (64, 6), (65, 0), (66, 1), (67, 3), (68, 10), (69, 1), (70, 7), (71, 3), (72, 0), (73, 5), (74, 0), (75, 13), (76, 3), (77, 1), (78, 4), (79, 6), (80, 1), (81, 5), (82, 4), (83, 0), (84, 7), (85, 3), (86, 6), (87, 5), (88, 4), (89, 7), (90, 8)]
private lemma l3DecG9_ok : l3DecG9.all (fun (s13, op) => decide (s13 < 91) && checkC13To inWStar 12 15 s13 op) = true := by decide +kernel
private lemma cov_bad_12_15 : allDecInRange 12 15 l3DecG9 (List.range 91) = true := by decide +kernel
def l3DecG10 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 6), (3, 11), (4, 5), (5, 5), (6, 2), (7, 13), (8, 6), (9, 1), (10, 4), (11, 11), (12, 1), (13, 2), (14, 3), (15, 6), (16, 10), (17, 6), (18, 12), (19, 2), (20, 3), (21, 1), (22, 4), (23, 2), (24, 1), (25, 13), (26, 3), (27, 1), (28, 8), (29, 8), (30, 5), (31, 2), (32, 6), (33, 8), (34, 3), (35, 4), (36, 8), (37, 8), (38, 8), (39, 11), (41, 2), (42, 3), (43, 1), (44, 10), (45, 4), (46, 1), (47, 2), (48, 3), (49, 10), (50, 5), (51, 9), (52, 6), (53, 5), (54, 9), (55, 2), (56, 9), (57, 9), (58, 3), (59, 9), (60, 4), (61, 9), (62, 1), (63, 12), (64, 2), (65, 4), (66, 1), (67, 3), (68, 10), (69, 1), (70, 2), (71, 3), (72, 5), (73, 5), (74, 11), (75, 2), (76, 3), (77, 1), (78, 4), (79, 6), (80, 1), (81, 5), (82, 4), (83, 3), (84, 12), (85, 2), (86, 6), (87, 5), (88, 4), (89, 10), (90, 8)]
private lemma l3DecG10_ok : l3DecG10.all (fun (s13, op) => decide (s13 < 91) && checkC13To inWStar 13 6 s13 op) = true := by decide +kernel
private lemma cov_bad_13_6 : allDecInRange 13 6 l3DecG10 (List.range 91) = true := by decide +kernel
private lemma wstar_or_bad11 : ((List.range 15).all fun s5 => (List.range 28).all fun s7 => inWStar s5 s7 || ((Nat.beq s5 0 && Nat.beq s7 14) || (Nat.beq s5 5 && Nat.beq s7 3) || (Nat.beq s5 6 && Nat.beq s7 20) || (Nat.beq s5 7 && Nat.beq s7 17) || (Nat.beq s5 7 && Nat.beq s7 19) || (Nat.beq s5 7 && Nat.beq s7 25) || (Nat.beq s5 11 && Nat.beq s7 7) || (Nat.beq s5 11 && Nat.beq s7 10) || (Nat.beq s5 12 && Nat.beq s7 9) || (Nat.beq s5 12 && Nat.beq s7 15) || (Nat.beq s5 13 && Nat.beq s7 6))) = true := by decide +kernel

private lemma w38219_sound {s5 s7 s13 : ℕ} (hs5 : s5 < 15) (hs7 : s7 < 28) (hs13 : s13 < 91)
    (hne_final : ¬ (s5 = 0 ∧ s7 = 14 ∧ s13 = 63))
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma)
    (hv13 : canonProjInt 13 v = (stateData 13 s13).sigma) : Conjecture5At 3 n := by
  have hb := List.all_eq_true.mp (List.all_eq_true.mp wstar_or_bad11 s5 (List.mem_range.mpr hs5)) s7 (List.mem_range.mpr hs7)
  have hfrom_fk : l3FkKeys.contains (s5, s7, s13) = true → Conjecture5At 3 n := by
    intro hfk
    rw [List.contains_iff_mem] at hfk
    simp only [l3FkKeys, List.mem_cons, List.not_mem_nil, or_false] at hfk
    rcases hfk with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · rcases Prod.mk.inj h0 with ⟨rfl, htmp⟩; rcases Prod.mk.inj htmp with ⟨rfl, rfl⟩; exact l3_fk_0_14_11 n v hvq hweyl hsph hv5 hv7 hv13
    · rcases Prod.mk.inj h1 with ⟨rfl, htmp⟩; rcases Prod.mk.inj htmp with ⟨rfl, rfl⟩; exact l3_fk_0_14_39 n v hvq hweyl hsph hv5 hv7 hv13
    · rcases Prod.mk.inj h2 with ⟨rfl, htmp⟩; rcases Prod.mk.inj htmp with ⟨rfl, rfl⟩; exact l3_fk_6_20_71 n v hvq hweyl hsph hv5 hv7 hv13
    · rcases Prod.mk.inj h3 with ⟨rfl, htmp⟩; rcases Prod.mk.inj htmp with ⟨rfl, rfl⟩; exact l3_fk_7_25_78 n v hvq hweyl hsph hv5 hv7 hv13
    · rcases Prod.mk.inj h4 with ⟨rfl, htmp⟩; rcases Prod.mk.inj htmp with ⟨rfl, rfl⟩; exact l3_fk_11_7_60 n v hvq hweyl hsph hv5 hv7 hv13
    · rcases Prod.mk.inj h5 with ⟨rfl, htmp⟩; rcases Prod.mk.inj htmp with ⟨rfl, rfl⟩; exact l3_fk_12_15_47 n v hvq hweyl hsph hv5 hv7 hv13
    · rcases Prod.mk.inj h6 with ⟨rfl, htmp⟩; rcases Prod.mk.inj htmp with ⟨rfl, rfl⟩; exact l3_fk_13_6_40 n v hvq hweyl hsph hv5 hv7 hv13
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hb
  rcases hb with hws | ((((((((((hb0 | hb1) | hb2) | hb3) | hb4) | hb5) | hb6) | hb7) | hb8) | hb9) | hb10)
  · exact wstar_sound hs5 hs7 hws n v hvq hweyl hsph hv5 hv7
  · rcases hb0 with ⟨rfl, rfl⟩
    rcases allDecInRange_sound cov_bad_0_14 (List.mem_range.mpr hs13) with hfk | hfin | ⟨op, hop⟩
    · exact hfrom_fk hfk
    · exact absurd hfin hne_final
    · have hok := List.all_eq_true.mp l3DecG0_ok (s13, op) hop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact c13_to_sound (fun a b ha hb h' w hw hs h5' h7' => wstar_sound ha hb h' n w hvq hw hs h5' h7') hok.1 hok.2 hvq v hweyl hsph hv5 hv7 hv13
  · rcases hb1 with ⟨rfl, rfl⟩
    rcases allDecInRange_sound cov_bad_5_3 (List.mem_range.mpr hs13) with hfk | hfin | ⟨op, hop⟩
    · exact hfrom_fk hfk
    · exact absurd hfin hne_final
    · have hok := List.all_eq_true.mp l3DecG1_ok (s13, op) hop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact c13_to_sound (fun a b ha hb h' w hw hs h5' h7' => wstar_sound ha hb h' n w hvq hw hs h5' h7') hok.1 hok.2 hvq v hweyl hsph hv5 hv7 hv13
  · rcases hb2 with ⟨rfl, rfl⟩
    rcases allDecInRange_sound cov_bad_6_20 (List.mem_range.mpr hs13) with hfk | hfin | ⟨op, hop⟩
    · exact hfrom_fk hfk
    · exact absurd hfin hne_final
    · have hok := List.all_eq_true.mp l3DecG2_ok (s13, op) hop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact c13_to_sound (fun a b ha hb h' w hw hs h5' h7' => wstar_sound ha hb h' n w hvq hw hs h5' h7') hok.1 hok.2 hvq v hweyl hsph hv5 hv7 hv13
  · rcases hb3 with ⟨rfl, rfl⟩
    rcases allDecInRange_sound cov_bad_7_17 (List.mem_range.mpr hs13) with hfk | hfin | ⟨op, hop⟩
    · exact hfrom_fk hfk
    · exact absurd hfin hne_final
    · have hok := List.all_eq_true.mp l3DecG3_ok (s13, op) hop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact c13_to_sound (fun a b ha hb h' w hw hs h5' h7' => wstar_sound ha hb h' n w hvq hw hs h5' h7') hok.1 hok.2 hvq v hweyl hsph hv5 hv7 hv13
  · rcases hb4 with ⟨rfl, rfl⟩
    rcases allDecInRange_sound cov_bad_7_19 (List.mem_range.mpr hs13) with hfk | hfin | ⟨op, hop⟩
    · exact hfrom_fk hfk
    · exact absurd hfin hne_final
    · have hok := List.all_eq_true.mp l3DecG4_ok (s13, op) hop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact c13_to_sound (fun a b ha hb h' w hw hs h5' h7' => wstar_sound ha hb h' n w hvq hw hs h5' h7') hok.1 hok.2 hvq v hweyl hsph hv5 hv7 hv13
  · rcases hb5 with ⟨rfl, rfl⟩
    rcases allDecInRange_sound cov_bad_7_25 (List.mem_range.mpr hs13) with hfk | hfin | ⟨op, hop⟩
    · exact hfrom_fk hfk
    · exact absurd hfin hne_final
    · have hok := List.all_eq_true.mp l3DecG5_ok (s13, op) hop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact c13_to_sound (fun a b ha hb h' w hw hs h5' h7' => wstar_sound ha hb h' n w hvq hw hs h5' h7') hok.1 hok.2 hvq v hweyl hsph hv5 hv7 hv13
  · rcases hb6 with ⟨rfl, rfl⟩
    rcases allDecInRange_sound cov_bad_11_7 (List.mem_range.mpr hs13) with hfk | hfin | ⟨op, hop⟩
    · exact hfrom_fk hfk
    · exact absurd hfin hne_final
    · have hok := List.all_eq_true.mp l3DecG6_ok (s13, op) hop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact c13_to_sound (fun a b ha hb h' w hw hs h5' h7' => wstar_sound ha hb h' n w hvq hw hs h5' h7') hok.1 hok.2 hvq v hweyl hsph hv5 hv7 hv13
  · rcases hb7 with ⟨rfl, rfl⟩
    rcases allDecInRange_sound cov_bad_11_10 (List.mem_range.mpr hs13) with hfk | hfin | ⟨op, hop⟩
    · exact hfrom_fk hfk
    · exact absurd hfin hne_final
    · have hok := List.all_eq_true.mp l3DecG7_ok (s13, op) hop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact c13_to_sound (fun a b ha hb h' w hw hs h5' h7' => wstar_sound ha hb h' n w hvq hw hs h5' h7') hok.1 hok.2 hvq v hweyl hsph hv5 hv7 hv13
  · rcases hb8 with ⟨rfl, rfl⟩
    rcases allDecInRange_sound cov_bad_12_9 (List.mem_range.mpr hs13) with hfk | hfin | ⟨op, hop⟩
    · exact hfrom_fk hfk
    · exact absurd hfin hne_final
    · have hok := List.all_eq_true.mp l3DecG8_ok (s13, op) hop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact c13_to_sound (fun a b ha hb h' w hw hs h5' h7' => wstar_sound ha hb h' n w hvq hw hs h5' h7') hok.1 hok.2 hvq v hweyl hsph hv5 hv7 hv13
  · rcases hb9 with ⟨rfl, rfl⟩
    rcases allDecInRange_sound cov_bad_12_15 (List.mem_range.mpr hs13) with hfk | hfin | ⟨op, hop⟩
    · exact hfrom_fk hfk
    · exact absurd hfin hne_final
    · have hok := List.all_eq_true.mp l3DecG9_ok (s13, op) hop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact c13_to_sound (fun a b ha hb h' w hw hs h5' h7' => wstar_sound ha hb h' n w hvq hw hs h5' h7') hok.1 hok.2 hvq v hweyl hsph hv5 hv7 hv13
  · rcases hb10 with ⟨rfl, rfl⟩
    rcases allDecInRange_sound cov_bad_13_6 (List.mem_range.mpr hs13) with hfk | hfin | ⟨op, hop⟩
    · exact hfrom_fk hfk
    · exact absurd hfin hne_final
    · have hok := List.all_eq_true.mp l3DecG10_ok (s13, op) hop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact c13_to_sound (fun a b ha hb h' w hw hs h5' h7' => wstar_sound ha hb h' n w hvq hw hs h5' h7') hok.1 hok.2 hvq v hweyl hsph hv5 hv7 hv13

private def checkFinalAvoid : Bool :=
  ((stateData 13 63).op0 == 12 || (stateData 13 63).op1 == 12) &&
  (opData 13 12).cch.all fun oi =>
    let n5 := nextStateIdx 5 13 oi 12 0
    let n7 := nextStateIdx 7 13 oi 12 14
    (tangentLinePts 13 (opData 13 12) (stateData 13 63).sigma).all fun τ =>
      let n13 := nextSelfIdx 13 oi τ
      n5 < 15 && n7 < 28 && n13 < 91 && !(Nat.beq n5 0 && Nat.beq n7 14 && Nat.beq n13 63)

private lemma final_avoid_ok : checkFinalAvoid = true := by decide +kernel

theorem all_states_5_7_13_sound {s5 s7 s13 : ℕ} (hs5 : s5 < 15) (hs7 : s7 < 28) (hs13 : s13 < 91)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValidQ n) (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma) (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma)
    (hv13 : canonProjInt 13 v = (stateData 13 s13).sigma) : Conjecture5At 3 n := by
  by_cases hf : s5 = 0 ∧ s7 = 14 ∧ s13 = 63
  · rcases hf with ⟨rfl, rfl, rfl⟩
    have hchk := final_avoid_ok
    simp only [checkFinalAvoid, Bool.and_eq_true] at hchk
    obtain ⟨oi, w', _, hcch, hww, _, hws, h5, h7, τ, hτ, _, hτeq⟩ :=
      apply_jump_57 (p := 13) (by decide) (len13 ▸ hs13) hchk.1 hvq v hweyl hsph hv13 hv5 hv7
    have hall := List.all_eq_true.mp (List.all_eq_true.mp hchk.2 oi hcch) τ hτ
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at hall
    have hn5 := findStateIdx_sound (q := 5) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
    have hn7 := findStateIdx_sound (q := 7) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
    have hn13 := findStateIdx_sound (q := 13) (by decide) w' (stateValidQ_res (by decide) hvq w' hws)
    have he5 : findStateIdx 5 (canonProjInt 5 w') = nextStateIdx 5 13 oi 12 0 := by rw [h5 (by decide)]; rfl
    have he7 : findStateIdx 7 (canonProjInt 7 w') = nextStateIdx 7 13 oi 12 14 := by rw [h7 (by decide)]; rfl
    have he13 : findStateIdx 13 (canonProjInt 13 w') = nextSelfIdx 13 oi τ := by rw [hτeq]; rfl
    have hne : ¬ (nextStateIdx 5 13 oi 12 0 = 0 ∧ nextStateIdx 7 13 oi 12 14 = 14 ∧ nextSelfIdx 13 oi τ = 63) := by
      intro ⟨e1, e2, e3⟩; simp [e1, e2, e3] at hall
    exact w38219_sound hall.1.1.1 hall.1.1.2 hall.1.2 hne n w' hvq hww hws (he5 ▸ hn5.2) (he7 ▸ hn7.2) (he13 ▸ hn13.2)
  · exact w38219_sound hs5 hs7 hs13 hf n v hvq hweyl hsph hv5 hv7 hv13

end OeisA160324.SplitWalk5713

/-! ### Section 7: Headline Theorems (`namespace OeisA160324`) -/

namespace OeisA160324

/-- **Split-Prime Same-Sphere Walk Theorem for Conjecture 5 (`m = 3`)**:
For every `n : ℕ` satisfying `(-2(6n+1) / p) = +1` for `p ∈ {5, 7, 13}`
(36 residue classes modulo `455`, asymptotic density `36 / 455 ≈ 7.912%`,
including `12.5%` of all primes `6n + 1`), `Conjecture5At 3 n` holds unconditionally. -/
theorem conjecture5_m3_split_5_7_13 (n : ℕ)
    (h5 : (6 * n + 1) % 5 = 2 ∨ (6 * n + 1) % 5 = 3)
    (h7 : (6 * n + 1) % 7 = 3 ∨ (6 * n + 1) % 7 = 5 ∨ (6 * n + 1) % 7 = 6)
    (h13 : (6 * n + 1) % 13 = 2 ∨ (6 * n + 1) % 13 = 5 ∨ (6 * n + 1) % 13 = 6 ∨
           (6 * n + 1) % 13 = 7 ∨ (6 * n + 1) % 13 = 8 ∨ (6 * n + 1) % 13 = 11) :
    Conjecture5At 3 n := by
  have hvq : SplitWalk5713.stateValidQ n := ⟨by omega, h5, h7, h13⟩
  obtain ⟨s0, t0, u0, hsph0⟩ := sum_three_squares_of_two_mul_odd (6 * n + 1) (by omega)
  obtain ⟨oi, _, hwo⟩ := SplitWalk5713.exists_weyl_o3z (s0, t0, u0)
  let v := SplitWalk5713.matApply (SplitWalk5713.o3zMat oi) (s0, t0, u0)
  have hv_sph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) := by
    have : s0 ^ 2 + t0 ^ 2 + u0 ^ 2 = 2 * (6 * (n : ℤ) + 1) := by exact_mod_cast hsph0.symm
    exact hwo.2.2.2.trans this
  have hv5 := SplitWalk5713.findStateIdx_sound (q := 5) (by decide) v (SplitWalk5713.stateValidQ_res (by decide) hvq v hv_sph)
  have hv7 := SplitWalk5713.findStateIdx_sound (q := 7) (by decide) v (SplitWalk5713.stateValidQ_res (by decide) hvq v hv_sph)
  have hv13 := SplitWalk5713.findStateIdx_sound (q := 13) (by decide) v (SplitWalk5713.stateValidQ_res (by decide) hvq v hv_sph)
  exact SplitWalk5713.all_states_5_7_13_sound
    (SplitWalk5713.len5 ▸ hv5.1) (SplitWalk5713.len7 ▸ hv7.1) (SplitWalk5713.len13 ▸ hv13.1)
    n v hvq ⟨hwo.1, hwo.2.1, hwo.2.2.1⟩ hv_sph hv5.2 hv7.2 hv13.2

/-- **Split-Prime Same-Sphere Walk Theorem for Sun's Conjecture 1**:
For every `n : ℕ` with `6n + 1` in the `36` qualifying residue classes mod `455`
(asymptotic density `36 / 455 ≈ 7.912%`, covering `12.5%` of all primes `6n + 1`),
`0 < a n` holds unconditionally. -/
theorem conjecture1_split_5_7_13 (n : ℕ)
    (h5 : (6 * n + 1) % 5 = 2 ∨ (6 * n + 1) % 5 = 3)
    (h7 : (6 * n + 1) % 7 = 3 ∨ (6 * n + 1) % 7 = 5 ∨ (6 * n + 1) % 7 = 6)
    (h13 : (6 * n + 1) % 13 = 2 ∨ (6 * n + 1) % 13 = 5 ∨ (6 * n + 1) % 13 = 6 ∨
           (6 * n + 1) % 13 = 7 ∨ (6 * n + 1) % 13 = 8 ∨ (6 * n + 1) % 13 = 11) :
    0 < a n :=
  conjecture1_of_conjecture4At_three n ((conjecture5At_three_iff_conjecture4At n).mp (conjecture5_m3_split_5_7_13 n h5 h7 h13))

/-- **Infinitely Many Primes Theorem for Sun's Conjecture 1**:
Via Dirichlet's theorem (`r₀ = 73 mod 2730`), there are infinitely many `n : ℕ` such that
`6 * n + 1` is prime and `0 < a n`, with zero square-divisor hypothesis. -/
theorem conjecture1_infinitely_many_primes (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Nat.Prime (6 * n + 1) ∧ 0 < a n := by
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (6 * N + 1) (q := 2730) (a := 73) (by norm_num) (by decide)
  have hp_eq_mod : p % 2730 = 73 := by simpa [Nat.ModEq] using hp_mod
  let n := p / 6
  have hp_eq : 6 * n + 1 = p := by omega
  refine ⟨n, by omega, by rwa [hp_eq], conjecture1_split_5_7_13 n ?_ ?_ ?_⟩
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))

end OeisA160324
