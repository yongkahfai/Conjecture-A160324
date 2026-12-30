module

public import OeisA160324_SplitWalk513WStar

/-! # Phase 11 (`v10.0`) — Killer Prime `p = 7` Closure on `B₁₄` (`392` triples, `0` survivors) -/

@[expose] public section

namespace OeisA160324.SplitWalk513

open OeisA160324.SplitWalk5713

private def ops7L : List OpData := ops7List
private def sts7L : List StateData := states7List
private lemma ops7_ok : ops7L.all (checkOpValid 7) = true := ops7_valid
private lemma sts7_ok : sts7L.all (checkStateValid 7 ops7L) = true := states7_valid
private lemma sts7_comp : checkStatesCompleteFast 7 sts7L = true := by decide +kernel
private lemma len7_eq : sts7L.length = 28 := by decide +kernel

private def escMask7 (bi : ℕ) : ℕ :=
  match bi with
  | 0 => 255
  | 1 => 255
  | 2 => 255
  | 3 => 255
  | 4 => 255
  | 5 => 255
  | 6 => 255
  | 7 => 255
  | 8 => 255
  | 9 => 255
  | 10 => 247
  | 11 => 255
  | 12 => 255
  | 13 => 255
  | _ => 0
private def checkEscRow7 (bi : ℕ) : Bool :=
  let bp := b14List.getD bi (0, 0)
  (List.range 8).all fun opk =>
    !(escMask7 bi).testBit opk || checkOpEscapes 7 ops7L inWStar513 bp.1 bp.2 opk
private lemma esc7_b0_ok : ([0,1] : List ℕ).all checkEscRow7 = true := by decide +kernel
private lemma esc7_b1_ok : ([2,3] : List ℕ).all checkEscRow7 = true := by decide +kernel
private lemma esc7_b2_ok : ([4,5] : List ℕ).all checkEscRow7 = true := by decide +kernel
private lemma esc7_b3_ok : ([6,7] : List ℕ).all checkEscRow7 = true := by decide +kernel
private lemma esc7_b4_ok : ([8,9] : List ℕ).all checkEscRow7 = true := by decide +kernel
private lemma esc7_b5_ok : ([10,11] : List ℕ).all checkEscRow7 = true := by decide +kernel
private lemma esc7_b6_ok : ([12,13] : List ℕ).all checkEscRow7 = true := by decide +kernel
private lemma esc7_ok {bi : ℕ} (hbi : bi < 14) : checkEscRow7 bi = true := by
  have h : bi ∈ [0,1] ∨ bi ∈ [2,3] ∨ bi ∈ [4,5] ∨ bi ∈ [6,7] ∨ bi ∈ [8,9] ∨ bi ∈ [10,11] ∨ bi ∈ [12,13] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  rcases h with h | h | h | h | h | h | h
  · exact List.all_eq_true.mp esc7_b0_ok bi h
  · exact List.all_eq_true.mp esc7_b1_ok bi h
  · exact List.all_eq_true.mp esc7_b2_ok bi h
  · exact List.all_eq_true.mp esc7_b3_ok bi h
  · exact List.all_eq_true.mp esc7_b4_ok bi h
  · exact List.all_eq_true.mp esc7_b5_ok bi h
  · exact List.all_eq_true.mp esc7_b6_ok bi h

private def skip7 : List (ℕ × ℕ × ℕ) := []
private def checkDecRow7 (bi : ℕ) : Bool :=
  let bp := b14List.getD bi (0, 0)
  (List.range 28).all fun sk =>
    let st := sts7L.getD sk zeroStateData
    (escMask7 bi).testBit st.op0 || (escMask7 bi).testBit st.op1 || skip7.contains (bp.1, bp.2, sk)
private lemma dec7_all_ok : (List.range 14).all checkDecRow7 = true := by decide +kernel


private lemma k7_non_it1_sound {s5 s13 sk : ℕ} (hs5 : s5 < 15) (hs13 : s13 < 91) (hsk : sk < sts7L.length)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValid513 n) (hresP : validResQ 7 (2 * (6 * n + 1)) = true)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)
    (hv13 : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma)
    (hvk : canonProjIntP 7 v = (sts7L.getD sk zeroStateData).sigma) : Conjecture5At 3 n := by
  have hwb := List.all_eq_true.mp (List.all_eq_true.mp wStar513_or_b14 s5 (List.mem_range.mpr hs5)) s13 (List.mem_range.mpr hs13)
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hwb
  rcases hwb with hws | hbp
  · exact wStar513_sound hs5 hs13 hws n v hvq hweyl hsph hv5 hv13
  · obtain ⟨bi, hbi_lt, hbi_eq⟩ := List.getElem_of_mem hbp
    have hbi14 : bi < 14 := by rw [show b14List.length = 14 by decide] at hbi_lt; exact hbi_lt
    have hbpd : b14List.getD bi (0, 0) = (s5, s13) := by rw [List.getD_eq_getElem _ _ hbi_lt, hbi_eq]
    have hdec := List.all_eq_true.mp (List.all_eq_true.mp dec7_all_ok bi (List.mem_range.mpr hbi14)) sk (List.mem_range.mpr (len7_eq ▸ hsk))
    simp only [hbpd, Bool.or_eq_true, List.contains_iff_mem] at hdec
    rcases hdec with (h0 | h1) | hskip
    · have hesc := List.all_eq_true.mp (esc7_ok hbi14) (sts7L.getD sk zeroStateData).op0 (List.mem_range.mpr (by
        have hm : sts7L.getD sk zeroStateData ∈ sts7L := by rw [List.getD_eq_getElem _ _ hsk]; exact List.getElem_mem hsk
        have hr := List.all_eq_true.mp sts7_ok _ hm
        simp only [checkStateValid, Bool.and_eq_true, decide_eq_true_eq] at hr
        have hl : ops7L.length = 8 := by decide +kernel
        omega))
      simp only [hbpd, h0, Bool.not_true, Bool.false_or] at hesc
      exact killer_dec_sound (by decide) (by decide) (by decide) ops7_ok sts7_ok
        (fun a b ha hb h' w hww hws h5' h13' => wStar513_sound ha hb h' n w hvq hww hws h5' h13')
        hsk (by simp) hesc hvq hresP v hweyl hsph hv5 hv13 hvk
    · have hesc := List.all_eq_true.mp (esc7_ok hbi14) (sts7L.getD sk zeroStateData).op1 (List.mem_range.mpr (by
        have hm : sts7L.getD sk zeroStateData ∈ sts7L := by rw [List.getD_eq_getElem _ _ hsk]; exact List.getElem_mem hsk
        have hr := List.all_eq_true.mp sts7_ok _ hm
        simp only [checkStateValid, Bool.and_eq_true, decide_eq_true_eq] at hr
        have hl : ops7L.length = 8 := by decide +kernel
        omega))
      simp only [hbpd, h1, Bool.not_true, Bool.false_or] at hesc
      exact killer_dec_sound (by decide) (by decide) (by decide) ops7_ok sts7_ok
        (fun a b ha hb h' w hww hws h5' h13' => wStar513_sound ha hb h' n w hvq hww hws h5' h13')
        hsk (by simp) hesc hvq hresP v hweyl hsph hv5 hv13 hvk
    · simp [skip7] at hskip

theorem killer7_sound (n : ℕ) (hvq : stateValid513 n) (hresP : validResQ 7 (2 * (6 * n + 1)) = true) :
    Conjecture5At 3 n := by
  obtain ⟨s0, t0, u0, hsph0⟩ := sum_three_squares_of_two_mul_odd (6 * n + 1) (by omega)
  obtain ⟨oi, _, hwo⟩ := exists_weyl_o3z (s0, t0, u0)
  let v := matApply (o3zMat oi) (s0, t0, u0)
  have hvs : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) := by
    have : s0 ^ 2 + t0 ^ 2 + u0 ^ 2 = 2 * (6 * (n : ℤ) + 1) := by exact_mod_cast hsph0.symm
    exact hwo.2.2.2.trans this
  have hv5 := findStateIdxList_sound (p := 5) (by decide) states5_completeFast v (stateValid513_res (Or.inr (Or.inl rfl)) hvq v hvs)
  have hv13 := findStateIdxList_sound (p := 13) (by decide) states13_completeFast v (stateValid513_res (Or.inr (Or.inr rfl)) hvq v hvs)
  have hvk := findStateIdxList_sound (p := 7) (by decide) sts7_comp v (sphere_res_of_mod (by decide) v hvs hresP)
  set s5 := findStateIdxList states5List (canonProjIntP 5 v)
  set s13 := findStateIdxList states13List (canonProjIntP 13 v)
  set sk := findStateIdxList sts7L (canonProjIntP 7 v)
  exact k7_non_it1_sound (len5_eq ▸ hv5.1) (len13_eq ▸ hv13.1) hvk.1 n v hvq hresP ⟨hwo.1, hwo.2.1, hwo.2.2.1⟩ hvs hv5.2 hv13.2 hvk.2

end OeisA160324.SplitWalk513
