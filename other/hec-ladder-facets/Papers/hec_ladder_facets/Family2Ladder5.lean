module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two Ladder Families of Facets of the Holographic Entropy Cone",
Hexagon 2612.05294v1 (2026), https://hexagonmath.org/2612.05294v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/hec-ladder-facets/tree/f0c88645a68632d08205919476f2792d7a343a85
-/

public import Papers.hec_ladder_facets.Family2Ladder4

/-!
# Family2Ladder5

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-! ### Bridge from Concrete Subset `M : Fin (6 + k + 1) → Bool` to Zero-Sep Flower / Flower7 -/

theorem ge8SlotRole2_same_block : ∀ s1 s2 : Fin 11,
    ge8SlotRole2 s1 = ge8SlotRole2 s2 →
    (s1.val < 7 ↔ s2.val < 7) ∧ (s1.val < 9 ↔ s2.val < 9) := by decide

theorem decide_le_eq_of_lt_eq {a b c d : Nat}
    (h : decide (a < b) = decide (c < d)) :
    decide (b ≤ a) = decide (d ≤ c) := by
  by_cases h1 : a < b
  · have h2 : c < d := of_decide_eq_true (h.symm.trans (decide_eq_true h1))
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  · have h2 : ¬ (c < d) := fun hc => h1 (of_decide_eq_true (h.trans (decide_eq_true hc)))
    rw [decide_eq_true (by omega), decide_eq_true (by omega)]

theorem bool_prefix_le2 (m : Nat) (hm : m ≤ 2) (f : Fin m → Bool)
    (hmono : ∀ a b : Fin m, a.val < b.val → f b = true → f a = true) :
    ∀ i : Fin m, f i = decide (i.val < sumFin m (fun j => if f j then 1 else 0)) := by
  match m with
  | 0 => intro i; exact Fin.elim0 i
  | 1 =>
    intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    have hsum : sumFin 1 (fun j => if f j then 1 else 0) = if f ⟨0, by decide⟩ then 1 else 0 := by simp [sumFin]
    rw [hsum]
    cases h0 : f ⟨0, by decide⟩ <;> simp
  | 2 =>
    have h01 := hmono ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    intro ⟨iv, hiv⟩
    simp only [sumFin]
    change f ⟨iv, hiv⟩ = decide (iv < (0 + (if f ⟨0, by decide⟩ then 1 else 0)) + (if f ⟨1, by decide⟩ then 1 else 0))
    match iv with
    | 0 =>
      cases hf0 : f ⟨0, by decide⟩ <;> cases hf1 : f ⟨1, by decide⟩
      · rfl
      · exfalso; rw [hf0] at h01; exact Bool.false_ne_true (h01 hf1)
      · rfl
      · rfl
    | 1 =>
      cases hf0 : f ⟨0, by decide⟩ <;> cases hf1 : f ⟨1, by decide⟩
      · rfl
      · exfalso; rw [hf0] at h01; exact Bool.false_ne_true (h01 hf1)
      · rfl
      · rfl
    | _ + 2 => omega
  | _ + 3 => omega

theorem family2_zero_sep_ge8 (k : Nat) (M : Fin (6 + k + 1) → Bool)
    (heven : cardBool M % 2 = 0) (hge8 : 8 ≤ cardBool M)
    (bmask : Nat)
    (hbmask_bit : ∀ q : Fin 7, bmask.testBit q.val = M (liftBaseParty k q))
    (hbmask_lt : bmask < 128)
    (hA_le2 : cardBool (fun p => M p && (partyRole2 k p == ⟨6, by decide⟩)) ≤ 2)
    (hB_le2 : cardBool (fun p => M p && (partyRole2 k p == ⟨7, by decide⟩)) ≤ 2)
    (hcard_split : cardBool M = popMask7 bmask +
      cardBool (fun p => M p && (partyRole2 k p == ⟨6, by decide⟩)) +
      cardBool (fun p => M p && (partyRole2 k p == ⟨7, by decide⟩))) :
    ∃ h : Fin (6 + k + 1), M h = true ∧
      ∀ e ∈ termsL2 k ++ termsR2 k, isSeparating M h e.2 = false := by
  let MA : Fin (6 + k + 1) → Bool := fun p => M p && (partyRole2 k p == ⟨6, by decide⟩)
  let MB : Fin (6 + k + 1) → Bool := fun p => M p && (partyRole2 k p == ⟨7, by decide⟩)
  let nA := cardBool MA
  let nB := cardBool MB
  have hnA : nA ≤ 2 := hA_le2
  have hnB : nB ≤ 2 := hB_le2
  let code := bmask * 9 + nA * 3 + nB
  have hcode_lt : code < 1152 := by dsimp only [code]; omega
  have hchk := (allPow2_eq_true_iff 11 0 _).mp checkGe8_2_all code (Nat.zero_le _) (by omega)
  simp only [hcode_lt, ↓reduceIte] at hchk
  unfold checkGe8Code2 at hchk; dsimp only at hchk
  have hdiv9 : ∀ b x y : Nat, x < 3 → y < 3 →
      (b * 9 + x * 3 + y) / 9 = b ∧ ((b * 9 + x * 3 + y) % 9) / 3 = x ∧ (b * 9 + x * 3 + y) % 3 = y := by omega
  have hdec9 := hdiv9 bmask nA nB (by omega) (by omega)
  rw [show code / 9 = bmask from hdec9.1, show (code % 9) / 3 = nA from hdec9.2.1, show code % 3 = nB from hdec9.2.2] at hchk
  have hsz_ok : (8 ≤ popMask7 bmask + nA + nB && (popMask7 bmask + nA + nB) % 2 == 0) = true := by
    have : popMask7 bmask + nA + nB = cardBool M := hcard_split.symm
    rw [this]; simp [hge8, heven]
  rw [hsz_ok] at hchk; simp only [↓reduceIte] at hchk
  split at hchk
  · rename_i hch_lt
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hact_h, hbaseOk⟩, hstepOk⟩
    let slotFin : Fin 11 := ⟨pickHeavy2Ge8 bmask nA nB, hch_lt⟩
    let slotParty (s : Fin 11) (hs : ge8SlotPresent2 bmask nA nB s = true) : Fin (6 + k + 1) :=
      if h7 : s.val < 7 then liftBaseParty k ⟨s.val, h7⟩
      else if h9 : s.val < 9 then
        sortedTupleOfPred MA ⟨s.val - 7, by unfold ge8SlotPresent2 at hs; simp [h7, h9] at hs; exact hs⟩
      else
        sortedTupleOfPred MB ⟨s.val - 9, by unfold ge8SlotPresent2 at hs; simp [h7, h9] at hs; exact hs⟩
    have hslot_mem : ∀ s hs, M (slotParty s hs) = true := by
      intro s hs; dsimp only [slotParty]
      by_cases h7 : s.val < 7
      · simp only [h7, ↓reduceDIte]
        unfold ge8SlotPresent2 at hs; simp [h7] at hs
        rw [← hbmask_bit ⟨s.val, h7⟩]; exact hs
      · by_cases h9 : s.val < 9
        · simp only [h7, h9, ↓reduceDIte]
          exact ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MA _)).1
        · simp only [h7, h9, ↓reduceDIte]
          exact ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MB _)).1
    have hslot_role : ∀ s hs, partyRole2 k (slotParty s hs) = ge8SlotRole2 s := by
      intro s hs; dsimp only [slotParty]; unfold ge8SlotRole2
      by_cases h7 : s.val < 7
      · simp only [h7, ↓reduceDIte]; rw [partyRole2_liftBaseParty]; unfold baseRoleOfFin7Of2
        by_cases h6 : s.val < 6
        · simp [h6]
        · have hs6 : s.val = 6 := by omega
          simp [hs6]
      · by_cases h9 : s.val < 9
        · have h6 : ¬ (s.val < 6) := by omega
          have hne6 : (s.val == 6) = false := beq_false_of_ne (by omega)
          simp only [h7, h9, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MA _)).2
        · have h6 : ¬ (s.val < 6) := by omega
          have hne6 : (s.val == 6) = false := beq_false_of_ne (by omega)
          simp only [h7, h9, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MB _)).2
    have hslot_inj : ∀ s1 hs1 s2 hs2, slotParty s1 hs1 = slotParty s2 hs2 → s1 = s2 := by
      intro s1 hs1 s2 hs2 heq
      have hr := congrArg (partyRole2 k) heq
      rw [hslot_role s1 hs1, hslot_role s2 hs2] at hr
      rcases ge8SlotRole2_same_block s1 s2 hr with ⟨h7b, h9b⟩
      by_cases h1 : s1.val < 7
      · have h2 : s2.val < 7 := h7b.mp h1
        dsimp only [slotParty] at heq; simp only [h1, h2, ↓reduceDIte] at heq
        have hinj7 := inj_of_strictMono (fun _ _ h => liftBaseParty_strictMono k h) ⟨s1.val, h1⟩ ⟨s2.val, h2⟩ heq
        exact Fin.ext (congrArg (fun x : Fin 7 => x.val) hinj7)
      · have h2 : ¬ (s2.val < 7) := fun h => h1 (h7b.mpr h)
        by_cases h19 : s1.val < 9
        · have h29 : s2.val < 9 := h9b.mp h19
          dsimp only [slotParty] at heq; simp only [h1, h19, h2, h29, ↓reduceDIte] at heq
          have hinjA := inj_of_strictMono (sortedTupleOfPred_strictMono MA) _ _ heq
          have := congrArg Fin.val hinjA; dsimp at this; exact Fin.ext (by omega)
        · have h29 : ¬ (s2.val < 9) := fun h => h19 (h9b.mpr h)
          dsimp only [slotParty] at heq; simp only [h1, h19, h2, h29, ↓reduceDIte] at heq
          have hinjB := inj_of_strictMono (sortedTupleOfPred_strictMono MB) _ _ heq
          have := congrArg Fin.val hinjB; dsimp at this; exact Fin.ext (by omega)
    let hP := slotParty slotFin hact_h
    have hnoSep_of_pat : ∀ (X : Fin (6 + k + 1) → Bool) (pat : Fin 11 → Bool),
        (∀ s hs, X (slotParty s hs) = pat s) →
        (!isSep11 (ge8SlotPresent2 bmask nA nB) pat slotFin) = true →
        isSeparating M hP X = false := by
      intro X pat hmatch hns
      cases hsep : isSeparating M hP X with
      | false => rfl
      | true =>
        exfalso
        have hallM := allFin_eq_true_iff.mp hsep
        have hsep11 : isSep11 (ge8SlotPresent2 bmask nA nB) pat slotFin = true := by
          unfold isSep11; rw [allFin_eq_true_iff]; intro s
          by_cases hcond : (ge8SlotPresent2 bmask nA nB s && (s != slotFin)) = true
          · simp only [hcond, ↓reduceIte]
            rcases (Bool.and_eq_true _ _).mp hcond with ⟨hs, hne⟩
            have hneP : slotParty s hs ≠ hP := fun heq => (bne_iff_ne.mp hne) (hslot_inj s hs slotFin hact_h heq)
            have hm := hallM (slotParty s hs)
            simp only [hslot_mem s hs, bne_iff_ne.mpr hneP, Bool.and_self, ↓reduceIte] at hm
            rw [hmatch s hs, hmatch slotFin hact_h] at hm
            exact hm
          · have hcf : (ge8SlotPresent2 bmask nA nB s && (s != slotFin)) = false :=
              Bool.eq_false_iff.mpr hcond
            simp [hcf]
        rw [hsep11] at hns; simp at hns
    refine ⟨hP, hslot_mem slotFin hact_h, ?_⟩
    intro e he
    have hBaseL_role : ∀ (i : Fin 10) (p : Fin (6 + k + 1)), sub2BaseL k i p = baseRole2L i (partyRole2 k p) := sub2BaseL_eq_baseRole2L k
    have hBaseR_role : ∀ (j : Fin 12) (p : Fin (6 + k + 1)), sub2BaseR k j p = baseRole2R j (partyRole2 k p) := sub2BaseR_eq_baseRole2R k
    have hStepMatch : ∀ (tA tB : Nat) (isA : Bool) (Y : Fin (6 + k + 1) → Bool),
        (∀ p, Y p = (isZRem2 k tA p || isBPre2 k tB p || (if isA then (p.val == 2) || (p.val == 3) else false))) →
        isSeparating M hP Y = false := by
      intro tA tB isA Y hY
      let cA_val : Nat := sumFin nA (fun i => if ((sortedTupleOfPred MA i).val - 6) / 2 < tA then 1 else 0)
      let cB_val : Nat := sumFin nB (fun i => if ((sortedTupleOfPred MB i).val - 6) / 2 < tB then 1 else 0)
      have hcA_lt : cA_val < 3 := by
        have hle : ∀ (m : Nat) (f : Fin m → Bool), sumFin m (fun i => if f i then 1 else 0) ≤ m := by
          intro m; induction m with | zero => intro _; exact Nat.le_refl 0 | succ m' ihm => intro f; simp only [sumFin]; have := ihm (fun i => f i.castSucc); cases f (Fin.last m') <;> simp <;> omega
        have h1 := hle nA (fun i => decide (((sortedTupleOfPred MA i).val - 6) / 2 < tA))
        have h2 : cA_val = sumFin nA (fun i => if decide (((sortedTupleOfPred MA i).val - 6) / 2 < tA) then 1 else 0) := by
          dsimp only [cA_val]; apply sumFin_congr; intro i; by_cases h : ((sortedTupleOfPred MA i).val - 6) / 2 < tA <;> simp [h]
        omega
      have hcB_lt : cB_val < 3 := by
        have hle : ∀ (m : Nat) (f : Fin m → Bool), sumFin m (fun i => if f i then 1 else 0) ≤ m := by
          intro m; induction m with | zero => intro _; exact Nat.le_refl 0 | succ m' ihm => intro f; simp only [sumFin]; have := ihm (fun i => f i.castSucc); cases f (Fin.last m') <;> simp <;> omega
        have h1 := hle nB (fun i => decide (((sortedTupleOfPred MB i).val - 6) / 2 < tB))
        have h2 : cB_val = sumFin nB (fun i => if decide (((sortedTupleOfPred MB i).val - 6) / 2 < tB) then 1 else 0) := by
          dsimp only [cB_val]; apply sumFin_congr; intro i; by_cases h : ((sortedTupleOfPred MB i).val - 6) / 2 < tB <;> simp [h]
        omega
      let cA : Fin 3 := ⟨cA_val, hcA_lt⟩
      let cB : Fin 3 := ⟨cB_val, hcB_lt⟩
      let pat : Fin 11 → Bool := fun s =>
        if s.val < 6 then
          if isA then (s.val == 1 || s.val == 2 || s.val == 3 || s.val == 4 || s.val == 5)
          else (s.val == 1 || s.val == 4 || s.val == 5)
        else if s.val == 6 then false
        else if s.val < 9 then decide (cA.val ≤ s.val - 7)
        else decide (s.val - 9 < cB.val)
      have hns : (!isSep11 (ge8SlotPresent2 bmask nA nB) pat slotFin) = true := by
        have h1 := allFin_eq_true_iff.mp hstepOk cA
        have h2 := allFin_eq_true_iff.mp h1 cB
        rcases (Bool.and_eq_true _ _).mp h2 with ⟨hT, hF⟩
        cases isA
        · exact hF
        · exact hT
      apply hnoSep_of_pat Y pat _ hns
      intro s hs; rw [hY]; dsimp only [pat, slotParty]
      by_cases h7 : s.val < 7
      · simp only [h7, ↓reduceDIte]; unfold liftBaseParty isZRem2 isBPre2 isALadGe2 isBLadLt2
        by_cases h6 : s.val < 6
        · simp only [h6, ↓reduceDIte, ↓reduceIte]
          rcases s with ⟨sv, hsv⟩; dsimp only at h6 ⊢; cases isA <;> match sv with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | m' + 6 => omega
        · have hs6 : s.val = 6 := by omega
          simp only [hs6, beq_self_eq_true, ↓reduceIte]
          cases isA <;> simp <;> omega
      · by_cases h9 : s.val < 9
        · have h6 : ¬ (s.val < 6) := by omega
          have hne6 : (s.val == 6) = false := beq_false_of_ne (by omega)
          simp only [h7, h9, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          let idxA : Fin nA := ⟨s.val - 7, by unfold ge8SlotPresent2 at hs; simp [h7, h9] at hs; exact hs⟩
          let pA := sortedTupleOfPred MA idxA
          have hpA_role : partyRole2 k pA = ⟨6, by decide⟩ :=
            beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MA idxA)).2
          have hpA_c : 6 ≤ pA.val ∧ pA.val < 6 + k ∧ (pA.val - 6) % 2 = 0 := by
            unfold partyRole2 at hpA_role
            by_cases hlt6 : pA.val < 6
            · simp [hlt6] at hpA_role; have := congrArg Fin.val hpA_role; dsimp at this; omega
            · by_cases hltk : pA.val < 6 + k
              · simp only [hlt6, hltk, ↓reduceDIte, ↓reduceIte] at hpA_role
                by_cases hev : (pA.val - 6) % 2 = 0
                · exact ⟨by omega, hltk, hev⟩
                · simp [beq_false_of_ne hev] at hpA_role
              · simp [hlt6, hltk] at hpA_role
          have hA_mono : ∀ a b : Fin nA, a.val < b.val →
              decide (((sortedTupleOfPred MA b).val - 6) / 2 < tA) = true →
              decide (((sortedTupleOfPred MA a).val - 6) / 2 < tA) = true := by
            intro a b hab hb; simp only [decide_eq_true_eq] at *
            have := sortedTupleOfPred_strictMono MA a b hab; omega
          have hiff := bool_prefix_le2 nA hA_le2 (fun i => decide (((sortedTupleOfPred MA i).val - 6) / 2 < tA)) hA_mono idxA
          have hcnt_eq : sumFin nA (fun i => if decide (((sortedTupleOfPred MA i).val - 6) / 2 < tA) then 1 else 0) = cA.val := by
            dsimp only [cA, cA_val]; apply sumFin_congr; intro i; by_cases h : ((sortedTupleOfPred MA i).val - 6) / 2 < tA <;> simp [h]
          rw [hcnt_eq] at hiff
          have hge_iff : decide (tA ≤ (pA.val - 6) / 2) = decide (cA.val ≤ s.val - 7) :=
            decide_le_eq_of_lt_eq hiff
          have hneB : (pA.val - 6) % 2 ≠ 1 := by omega
          have hne05 : (pA.val == 1) = false ∧ (pA.val == 2) = false ∧ (pA.val == 3) = false ∧ (pA.val == 4) = false ∧ (pA.val == 5) = false :=
            ⟨beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega)⟩
          change (isZRem2 k tA pA || isBPre2 k tB pA || (if isA then (pA.val == 2) || (pA.val == 3) else false)) = decide (cA.val ≤ s.val - 7)
          unfold isZRem2 isBPre2 isALadGe2 isBLadLt2
          cases isA <;> simp [hpA_c.1, hpA_c.2.1, hpA_c.2.2, hne05.1, hne05.2.1, hne05.2.2.1, hne05.2.2.2.1, hne05.2.2.2.2, hge_iff]
        · have h6 : ¬ (s.val < 6) := by omega
          have hne6 : (s.val == 6) = false := beq_false_of_ne (by omega)
          simp only [h7, h9, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          let idxB : Fin nB := ⟨s.val - 9, by unfold ge8SlotPresent2 at hs; simp [h7, h9] at hs; exact hs⟩
          let pB := sortedTupleOfPred MB idxB
          have hpB_role : partyRole2 k pB = ⟨7, by decide⟩ :=
            beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MB idxB)).2
          have hpB_c : 6 ≤ pB.val ∧ pB.val < 6 + k ∧ (pB.val - 6) % 2 = 1 := by
            unfold partyRole2 at hpB_role
            by_cases hlt6 : pB.val < 6
            · simp [hlt6] at hpB_role; have := congrArg Fin.val hpB_role; dsimp at this; omega
            · by_cases hltk : pB.val < 6 + k
              · simp only [hlt6, hltk, ↓reduceDIte, ↓reduceIte] at hpB_role
                by_cases hev : (pB.val - 6) % 2 = 0
                · simp [beq_iff_eq.mpr hev] at hpB_role
                · exact ⟨by omega, hltk, by omega⟩
              · simp [hlt6, hltk] at hpB_role
          have hB_mono : ∀ a b : Fin nB, a.val < b.val →
              decide (((sortedTupleOfPred MB b).val - 6) / 2 < tB) = true →
              decide (((sortedTupleOfPred MB a).val - 6) / 2 < tB) = true := by
            intro a b hab hb; simp only [decide_eq_true_eq] at *
            have := sortedTupleOfPred_strictMono MB a b hab; omega
          have hiff := bool_prefix_le2 nB hB_le2 (fun i => decide (((sortedTupleOfPred MB i).val - 6) / 2 < tB)) hB_mono idxB
          have hcnt_eq : sumFin nB (fun i => if decide (((sortedTupleOfPred MB i).val - 6) / 2 < tB) then 1 else 0) = cB.val := by
            dsimp only [cB, cB_val]; apply sumFin_congr; intro i; by_cases h : ((sortedTupleOfPred MB i).val - 6) / 2 < tB <;> simp [h]
          rw [hcnt_eq] at hiff
          have hneA : (pB.val - 6) % 2 ≠ 0 := by omega
          have hne05 : (pB.val == 1) = false ∧ (pB.val == 2) = false ∧ (pB.val == 3) = false ∧ (pB.val == 4) = false ∧ (pB.val == 5) = false :=
            ⟨beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega)⟩
          have hlt_iff : decide ((pB.val - 6) / 2 < tB) = decide (s.val - 9 < cB.val) := hiff
          change (isZRem2 k tA pB || isBPre2 k tB pB || (if isA then (pB.val == 2) || (pB.val == 3) else false)) = decide (s.val - 9 < cB.val)
          unfold isZRem2 isBPre2 isALadGe2 isBLadLt2
          cases isA <;> simp [hpB_c.1, hpB_c.2.1, hpB_c.2.2, hne05.1, hne05.2.1, hne05.2.2.1, hne05.2.2.2.1, hne05.2.2.2.2, hlt_iff]
    unfold termsL2 termsR2 at he; simp only [List.mem_append, mem_listOfFin_iff] at he
    rcases he with ((⟨i, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ((⟨j, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · apply hnoSep_of_pat (sub2BaseL k i) (fun s => basePattern2 ⟨i.val, by omega⟩ (ge8SlotRole2 s))
      · intro s hs; rw [hBaseL_role, hslot_role s hs]; unfold basePattern2; simp [i.isLt]
      · exact allFin_eq_true_iff.mp hbaseOk ⟨i.val, by omega⟩
    · exact hStepMatch (t.val + 1) t.val true (sub2StepAL k t) (fun p => by unfold sub2StepAL; simp [Bool.or_assoc])
    · exact hStepMatch (t.val + 1) (t.val + 1) false (sub2StepBL k t) (fun p => by unfold sub2StepBL; simp)
    · apply hnoSep_of_pat (sub2BaseR k j) (fun s => basePattern2 ⟨j.val + 10, by omega⟩ (ge8SlotRole2 s))
      · intro s hs; rw [hBaseR_role, hslot_role s hs]; unfold basePattern2
        have hnot10 : ¬ (j.val + 10 < 10) := by omega
        simp only [hnot10, ↓reduceDIte]
        exact congrArg (fun x => baseRole2R x _) (Fin.ext (by dsimp; omega))
      · exact allFin_eq_true_iff.mp hbaseOk ⟨j.val + 10, by omega⟩
    · exact hStepMatch t.val t.val true (sub2StepAR k t) (fun p => by unfold sub2StepAR; simp [Bool.or_assoc])
    · exact hStepMatch (t.val + 1) t.val false (sub2StepBR k t) (fun p => by unfold sub2StepBR; simp)
  · simp at hchk

theorem family2_bridge_card6 (k : Nat) (M M' : Fin (6 + k + 1) → Bool)
    (bmask' m lbits hIdx : Nat)
    (hMLad_card : cardBool (fun p => M p && (partyRole2 k p == ⟨6, by decide⟩ || partyRole2 k p == ⟨7, by decide⟩)) = m)
    (hlbits_bit : ∀ i : Fin (cardBool (fun p => M p && (partyRole2 k p == ⟨6, by decide⟩ || partyRole2 k p == ⟨7, by decide⟩))),
      lbits.testBit i.val = (partyRole2 k (sortedTupleOfPred (fun p => M p && (partyRole2 k p == ⟨6, by decide⟩ || partyRole2 k p == ⟨7, by decide⟩)) i) == ⟨7, by decide⟩))
    (hbmask'_bit : ∀ q : Fin 7, bmask'.testBit q.val = M' (liftBaseParty k q))
    (hM'_lad : ∀ p : Fin (6 + k + 1), 6 ≤ p.val → p.val < 6 + k → M' p = M p)
    (hnoSep :
      let bPre' := sumFin 6 (fun q => if bmask'.testBit q.val then 1 else 0)
      let roles' :=
        ((listOfFin 6 (fun q => (q, bmask'.testBit q.val))).filterMap
          (fun e => if e.2 then some ⟨e.1.val, by omega⟩ else none)) ++
        (listOfFin m (fun i => if lbits.testBit i.val then ⟨7, by decide⟩ else ⟨6, by decide⟩)) ++
        (if bmask'.testBit 6 then [⟨8, by decide⟩] else [])
      card6NoSep2 roles' bPre' m lbits hIdx = true) :
    ∃ h : Fin (6 + k + 1), M' h = true ∧
      (∀ e ∈ termsL2 k ++ termsR2 k, isSeparating M' h e.2 = false) ∧
      ((hh : hIdx < cardBool M') → h = sortedTupleOfPred M' ⟨hIdx, hh⟩) := by
  let MLad : Fin (6 + k + 1) → Bool := fun p => M p && (partyRole2 k p == ⟨6, by decide⟩ || partyRole2 k p == ⟨7, by decide⟩)
  have hMLad_card' : cardBool MLad = m := hMLad_card
  let bPre' := sumFin 6 (fun q => if bmask'.testBit q.val then 1 else 0)
  let roles' : List (Fin 9) :=
    ((listOfFin 6 (fun q => (q, bmask'.testBit q.val))).filterMap
      (fun e => if e.2 then some ⟨e.1.val, by omega⟩ else none)) ++
    (listOfFin m (fun i => if lbits.testBit i.val then ⟨7, by decide⟩ else ⟨6, by decide⟩)) ++
    (if bmask'.testBit 6 then [⟨8, by decide⟩] else [])
  let base05List : List (Fin (6 + k + 1)) :=
    (listOfFin 6 (fun q => (q, bmask'.testBit q.val))).filterMap
      (fun e => if e.2 then some ⟨e.1.val, by omega⟩ else none)
  let ladList : List (Fin (6 + k + 1)) :=
    listOfFin (cardBool MLad) (fun i => sortedTupleOfPred MLad i)
  let oList : List (Fin (6 + k + 1)) :=
    if bmask'.testBit 6 then [Fin.last (6 + k)] else []
  let ptsList' := base05List ++ ladList ++ oList
  have hbase05_len : base05List.length = bPre' := by
    have hgen : ∀ {α : Type} (n : Nat) (g : Fin n → α) (f : Fin n → Bool),
        ((listOfFin n (fun q => (g q, f q))).filterMap (fun e => if e.2 then some e.1 else none)).length =
        sumFin n (fun q => if f q then 1 else 0) := by
      intro α n; induction n with
      | zero => intro _ _; rfl
      | succ n' ihn =>
        intro g f; simp only [listOfFin, List.filterMap_append, List.length_append, List.filterMap_cons,
          List.filterMap_nil, sumFin]
        rw [ihn (fun q => g q.castSucc) (fun q => f q.castSucc)]
        cases f (Fin.last n') <;> simp
    have h1 := hgen 6 (fun q : Fin 6 => q) (fun q => bmask'.testBit q.val)
    have hlen_eq : base05List.length = ((listOfFin 6 (fun q => (q, bmask'.testBit q.val))).filterMap
        (fun e => if e.2 then some e.1 else none)).length := by
      dsimp only [base05List]
      have hmap : ∀ (xs : List (Fin 6 × Bool)),
          (xs.filterMap (fun e => if e.2 then some (⟨e.1.val, by omega⟩ : Fin (6 + k + 1)) else none)).length =
          (xs.filterMap (fun e => if e.2 then some e.1 else none)).length := by
        intro xs; induction xs with | nil => rfl | cons hd tl ih => rcases hd with ⟨a, b⟩; cases b <;> simp [ih]
      exact hmap _
    rw [hlen_eq, h1]
  have hroles_eq_map : roles' = ptsList'.map (partyRole2 k) := by
    dsimp only [roles', ptsList', base05List, ladList, oList]
    simp only [List.map_append]
    congr 1
    · congr 1
      · have hfm : ∀ (xs : List (Fin 6 × Bool)),
            (xs.filterMap (fun e => if e.2 then some (⟨e.1.val, by omega⟩ : Fin 9) else none)) =
            (xs.filterMap (fun e => if e.2 then some (⟨e.1.val, by omega⟩ : Fin (6 + k + 1)) else none)).map (partyRole2 k) := by
          intro xs; induction xs with
          | nil => rfl
          | cons hd tl ih =>
            rcases hd with ⟨a, b⟩
            cases b
            · simp [ih]
            · simp [ih, partyRole2, a.isLt]
        exact hfm _
      · have hml : listOfFin m (fun i => if lbits.testBit i.val then (⟨7, by decide⟩ : Fin 9) else ⟨6, by decide⟩) =
            (listOfFin (cardBool MLad) (fun i => sortedTupleOfPred MLad i)).map (partyRole2 k) := by
          have hmap_lof : ∀ {α β : Type} (n : Nat) (f : Fin n → α) (g : α → β),
              (listOfFin n f).map g = listOfFin n (fun i => g (f i)) := by
            intro α β n f g; induction n with | zero => rfl | succ n' ih => simp [listOfFin, ih]
          rw [hmap_lof]
          have hcast : ∀ (n : Nat) (hn : n = cardBool MLad),
              listOfFin n (fun i => if lbits.testBit i.val then (⟨7, by decide⟩ : Fin 9) else ⟨6, by decide⟩) =
              listOfFin (cardBool MLad) (fun i => partyRole2 k (sortedTupleOfPred MLad i)) := by
            intro n hn; subst hn
            have hfn : (fun i : Fin (cardBool MLad) => if lbits.testBit i.val then (⟨7, by decide⟩ : Fin 9) else ⟨6, by decide⟩) =
                fun i => partyRole2 k (sortedTupleOfPred MLad i) := by
              funext i; rw [hlbits_bit i]
              have hmL := sortedTupleOfPred_mem MLad i
              have h67 := ((Bool.and_eq_true _ _).mp hmL).2
              dsimp only [MLad] at h67
              rcases (Bool.or_eq_true _ _).mp h67 with h6 | h7
              · have h6e := beq_iff_eq.mp h6; dsimp only [MLad]; rw [h6e]; decide
              · have h7e := beq_iff_eq.mp h7; dsimp only [MLad]; rw [h7e]; decide
            rw [hfn]
          exact hcast m hMLad_card.symm
        exact hml
    · cases bmask'.testBit 6
      · rfl
      · have hnot6 : ¬ (6 + k < 6) := by omega
        simp [partyRole2, Fin.last, hnot6]
  have hpts_eq_trueElems : ptsList' = trueElems M' := by
    have hpw : List.Pairwise (fun a b : Fin (6 + k + 1) => a.val < b.val) ptsList' := by
      have hbase_pw : List.Pairwise (fun a b : Fin (6 + k + 1) => a.val < b.val) base05List := by
        have hgen : ∀ (n : Nat) (g : Fin n → Fin (6 + k + 1)),
            (∀ a b : Fin n, a.val < b.val → (g a).val < (g b).val) →
            ∀ (f : Fin n → Bool),
            List.Pairwise (fun a b : Fin (6 + k + 1) => a.val < b.val)
              ((listOfFin n (fun q => (g q, f q))).filterMap
                (fun e => if e.2 then some e.1 else none)) := by
          intro n; induction n with
          | zero => intro _ _ _; exact List.Pairwise.nil
          | succ n' ihn =>
            intro g hg f; simp only [listOfFin, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
            have hg' : ∀ a b : Fin n', a.val < b.val → (g a.castSucc).val < (g b.castSucc).val :=
              fun a b hab => hg a.castSucc b.castSucc hab
            cases f (Fin.last n')
            · simp; exact ihn (fun q => g q.castSucc) hg' (fun q => f q.castSucc)
            · simp; rw [List.pairwise_append]
              refine ⟨ihn (fun q => g q.castSucc) hg' (fun q => f q.castSucc), List.pairwise_singleton _ _, ?_⟩
              intro a ha b hb; rw [List.mem_singleton] at hb; subst hb
              rcases List.mem_filterMap.mp ha with ⟨⟨q, bq⟩, hmem, hsome⟩
              rcases (mem_listOfFin_iff _ _ _).mp hmem with ⟨i, hi⟩
              cases bq <;> simp at hsome; subst hsome
              have : q = g i.castSucc := congrArg Prod.fst hi.symm; subst this
              exact hg i.castSucc (Fin.last n') i.isLt
        have h1 := hgen 6 (fun q : Fin 6 => ⟨q.val, by omega⟩) (fun _ _ h => h) (fun q => bmask'.testBit q.val)
        have hfm_eq : base05List = (listOfFin 6 (fun q : Fin 6 => ((⟨q.val, by omega⟩ : Fin (6 + k + 1)), bmask'.testBit q.val))).filterMap
            (fun e => if e.2 then some e.1 else none) := by
          have hmap : ∀ (n : Nat) (g : Fin n → Fin 6) (f : Fin n → Bool),
              ((listOfFin n (fun q => (g q, f q))).filterMap (fun e => if e.2 then some (⟨e.1.val, by omega⟩ : Fin (6 + k + 1)) else none)) =
              ((listOfFin n (fun q => ((⟨(g q).val, by omega⟩ : Fin (6 + k + 1)), f q))).filterMap (fun e => if e.2 then some e.1 else none)) := by
            intro n; induction n with
            | zero => intro _ _; rfl
            | succ n' ihn =>
              intro g f; simp only [listOfFin, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
              rw [ihn (fun q => g q.castSucc) (fun q => f q.castSucc)]
          exact hmap 6 (fun q => q) (fun q => bmask'.testBit q.val)
        rw [hfm_eq]; exact h1
      have hlad_pw : List.Pairwise (fun a b : Fin (6 + k + 1) => a.val < b.val) ladList := by
        dsimp only [ladList]
        have hgen : ∀ (n : Nat) (hn : n ≤ cardBool MLad),
            List.Pairwise (fun a b : Fin (6 + k + 1) => a.val < b.val)
              (listOfFin n (fun i => sortedTupleOfPred MLad ⟨i.val, by omega⟩)) := by
          intro n; induction n with
          | zero => intro _; exact List.Pairwise.nil
          | succ n' ihn =>
            intro hn; simp only [listOfFin]; rw [List.pairwise_append]
            refine ⟨ihn (by omega), List.pairwise_singleton _ _, ?_⟩
            intro a ha b hb; rw [List.mem_singleton] at hb; subst hb
            rcases (mem_listOfFin_iff _ _ _).mp ha with ⟨i, rfl⟩
            exact sortedTupleOfPred_strictMono MLad ⟨i.val, by omega⟩ ⟨n', by omega⟩ i.isLt
        exact hgen (cardBool MLad) (Nat.le_refl _)
      have ho_pw : List.Pairwise (fun a b : Fin (6 + k + 1) => a.val < b.val) oList := by
        dsimp only [oList]; cases bmask'.testBit 6 <;> simp
      dsimp only [ptsList']; rw [List.pairwise_append]
      refine ⟨?_, ho_pw, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hbase_pw, hlad_pw, ?_⟩
        intro a ha b hb
        rcases List.mem_filterMap.mp ha with ⟨⟨q, bq⟩, _, hsome⟩
        cases bq <;> simp at hsome; subst hsome
        rcases (mem_listOfFin_iff _ _ _).mp hb with ⟨i, rfl⟩
        have hmL := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad i)).2
        have hb6 : 6 ≤ (sortedTupleOfPred MLad i).val := by
          unfold partyRole2 at hmL
          by_cases hlt : (sortedTupleOfPred MLad i).val < 6
          · simp [hlt, Fin.ext_iff] at hmL; rcases hmL with h | h <;> omega
          · omega
        dsimp only; have := q.isLt; omega
      · intro a ha b hb
        dsimp only [oList] at hb; cases hbo : bmask'.testBit 6 <;> simp [hbo] at hb; subst hb
        simp only [List.mem_append] at ha
        rcases ha with ha | ha
        · rcases List.mem_filterMap.mp ha with ⟨⟨q, bq⟩, _, hsome⟩
          cases bq <;> simp at hsome; subst hsome; have := q.isLt; simp [Fin.last]; omega
        · rcases (mem_listOfFin_iff _ _ _).mp ha with ⟨i, rfl⟩
          have hmL := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad i)).2
          have hlt : (sortedTupleOfPred MLad i).val < 6 + k := by
            unfold partyRole2 at hmL
            by_cases hlt6 : (sortedTupleOfPred MLad i).val < 6
            · simp [hlt6, Fin.ext_iff] at hmL; rcases hmL with h | h <;> omega
            · by_cases hltk : (sortedTupleOfPred MLad i).val < 6 + k
              · exact hltk
              · simp [hlt6, hltk] at hmL
          simp [Fin.last]; exact hlt
    have hmem_iff : ∀ p : Fin (6 + k + 1), p ∈ ptsList' ↔ p ∈ trueElems M' := by
      intro p; rw [mem_trueElems_iff]
      dsimp only [ptsList', base05List, ladList, oList]
      simp only [List.mem_append, List.mem_filterMap, mem_listOfFin_iff]
      by_cases h6 : p.val < 6
      · have hnotL : ¬ (∃ i : Fin (cardBool MLad), sortedTupleOfPred MLad i = p) := by
          rintro ⟨i, hi⟩; have hmL := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad i)).2
          rw [hi] at hmL; unfold partyRole2 at hmL; simp [h6, Fin.ext_iff] at hmL; rcases hmL with h | h <;> omega
        have hnotO : ¬ (p ∈ if bmask'.testBit 6 then [Fin.last (6 + k)] else []) := by
          cases bmask'.testBit 6 <;> simp [Fin.last, Fin.ext_iff] <;> omega
        simp only [hnotL, hnotO, or_false]
        constructor
        · rintro ⟨⟨q, bq⟩, ⟨i, hi⟩, hsome⟩
          have hq : q = i := congrArg Prod.fst hi.symm
          have hbq : bq = bmask'.testBit i.val := congrArg Prod.snd hi.symm
          rw [hq] at hsome; cases hbq_v : bq <;> simp [hbq_v] at hsome
          have hp_eq : p = liftBaseParty k ⟨i.val, by omega⟩ := by
            rw [← hsome]; apply Fin.ext; unfold liftBaseParty; simp [i.isLt]
          rw [hp_eq, ← hbmask'_bit ⟨i.val, by omega⟩, ← hbq, hbq_v]
        · intro hMp
          have hbit : bmask'.testBit p.val = true := by
            have h := hbmask'_bit ⟨p.val, by omega⟩
            unfold liftBaseParty at h; simp [h6] at h
            exact h.trans hMp
          exact ⟨(⟨p.val, h6⟩, true), ⟨⟨p.val, h6⟩, by simp [hbit]⟩, by simp⟩
      · by_cases hlt : p.val < 6 + k
        · have hnotB : ¬ (∃ a, (∃ i : Fin 6, (i, bmask'.testBit i.val) = a) ∧
              (if a.2 then some (⟨a.1.val, by omega⟩ : Fin (6 + k + 1)) else none) = some p) := by
            rintro ⟨⟨q, bq⟩, _, hsome⟩; cases bq <;> simp at hsome
            have := congrArg (fun x : Fin (6 + k + 1) => x.val) hsome; dsimp at this; omega
          have hnotO : ¬ (p ∈ if bmask'.testBit 6 then [Fin.last (6 + k)] else []) := by
            cases bmask'.testBit 6 <;> simp [Fin.last, Fin.ext_iff] <;> omega
          simp only [hnotB, hnotO, false_or, or_false]
          rw [← mem_sortedTupleOfPred_iff MLad p]
          dsimp only [MLad]
          have h67 : (partyRole2 k p == ⟨6, by decide⟩ || partyRole2 k p == ⟨7, by decide⟩) = true := by
            unfold partyRole2; simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
            cases ((p.val - 6) % 2 == 0) <;> decide
          rw [h67, Bool.and_true, hM'_lad p (by omega) hlt]
        · have hpO : p = Fin.last (6 + k) := Fin.ext (by have := p.isLt; simp [Fin.last]; omega)
          have hnotB : ¬ (∃ a, (∃ i : Fin 6, (i, bmask'.testBit i.val) = a) ∧
              (if a.2 then some (⟨a.1.val, by omega⟩ : Fin (6 + k + 1)) else none) = some p) := by
            rintro ⟨⟨q, bq⟩, _, hsome⟩; cases bq <;> simp at hsome
            have := congrArg (fun x : Fin (6 + k + 1) => x.val) hsome; dsimp at this; omega
          have hnotL : ¬ (∃ i : Fin (cardBool MLad), sortedTupleOfPred MLad i = p) := by
            rintro ⟨i, hi⟩; have hmL := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad i)).2
            rw [hi] at hmL; unfold partyRole2 at hmL; simp [h6, hlt] at hmL
          simp only [hnotB, hnotL, false_or]; rw [hpO]
          have hbit := hbmask'_bit ⟨6, by decide⟩
          have hl6 : liftBaseParty k ⟨6, by decide⟩ = Fin.last (6 + k) := by
            apply Fin.ext; unfold liftBaseParty; simp [Fin.last]
          dsimp only at hbit
          rw [hl6] at hbit
          rw [← hbit]
          cases bmask'.testBit 6 <;> simp
    have huniq : ∀ (l1 l2 : List (Fin (6 + k + 1))),
        List.Pairwise (fun a b => a.val < b.val) l1 →
        List.Pairwise (fun a b => a.val < b.val) l2 →
        (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2 := by
      intro l1; induction l1 with
      | nil =>
        intro l2 _ _ hiff; cases l2 with
        | nil => rfl
        | cons y ys => exact False.elim ((hiff y).mpr (.head ys) |> List.not_mem_nil)
      | cons x xs ih =>
        intro l2 hp1 hp2 hiff
        cases l2 with
        | nil => exact False.elim ((hiff x).mp (.head xs) |> List.not_mem_nil)
        | cons y ys =>
          have hx_in : x ∈ y :: ys := (hiff x).mp (.head xs)
          have hy_in : y ∈ x :: xs := (hiff y).mpr (.head ys)
          have hxy : x = y := by
            rcases List.mem_cons.mp hx_in with rfl | hxys
            · rfl
            · rcases List.mem_cons.mp hy_in with rfl | hyxs
              · rfl
              · have h1 := (List.pairwise_cons.mp hp1).1 y hyxs
                have h2 := (List.pairwise_cons.mp hp2).1 x hxys
                omega
          subst hxy
          congr 1
          apply ih ys (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2
          intro z
          have hx_not_xs : x ∉ xs := fun h => Nat.lt_irrefl x.val ((List.pairwise_cons.mp hp1).1 x h)
          have hx_not_ys : x ∉ ys := fun h => Nat.lt_irrefl x.val ((List.pairwise_cons.mp hp2).1 x h)
          have hz := hiff z
          simp only [List.mem_cons] at hz
          constructor
          · intro hzx
            rcases hz.mp (Or.inr hzx) with rfl | hzy
            · exact False.elim (hx_not_xs hzx)
            · exact hzy
          · intro hzy
            rcases hz.mpr (Or.inr hzy) with rfl | hzx
            · exact False.elim (hx_not_ys hzy)
            · exact hzx
    exact huniq ptsList' (trueElems M') hpw (pairwise_lt_trueElems M') hmem_iff
  have hlen_eq : roles'.length = cardBool M' := by
    rw [hroles_eq_map, List.length_map, hpts_eq_trueElems, length_trueElems]
  change card6NoSep2 roles' bPre' m lbits hIdx = true at hnoSep
  unfold card6NoSep2 at hnoSep
  by_cases hh_lt : hIdx < roles'.length
  · rw [dite_eq_left hh_lt] at hnoSep
    rcases (Bool.and_eq_true _ _).mp hnoSep with ⟨hbaseOk, hstepOk⟩
    have hh_card : hIdx < cardBool M' := hlen_eq ▸ hh_lt
    let hP := sortedTupleOfPred M' ⟨hIdx, hh_card⟩
    refine ⟨hP, sortedTupleOfPred_mem M' ⟨hIdx, hh_card⟩, ?_, fun _ => rfl⟩
    have hrAt_eq : ∀ i : Fin roles'.length,
        roles'.get i = partyRole2 k (sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩) := by
      intro i
      unfold sortedTupleOfPred
      have hi_pts : i.val < ptsList'.length := by
        have h0 := i.isLt; have h1 : roles'.length = ptsList'.length := by rw [hroles_eq_map, List.length_map]
        omega
      have hget : roles'.get i = partyRole2 k (ptsList'.get ⟨i.val, hi_pts⟩) := by
        simp only [hroles_eq_map, List.get_eq_getElem, List.getElem_map]
      rw [hget]
      apply congrArg (partyRole2 k)
      simp only [List.get_eq_getElem, hpts_eq_trueElems]
    have hnoSep_pat : ∀ (X : Fin (6 + k + 1) → Bool) (pat : Fin roles'.length → Bool),
        (∀ i : Fin roles'.length, X (sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩) = pat i) →
        (!isSepMask roles'.length pat ⟨hIdx, hh_lt⟩) = true →
        isSeparating M' hP X = false := by
      intro X pat hmatch hns
      cases hsep : isSeparating M' hP X with
      | false => rfl
      | true =>
        exfalso
        have hallM := allFin_eq_true_iff.mp hsep
        have hsm : isSepMask roles'.length pat ⟨hIdx, hh_lt⟩ = true := by
          unfold isSepMask; rw [allFin_eq_true_iff]; intro i
          by_cases hieq : i = ⟨hIdx, hh_lt⟩
          · subst hieq; simp
          · simp only [beq_false_of_ne hieq, Bool.false_eq_true, ↓reduceIte]
            have hneP : sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩ ≠ hP := fun heq => by
              have := inj_of_strictMono (sortedTupleOfPred_strictMono M') _ _ heq
              exact hieq (Fin.ext (congrArg (fun x : Fin (cardBool M') => x.val) this))
            have hm := hallM (sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩)
            simp only [sortedTupleOfPred_mem M', bne_iff_ne.mpr hneP, Bool.and_self, ↓reduceIte] at hm
            rw [hmatch i, hmatch ⟨hIdx, hh_lt⟩] at hm
            exact hm
        rw [hsm] at hns; simp at hns
    have hlad_get : ∀ (i : Fin roles'.length) (hge : bPre' ≤ i.val) (hlt : i.val < bPre' + m),
        sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩ =
        sortedTupleOfPred MLad ⟨i.val - bPre', by omega⟩ := by
      intro i hge hlt
      have hLHS : sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩ =
          (trueElems M')[i.val]'(by rw [length_trueElems]; exact hlen_eq ▸ i.isLt) := by
        unfold sortedTupleOfPred; simp only [List.get_eq_getElem]
      rw [hLHS]
      simp only [← hpts_eq_trueElems]
      dsimp only [ptsList']
      have hlen1 : (base05List ++ ladList).length = bPre' + m := by
        simp [List.length_append, hbase05_len, ladList, listOfFin_length, hMLad_card']
      rw [List.getElem_append_left (by omega)]
      rw [List.getElem_append_right (by omega)]
      simp only [hbase05_len, ladList]
      exact getElem_listOfFin (cardBool MLad) (fun j => sortedTupleOfPred MLad j) (i.val - bPre') _
    have hBaseL_role : ∀ (i : Fin 10) (p : Fin (6 + k + 1)), sub2BaseL k i p = baseRole2L i (partyRole2 k p) := sub2BaseL_eq_baseRole2L k
    have hBaseR_role : ∀ (j : Fin 12) (p : Fin (6 + k + 1)), sub2BaseR k j p = baseRole2R j (partyRole2 k p) := sub2BaseR_eq_baseRole2R k
    have hStep6 : ∀ (tA tB : Nat) (htBA : tB ≤ tA) (htAB : tA ≤ tB + 1) (isA : Bool) (Y : Fin (6 + k + 1) → Bool),
        (∀ p, Y p = (isZRem2 k tA p || isBPre2 k tB p || (if isA then (p.val == 2) || (p.val == 3) else false))) →
        isSeparating M' hP Y = false := by
      intro tA tB htBA htAB isA Y hY
      let cB_v : Nat := sumFin (cardBool MLad) (fun j => if ((sortedTupleOfPred MLad j).val - 6) / 2 < tB then 1 else 0)
      let cA_v : Nat := sumFin (cardBool MLad) (fun j => if ((sortedTupleOfPred MLad j).val - 6) / 2 < tA then 1 else 0)
      have hle_m : ∀ (t0 : Nat), sumFin (cardBool MLad) (fun j => if ((sortedTupleOfPred MLad j).val - 6) / 2 < t0 then 1 else 0) ≤ m := by
        intro t0
        have hgen : ∀ (n : Nat) (f : Fin n → Bool), sumFin n (fun j => if f j then 1 else 0) ≤ n := by
          intro n; induction n with | zero => intro _; exact Nat.le_refl 0 | succ n' ih => intro f; simp only [sumFin]; have := ih (fun j => f j.castSucc); cases f (Fin.last n') <;> simp <;> omega
        have h1 := hgen (cardBool MLad) (fun j => decide (((sortedTupleOfPred MLad j).val - 6) / 2 < t0))
        have h2 : sumFin (cardBool MLad) (fun j => if ((sortedTupleOfPred MLad j).val - 6) / 2 < t0 then 1 else 0) =
            sumFin (cardBool MLad) (fun j => if decide (((sortedTupleOfPred MLad j).val - 6) / 2 < t0) then 1 else 0) := by
          apply sumFin_congr; intro j; by_cases h : ((sortedTupleOfPred MLad j).val - 6) / 2 < t0 <;> simp [h]
        omega
      have hcB_le : cB_v ≤ m := hle_m tB
      have hcA_le : cA_v ≤ m := hle_m tA
      have hcBA : cB_v ≤ cA_v := by
        have hmono : ∀ (n : Nat) (f g : Fin n → Nat), (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g := by
          intro n; induction n with | zero => intro _ _ _; exact Nat.le_refl 0 | succ n' ih => intro f g hle; simp only [sumFin]; have := ih _ _ (fun i => hle i.castSucc); have := hle (Fin.last n'); omega
        exact hmono _ _ _ (fun j => by
          by_cases h1 : ((sortedTupleOfPred MLad j).val - 6) / 2 < tB
          · have h2 : ((sortedTupleOfPred MLad j).val - 6) / 2 < tA := by omega
            simp [h1, h2]
          · simp [h1])
      have hpref : ∀ (t0 : Nat) (j : Fin (cardBool MLad)),
          (((sortedTupleOfPred MLad j).val - 6) / 2 < t0) ↔
          j.val < sumFin (cardBool MLad) (fun i => if ((sortedTupleOfPred MLad i).val - 6) / 2 < t0 then 1 else 0) := by
        intro t0 j
        have hgen : ∀ (n : Nat) (f : Fin n → Bool),
            (∀ a b : Fin n, a.val < b.val → f b = true → f a = true) →
            ∀ i : Fin n, f i = true ↔ i.val < sumFin n (fun u => if f u then 1 else 0) := by
          intro n; induction n with
          | zero => intro _ _ i; exact Fin.elim0 i
          | succ n' ihn =>
            intro f hmono i
            have hsum_le : sumFin n' (fun u => if f u.castSucc then 1 else 0) ≤ n' := by
              clear hmono ihn i; induction n' with | zero => exact Nat.le_refl 0 | succ n'' ih => simp only [sumFin]; have := ih (fun u => f u.castSucc); cases f (Fin.last n'').castSucc <;> simp <;> omega
            simp only [sumFin]
            refine Fin.lastCases ?_ ?_ i
            · cases hlast : f (Fin.last n')
              · simp; omega
              · have hall : ∀ u : Fin n', f u.castSucc = true := fun u => hmono u.castSucc (Fin.last n') u.isLt hlast
                have hs : sumFin n' (fun u => if f u.castSucc then 1 else 0) = n' := by
                  rw [sumFin_congr n' _ (fun _ => 1) (fun u => by simp [hall u])]
                  have hones : ∀ k0, sumFin k0 (fun _ => 1) = k0 := fun k0 => by induction k0 with | zero => rfl | succ m ih => simp [sumFin, ih]
                  exact hones n'
                simp [hs]
            · intro j0
              have hprev := ihn (fun u => f u.castSucc) (fun a b hab => hmono a.castSucc b.castSucc hab) j0
              cases hlast : f (Fin.last n')
              · simpa using hprev
              · have hj_t : f j0.castSucc = true := hmono j0.castSucc (Fin.last n') j0.isLt hlast
                have hs : sumFin n' (fun u => if f u.castSucc then 1 else 0) = n' := by
                  have hall : ∀ u : Fin n', f u.castSucc = true := fun u => hmono u.castSucc (Fin.last n') u.isLt hlast
                  rw [sumFin_congr n' _ (fun _ => 1) (fun u => by simp [hall u])]
                  have hones : ∀ k0, sumFin k0 (fun _ => 1) = k0 := fun k0 => by induction k0 with | zero => rfl | succ m ih => simp [sumFin, ih]
                  exact hones n'
                simp [hj_t, hs]; exact Nat.lt_succ_of_lt j0.isLt
        have h1 := hgen (cardBool MLad) (fun u => decide (((sortedTupleOfPred MLad u).val - 6) / 2 < t0))
          (fun a b hab hb => by simp only [decide_eq_true_eq] at *; have := sortedTupleOfPred_strictMono MLad a b hab; omega) j
        have h2 : sumFin (cardBool MLad) (fun u => if decide (((sortedTupleOfPred MLad u).val - 6) / 2 < t0) then 1 else 0) =
            sumFin (cardBool MLad) (fun u => if ((sortedTupleOfPred MLad u).val - 6) / 2 < t0 then 1 else 0) := by
          apply sumFin_congr; intro u; by_cases h : ((sortedTupleOfPred MLad u).val - 6) / 2 < t0 <;> simp [h]
        rw [h2] at h1; simpa using h1
      have hgapOk : card6GapOk2 lbits m cB_v cA_v = true := by
        unfold card6GapOk2; rw [allFin_eq_true_iff]; intro j
        by_cases hcond : (cB_v ≤ j.val && j.val + 1 < cA_v) = true
        · simp only [hcond, ↓reduceIte]
          rcases (Bool.and_eq_true _ _).mp hcond with ⟨h1, h2⟩
          simp only [decide_eq_true_eq] at h1 h2
          let j0 : Fin (cardBool MLad) := ⟨j.val, by omega⟩
          let j1 : Fin (cardBool MLad) := ⟨j.val + 1, by omega⟩
          have hj0_ge : ¬ (((sortedTupleOfPred MLad j0).val - 6) / 2 < tB) := fun h => by
            have := (hpref tB j0).mp h; dsimp [j0] at this; omega
          have hj0_lt : ((sortedTupleOfPred MLad j0).val - 6) / 2 < tA := (hpref tA j0).mpr (by dsimp [j0]; omega)
          have hj1_ge : ¬ (((sortedTupleOfPred MLad j1).val - 6) / 2 < tB) := fun h => by
            have := (hpref tB j1).mp h; dsimp [j1] at this; omega
          have hj1_lt : ((sortedTupleOfPred MLad j1).val - 6) / 2 < tA := (hpref tA j1).mpr (by dsimp [j1]; omega)
          have hst0 : ((sortedTupleOfPred MLad j0).val - 6) / 2 = tB := by omega
          have hst1 : ((sortedTupleOfPred MLad j1).val - 6) / 2 = tB := by omega
          have hlt01 : (sortedTupleOfPred MLad j0).val < (sortedTupleOfPred MLad j1).val :=
            sortedTupleOfPred_strictMono MLad j0 j1 (by dsimp [j0, j1]; omega)
          have h6_0 : 6 ≤ (sortedTupleOfPred MLad j0).val := by
            have hmL := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad j0)).2
            unfold partyRole2 at hmL; by_cases h : (sortedTupleOfPred MLad j0).val < 6
            · simp [h, Fin.ext_iff] at hmL; rcases hmL with h' | h' <;> omega
            · omega
          have h6_1 : 6 ≤ (sortedTupleOfPred MLad j1).val := by omega
          have hmod0 : ((sortedTupleOfPred MLad j0).val - 6) % 2 = 0 := by omega
          have hmod1 : ((sortedTupleOfPred MLad j1).val - 6) % 2 = 1 := by omega
          have hlt_k0 : (sortedTupleOfPred MLad j0).val < 6 + k := by
            have hmL := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad j0)).2
            unfold partyRole2 at hmL; by_cases h : (sortedTupleOfPred MLad j0).val < 6 + k
            · exact h
            · have hnot6 : ¬ ((sortedTupleOfPred MLad j0).val < 6) := by omega
              simp [hnot6, h] at hmL
          have hlt_k1 : (sortedTupleOfPred MLad j1).val < 6 + k := by
            have hmL := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad j1)).2
            unfold partyRole2 at hmL; by_cases h : (sortedTupleOfPred MLad j1).val < 6 + k
            · exact h
            · have hnot6 : ¬ ((sortedTupleOfPred MLad j1).val < 6) := by omega
              simp [hnot6, h] at hmL
          have hr0 : partyRole2 k (sortedTupleOfPred MLad j0) = ⟨6, by decide⟩ := by
            unfold partyRole2; have hnot6 : ¬ ((sortedTupleOfPred MLad j0).val < 6) := by omega
            simp [hnot6, hlt_k0, hmod0]
          have hr1 : partyRole2 k (sortedTupleOfPred MLad j1) = ⟨7, by decide⟩ := by
            unfold partyRole2; have hnot6 : ¬ ((sortedTupleOfPred MLad j1).val < 6) := by omega
            have hne0 : (((sortedTupleOfPred MLad j1).val - 6) % 2 == 0) = false := beq_false_of_ne (by omega)
            simp [hnot6, hlt_k1, hne0]
          have hb0 := hlbits_bit j0; rw [hr0] at hb0
          have hb1 := hlbits_bit j1; rw [hr1] at hb1
          dsimp [j0, j1] at hb0 hb1
          rw [hb0, hb1]; decide
        · have hcf : (cB_v ≤ j.val && j.val + 1 < cA_v) = false := Bool.eq_false_iff.mpr hcond
          simp [hcf]
      let cBFin : Fin (m + 1) := ⟨cB_v, by omega⟩
      let cAFin : Fin (m + 1) := ⟨cA_v, by omega⟩
      have hst1 := allFin_eq_true_iff.mp hstepOk cBFin
      have hst2 := allFin_eq_true_iff.mp hst1 cAFin
      have hcond_ba : (cBFin.val ≤ cAFin.val && card6GapOk2 lbits m cBFin.val cAFin.val) = true := by
        simp [cBFin, cAFin, hcBA, hgapOk]
      dsimp only at hst2
      rw [hcond_ba] at hst2
      simp only [↓reduceIte] at hst2
      rcases (Bool.and_eq_true _ _).mp hst2 with ⟨hstA, hstB⟩
      let pat : Fin roles'.length → Bool := fun i =>
        let r := roles'.get i
        if r.val < 6 then
          if isA then (r.val == 1 || r.val == 2 || r.val == 3 || r.val == 4 || r.val == 5)
          else (r.val == 1 || r.val == 4 || r.val == 5)
        else if r.val == 8 then false
        else
          let li := i.val - bPre'
          if r.val == 6 then decide (cAFin.val ≤ li) else decide (li < cBFin.val)
      have hns : (!isSepMask roles'.length pat ⟨hIdx, hh_lt⟩) = true := by
        cases isA
        · exact hstB
        · exact hstA
      apply hnoSep_pat Y pat _ hns
      intro i; rw [hY]; dsimp only [pat]
      rw [hrAt_eq i]
      generalize hp_eq0 : sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩ = p
      by_cases h6 : p.val < 6
      · have hrp : (partyRole2 k p).val = p.val := by unfold partyRole2; simp [h6]
        simp only [hrp, h6, ↓reduceIte]
        unfold isZRem2 isBPre2 isALadGe2 isBLadLt2
        have hpv : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4 ∨ p.val = 5 := by omega
        rcases hpv with hv | hv | hv | hv | hv | hv <;> (cases isA <;> simp [hv])
      · by_cases hlt : p.val < 6 + k
        · have hi_bounds : bPre' ≤ i.val ∧ i.val < bPre' + m := by
            have hi_pts : i.val < ptsList'.length := by
              have h0 := i.isLt; have h1 : roles'.length = ptsList'.length := by rw [hroles_eq_map, List.length_map]
              omega
            have hget_p : ptsList'[i.val]'hi_pts = p := by
              rw [← hp_eq0]; unfold sortedTupleOfPred; simp [List.get_eq_getElem, hpts_eq_trueElems]
            constructor
            · apply Decidable.byContradiction; intro hlt_b
              have h1 : p ∈ base05List := by
                rw [← hget_p]; dsimp only [ptsList']
                rw [List.getElem_append_left (by simp [List.length_append, hbase05_len]; omega),
                    List.getElem_append_left (by rw [hbase05_len]; omega)]
                exact List.getElem_mem _
              rcases List.mem_filterMap.mp h1 with ⟨⟨q, bq⟩, _, hsome⟩
              cases bq <;> simp at hsome
              have := congrArg Fin.val hsome; dsimp at this; omega
            · apply Decidable.byContradiction; intro hge_bm
              have hlen1 : (base05List ++ ladList).length = bPre' + m := by
                simp [List.length_append, hbase05_len, ladList, listOfFin_length, hMLad_card']
              have h1 : p ∈ oList := by
                rw [← hget_p]; dsimp only [ptsList']
                rw [List.getElem_append_right (by omega)]
                exact List.getElem_mem _
              dsimp only [oList] at h1; cases hb6 : bmask'.testBit 6 <;> simp [hb6] at h1
              have := congrArg Fin.val h1; simp [Fin.last] at this; omega
          have hp_eq : p = sortedTupleOfPred MLad ⟨i.val - bPre', by omega⟩ :=
            hp_eq0.symm.trans (hlad_get i hi_bounds.1 hi_bounds.2)
          have h0 : 6 ≤ p.val := by omega
          have hpne : p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
          unfold partyRole2; simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
          by_cases hev : (p.val - 6) % 2 = 0
          · have hb : ((p.val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
            have hne1 : (p.val - 6) % 2 ≠ 1 := by omega
            simp only [hb, ↓reduceIte]
            have hiff := hpref tA ⟨i.val - bPre', by omega⟩
            rw [← hp_eq] at hiff
            have hge_eq : decide (tA ≤ (p.val - 6) / 2) = decide (cA_v ≤ i.val - bPre') :=
              decide_le_eq_of_lt_eq (decide_eq_decide.mpr hiff)
            unfold isZRem2 isBPre2 isALadGe2 isBLadLt2
            cases isA <;> simp [h0, hlt, hev, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2.1, beq_false_of_ne hpne.2.2.2.1, beq_false_of_ne hpne.2.2.2.2, hge_eq, cAFin]
          · have hb : ((p.val - 6) % 2 == 0) = false := beq_false_of_ne hev
            have hodd : (p.val - 6) % 2 = 1 := by omega
            simp only [hb, Bool.false_eq_true, ↓reduceIte]
            have hiff := hpref tB ⟨i.val - bPre', by omega⟩
            rw [← hp_eq] at hiff
            have hlt_eq : decide ((p.val - 6) / 2 < tB) = decide (i.val - bPre' < cB_v) :=
              decide_eq_decide.mpr hiff
            unfold isZRem2 isBPre2 isALadGe2 isBLadLt2
            cases isA <;> simp [h0, hlt, hodd, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2.1, beq_false_of_ne hpne.2.2.2.1, beq_false_of_ne hpne.2.2.2.2, hlt_eq, cBFin]
        · have hpne : p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
          unfold partyRole2; simp only [h6, hlt, ↓reduceDIte]; change _ = false
          unfold isZRem2 isBPre2 isALadGe2 isBLadLt2
          cases isA <;> simp [hlt, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2.1, beq_false_of_ne hpne.2.2.2.1, beq_false_of_ne hpne.2.2.2.2]
    intro e he
    unfold termsL2 termsR2 at he; simp only [List.mem_append, mem_listOfFin_iff] at he
    rcases he with ((⟨i, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ((⟨j, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · apply hnoSep_pat (sub2BaseL k i) (fun idx => basePattern2 ⟨i.val, by omega⟩ (roles'.get idx))
      · intro idx; rw [hBaseL_role, ← hrAt_eq idx]; unfold basePattern2; simp [i.isLt]
      · exact allFin_eq_true_iff.mp hbaseOk ⟨i.val, by omega⟩
    · exact hStep6 (t.val + 1) t.val (by omega) (by omega) true (sub2StepAL k t) (fun p => by unfold sub2StepAL; simp [Bool.or_assoc])
    · exact hStep6 (t.val + 1) (t.val + 1) (by omega) (by omega) false (sub2StepBL k t) (fun p => by unfold sub2StepBL; simp)
    · apply hnoSep_pat (sub2BaseR k j) (fun idx => basePattern2 ⟨j.val + 10, by omega⟩ (roles'.get idx))
      · intro idx; rw [hBaseR_role, ← hrAt_eq idx]; unfold basePattern2
        have hnot10 : ¬ (j.val + 10 < 10) := by omega
        simp only [hnot10, ↓reduceDIte]
        exact congrArg (fun x => baseRole2R x _) (Fin.ext (by dsimp; omega))
      · exact allFin_eq_true_iff.mp hbaseOk ⟨j.val + 10, by omega⟩
    · exact hStep6 t.val t.val (by omega) (by omega) true (sub2StepAR k t) (fun p => by unfold sub2StepAR; simp [Bool.or_assoc])
    · exact hStep6 (t.val + 1) t.val (by omega) (by omega) false (sub2StepBR k t) (fun p => by unfold sub2StepBR; simp)
  · rw [dite_eq_right hh_lt] at hnoSep; exact absurd hnoSep (by decide)

end HECK24

end

end Papers.hec_ladder_facets
