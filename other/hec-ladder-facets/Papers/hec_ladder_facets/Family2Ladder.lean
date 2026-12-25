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

public import Papers.hec_ladder_facets.Family2Ladder5

/-!
# Family2Ladder

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-- Exact existence of a zero-separating flower (or 7-arm flower with base party `4` when
    `|M| = 6, M 4 = false`) for every even subset `M : Fin (6 + k + 1) → Bool` with
    `6 ≤ cardBool M`. -/
theorem family2_zero_sep_exists (k : Nat) (M : Fin (6 + k + 1) → Bool)
    (hcard6 : 6 ≤ cardBool M) (heven : cardBool M % 2 = 0) :
    (∃ h : Fin (6 + k + 1), M h = true ∧
      (∀ e ∈ termsL2 k ++ termsR2 k, isSeparating M h e.2 = false)) ∨
    (cardBool M = 6 ∧ M ⟨4, by omega⟩ = false ∧
      ∀ e ∈ termsL2 k ++ termsR2 k,
        isSeparating (fun p => M p || (p == ⟨4, by omega⟩)) ⟨4, by omega⟩ e.2 = false) := by
  let MA : Fin (6 + k + 1) → Bool := fun p => M p && (partyRole2 k p == ⟨6, by decide⟩)
  let MB : Fin (6 + k + 1) → Bool := fun p => M p && (partyRole2 k p == ⟨7, by decide⟩)
  -- Case 1: `3 ≤ cardBool MA` → middle `A`-ladder element has zero separating terms by 3-line monotonicity!
  by_cases hA3 : 3 ≤ cardBool MA
  · left
    let h0 := sortedTupleOfPred MA ⟨0, by omega⟩
    let h1 := sortedTupleOfPred MA ⟨1, by omega⟩
    let h2 := sortedTupleOfPred MA ⟨2, by omega⟩
    have hm0 : MA h0 = true := sortedTupleOfPred_mem MA ⟨0, by omega⟩
    have hm1 : MA h1 = true := sortedTupleOfPred_mem MA ⟨1, by omega⟩
    have hm2 : MA h2 = true := sortedTupleOfPred_mem MA ⟨2, by omega⟩
    have hlt01 : h0.val < h1.val := sortedTupleOfPred_strictMono MA ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
    have hlt12 : h1.val < h2.val := sortedTupleOfPred_strictMono MA ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.lt_succ_self 1)
    have hne01 : h0 ≠ h1 := fun h => Nat.ne_of_lt hlt01 (congrArg Fin.val h)
    have hne21 : h2 ≠ h1 := fun h => Nat.ne_of_lt hlt12 (congrArg Fin.val h).symm
    have hM0 : M h0 = true := ((Bool.and_eq_true _ _).mp hm0).1
    have hM1 : M h1 = true := ((Bool.and_eq_true _ _).mp hm1).1
    have hM2 : M h2 = true := ((Bool.and_eq_true _ _).mp hm2).1
    have hR0 : partyRole2 k h0 = ⟨6, by decide⟩ := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm0).2
    have hR1 : partyRole2 k h1 = ⟨6, by decide⟩ := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm1).2
    have hR2 : partyRole2 k h2 = ⟨6, by decide⟩ := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm2).2
    refine ⟨h1, hM1, fun e he => monotone_middle_not_sep M e.2 h0 h1 h2 hM0 hM2 hne01 hne21 (Or.inl ?_)⟩
    exact ⟨(family2_term_ladder_monotone k e he).1 h0 h1 hR0 hR1 hlt01,
           (family2_term_ladder_monotone k e he).1 h1 h2 hR1 hR2 hlt12⟩
  -- Case 2: `3 ≤ cardBool MB` → middle `B`-ladder element has zero separating terms by 3-line monotonicity!
  · by_cases hB3 : 3 ≤ cardBool MB
    · left
      let h0 := sortedTupleOfPred MB ⟨0, by omega⟩
      let h1 := sortedTupleOfPred MB ⟨1, by omega⟩
      let h2 := sortedTupleOfPred MB ⟨2, by omega⟩
      have hm0 : MB h0 = true := sortedTupleOfPred_mem MB ⟨0, by omega⟩
      have hm1 : MB h1 = true := sortedTupleOfPred_mem MB ⟨1, by omega⟩
      have hm2 : MB h2 = true := sortedTupleOfPred_mem MB ⟨2, by omega⟩
      have hlt01 : h0.val < h1.val := sortedTupleOfPred_strictMono MB ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
      have hlt12 : h1.val < h2.val := sortedTupleOfPred_strictMono MB ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.lt_succ_self 1)
      have hne01 : h0 ≠ h1 := fun h => Nat.ne_of_lt hlt01 (congrArg Fin.val h)
      have hne21 : h2 ≠ h1 := fun h => Nat.ne_of_lt hlt12 (congrArg Fin.val h).symm
      have hM0 : M h0 = true := ((Bool.and_eq_true _ _).mp hm0).1
      have hM1 : M h1 = true := ((Bool.and_eq_true _ _).mp hm1).1
      have hM2 : M h2 = true := ((Bool.and_eq_true _ _).mp hm2).1
      have hR0 : partyRole2 k h0 = ⟨7, by decide⟩ := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm0).2
      have hR1 : partyRole2 k h1 = ⟨7, by decide⟩ := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm1).2
      have hR2 : partyRole2 k h2 = ⟨7, by decide⟩ := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm2).2
      refine ⟨h1, hM1, fun e he => monotone_middle_not_sep M e.2 h0 h1 h2 hM0 hM2 hne01 hne21 (Or.inr ?_)⟩
      exact ⟨(family2_term_ladder_monotone k e he).2 h1 h2 hR1 hR2 hlt12,
             (family2_term_ladder_monotone k e he).2 h0 h1 hR0 hR1 hlt01⟩
    -- Case 3: `cardBool MA ≤ 2 ∧ cardBool MB ≤ 2`!
    · have hA_le2 : cardBool MA ≤ 2 := by omega
      have hB_le2 : cardBool MB ≤ 2 := by omega
      -- Base mask `bmask < 128` recording `M (liftBaseParty k q)` for `q : Fin 7`:
      let bmask : Nat :=
        sumFin 7 (fun q => if M (liftBaseParty k q) then 2 ^ q.val else 0)
      have hbmask_bit : ∀ q : Fin 7, bmask.testBit q.val = M (liftBaseParty k q) := by
        have hdec : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool) (q : Fin 7),
            (sumFin 7 (fun i : Fin 7 =>
              if (if i.val == 0 then c0 else if i.val == 1 then c1 else if i.val == 2 then c2
                  else if i.val == 3 then c3 else if i.val == 4 then c4 else if i.val == 5 then c5 else c6)
              then 2 ^ i.val else 0)).testBit q.val =
            (if q.val == 0 then c0 else if q.val == 1 then c1 else if q.val == 2 then c2
             else if q.val == 3 then c3 else if q.val == 4 then c4 else if q.val == 5 then c5 else c6) := by
          decide
        intro q
        have hsum_eq : bmask = sumFin 7 (fun i : Fin 7 =>
            if (if i.val == 0 then M (liftBaseParty k ⟨0, by decide⟩)
                else if i.val == 1 then M (liftBaseParty k ⟨1, by decide⟩)
                else if i.val == 2 then M (liftBaseParty k ⟨2, by decide⟩)
                else if i.val == 3 then M (liftBaseParty k ⟨3, by decide⟩)
                else if i.val == 4 then M (liftBaseParty k ⟨4, by decide⟩)
                else if i.val == 5 then M (liftBaseParty k ⟨5, by decide⟩)
                else M (liftBaseParty k ⟨6, by decide⟩)) then 2 ^ i.val else 0) := by
          dsimp only [bmask]; apply sumFin_congr; intro ⟨iv, hiv⟩
          match iv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | m + 7 => omega
        rw [hsum_eq, hdec]
        rcases q with ⟨qv, hqv⟩; match qv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | m + 7 => omega
      have hbmask_lt : bmask < 128 := by
        have hdec : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool),
            sumFin 7 (fun i : Fin 7 =>
              if (if i.val == 0 then c0 else if i.val == 1 then c1 else if i.val == 2 then c2
                  else if i.val == 3 then c3 else if i.val == 4 then c4 else if i.val == 5 then c5 else c6)
              then 2 ^ i.val else 0) < 128 := by decide
        have hsum_eq : bmask = sumFin 7 (fun i : Fin 7 =>
            if (if i.val == 0 then M (liftBaseParty k ⟨0, by decide⟩)
                else if i.val == 1 then M (liftBaseParty k ⟨1, by decide⟩)
                else if i.val == 2 then M (liftBaseParty k ⟨2, by decide⟩)
                else if i.val == 3 then M (liftBaseParty k ⟨3, by decide⟩)
                else if i.val == 4 then M (liftBaseParty k ⟨4, by decide⟩)
                else if i.val == 5 then M (liftBaseParty k ⟨5, by decide⟩)
                else M (liftBaseParty k ⟨6, by decide⟩)) then 2 ^ i.val else 0) := by
          dsimp only [bmask]; apply sumFin_congr; intro ⟨iv, hiv⟩
          match iv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | m + 7 => omega
        rw [hsum_eq]; exact hdec _ _ _ _ _ _ _
      -- Partition `cardBool M = popMask7 bmask + cardBool MA + cardBool MB`:
      have hcard_split : cardBool M = popMask7 bmask + cardBool MA + cardBool MB := by
        let MBase : Fin (6 + k + 1) → Bool := fun p => M p && isBaseRole2 (partyRole2 k p)
        have hsum3 : cardBool M = cardBool MBase + cardBool MA + cardBool MB := by
          unfold cardBool
          have hpt : ∀ p : Fin (6 + k + 1),
              (if M p then 1 else 0) =
              ((if MBase p then 1 else 0) + (if MA p then 1 else 0)) + (if MB p then 1 else 0) := by
            intro p; dsimp only [MBase, MA, MB]; unfold isBaseRole2 partyRole2
            by_cases hMp : M p = true
            · simp only [hMp, Bool.true_and, ↓reduceIte]
              by_cases h6 : p.val < 6
              · simp only [h6, ↓reduceDIte]
                have hne6 : ((⟨p.val, by omega⟩ : Fin 9) == ⟨6, by decide⟩) = false := beq_false_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                have hne7 : ((⟨p.val, by omega⟩ : Fin 9) == ⟨7, by decide⟩) = false := beq_false_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                rw [hne6, hne7]; simp
              · by_cases hlt : p.val < 6 + k
                · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
                  cases ((p.val - 6) % 2 == 0) <;> decide
                · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]; decide
            · have hMpf : M p = false := Bool.eq_false_iff.mpr hMp
              simp [hMpf]
          rw [sumFin_congr _ _ _ hpt, sumFin_add_nat, sumFin_add_nat]
        have hbase_eq : cardBool MBase = popMask7 bmask := by
          have hinj7 : ∀ a b : Fin 7, liftBaseParty k a = liftBaseParty k b → a = b :=
            inj_of_strictMono (fun _ _ h => liftBaseParty_strictMono k h)
          have htm : MBase = fun p => tupleMask (liftBaseParty k) (fun _ => true) p && M p := by
            funext p; dsimp only [MBase]; unfold tupleMask isBaseRole2 partyRole2
            by_cases h6 : p.val < 6
            · have hsum1 : sumFin 7 (fun i => if true && (liftBaseParty k i == p) then 1 else 0) = 1 := by
                have hc : sumFin 7 (fun i => if true && (liftBaseParty k i == p) then 1 else 0) =
                    sumFin 7 (fun i => if i == ⟨p.val, by omega⟩ then 1 else 0) := by
                  apply sumFin_congr; intro i
                  by_cases hi : i = ⟨p.val, by omega⟩
                  · subst hi; simp [liftBaseParty, h6]
                  · have hne : liftBaseParty k i ≠ p := by
                      intro heq; apply hi; apply Fin.ext; unfold liftBaseParty at heq
                      by_cases hi6 : i.val < 6
                      · simp [hi6] at heq; exact congrArg (fun x : Fin (6 + k + 1) => x.val) heq
                      · simp [hi6] at heq; have := congrArg (fun x : Fin (6 + k + 1) => x.val) heq; dsimp at this; omega
                    simp only [beq_false_of_ne hne, beq_false_of_ne hi, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                rw [hc, sumFin_ite_eq ⟨p.val, by omega⟩ (fun _ => 1)]
              rw [hsum1]; simp [h6]
            · by_cases hlt : p.val < 6 + k
              · have hsum0 : sumFin 7 (fun i => if true && (liftBaseParty k i == p) then 1 else 0) = 0 := by
                  have hc : sumFin 7 (fun i => if true && (liftBaseParty k i == p) then 1 else 0) =
                      sumFin 7 (fun _ => 0) := by
                    apply sumFin_congr; intro i
                    have hne : liftBaseParty k i ≠ p := by
                      intro heq; unfold liftBaseParty at heq
                      by_cases hi6 : i.val < 6
                      · simp [hi6] at heq; have := congrArg (fun x : Fin (6 + k + 1) => x.val) heq; dsimp at this; omega
                      · simp [hi6] at heq; have := congrArg (fun x : Fin (6 + k + 1) => x.val) heq; dsimp at this; omega
                    simp only [beq_false_of_ne hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  rw [hc, sumFin_zero]
                rw [hsum0]
                simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
                cases ((p.val - 6) % 2 == 0) <;> cases M p <;> decide
              · have hpO : p = liftBaseParty k ⟨6, by decide⟩ := by
                  apply Fin.ext; unfold liftBaseParty; simp; omega
                have hsum1 : sumFin 7 (fun i => if true && (liftBaseParty k i == p) then 1 else 0) = 1 := by
                  have hc : sumFin 7 (fun i => if true && (liftBaseParty k i == p) then 1 else 0) =
                      sumFin 7 (fun i => if i == ⟨6, by decide⟩ then 1 else 0) := by
                    apply sumFin_congr; intro i
                    by_cases hi : i = ⟨6, by decide⟩
                    · subst hi; simp [hpO]
                    · have hne : liftBaseParty k i ≠ p := fun h => hi (hinj7 i ⟨6, by decide⟩ (h.trans hpO))
                      simp only [beq_false_of_ne hne, beq_false_of_ne hi, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  rw [hc, sumFin_ite_eq ⟨6, by decide⟩ (fun _ => 1)]
                rw [hsum1]; simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]; cases M p <;> decide
          rw [htm, cardBool_tupleMask_and (liftBaseParty k) hinj7 (fun _ => true) M]
          unfold popMask7
          apply sumFin_congr; intro q; rw [hbmask_bit q]; simp
        rw [hsum3, hbase_eq]
      -- Now split `|M| ≥ 8` vs `|M| = 6`:
      by_cases hge8 : 8 ≤ cardBool M
      · exact Or.inl (family2_zero_sep_ge8 k M heven hge8 bmask hbmask_bit hbmask_lt hA_le2 hB_le2 hcard_split)
      · -- Subcase 3b (`cardBool M = 6`): use `checkCard6_2_all` (`pickHeavy2Card6 bmask lbits`)!
        have hM6 : cardBool M = 6 := by omega
        let bcnt := popMask7 bmask
        let m := 6 - bcnt
        have hbcnt_bounds : 2 ≤ bcnt ∧ bcnt ≤ 6 := by
          have : bcnt + cardBool MA + cardBool MB = 6 := by omega
          omega
        let bPre := sumFin 6 (fun q => if bmask.testBit q.val then 1 else 0)
        -- Extract sorted ladder elements `MLad` of `M`:
        let MLad : Fin (6 + k + 1) → Bool := fun p => M p && (partyRole2 k p == ⟨6, by decide⟩ || partyRole2 k p == ⟨7, by decide⟩)
        have hMLad_card : cardBool MLad = m := by
          have hadd : cardBool MLad = cardBool MA + cardBool MB := by
            unfold cardBool
            have hpt : ∀ p : Fin (6 + k + 1),
                (if MLad p then 1 else 0) = (if MA p then 1 else 0) + (if MB p then 1 else 0) := by
              intro p; dsimp only [MLad, MA, MB]
              by_cases hMp : M p = true
              · simp only [hMp, Bool.true_and]
                by_cases h6 : partyRole2 k p = ⟨6, by decide⟩
                · have hne7 : partyRole2 k p ≠ ⟨7, by decide⟩ := fun h => by rw [h6] at h; exact absurd h (by decide)
                  simp [h6]
                · simp only [beq_false_of_ne h6, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              · have hMpf : M p = false := Bool.eq_false_iff.mpr hMp
                simp [hMpf]
            rw [sumFin_congr _ _ _ hpt, sumFin_add_nat]
          omega
        let lbits : Nat := sumFin (cardBool MLad) (fun i =>
          if partyRole2 k (sortedTupleOfPred MLad i) == ⟨7, by decide⟩ then 2 ^ i.val else 0)
        have hlbits_bit : ∀ i : Fin (cardBool MLad),
            lbits.testBit i.val = (partyRole2 k (sortedTupleOfPred MLad i) == ⟨7, by decide⟩) := by
          have hgen : ∀ (n : Nat) (hn : n ≤ 4) (f : Fin n → Bool) (i : Fin n),
              (sumFin n (fun j => if f j then 2 ^ j.val else 0)).testBit i.val = f i := by
            intro n hn f i
            match n with
            | 0 => exact Fin.elim0 i
            | 1 =>
              have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by omega); subst hi0
              change (0 + if f ⟨0, by decide⟩ then 2 ^ 0 else 0).testBit 0 = f ⟨0, by decide⟩
              cases hf0 : f ⟨0, by decide⟩ <;> rfl
            | 2 =>
              have hdec : ∀ (c0 c1 : Bool) (j : Fin 2),
                  (sumFin 2 (fun t : Fin 2 => if (if t.val == 0 then c0 else c1) then 2 ^ t.val else 0)).testBit j.val =
                  (if j.val == 0 then c0 else c1) := by decide
              have hs : sumFin 2 (fun j => if f j then 2 ^ j.val else 0) =
                  sumFin 2 (fun t : Fin 2 => if (if t.val == 0 then f ⟨0, by decide⟩ else f ⟨1, by decide⟩) then 2 ^ t.val else 0) := by
                apply sumFin_congr; intro ⟨tv, htv⟩; match tv with | 0 | 1 => rfl | _ + 2 => omega
              rw [hs, hdec]; rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 => rfl | _ + 2 => omega
            | 3 =>
              have hdec : ∀ (c0 c1 c2 : Bool) (j : Fin 3),
                  (sumFin 3 (fun t : Fin 3 => if (if t.val == 0 then c0 else if t.val == 1 then c1 else c2) then 2 ^ t.val else 0)).testBit j.val =
                  (if j.val == 0 then c0 else if j.val == 1 then c1 else c2) := by decide
              have hs : sumFin 3 (fun j => if f j then 2 ^ j.val else 0) =
                  sumFin 3 (fun t : Fin 3 => if (if t.val == 0 then f ⟨0, by decide⟩ else if t.val == 1 then f ⟨1, by decide⟩ else f ⟨2, by decide⟩) then 2 ^ t.val else 0) := by
                apply sumFin_congr; intro ⟨tv, htv⟩; match tv with | 0 | 1 | 2 => rfl | _ + 3 => omega
              rw [hs, hdec]; rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 => rfl | _ + 3 => omega
            | 4 =>
              have hdec : ∀ (c0 c1 c2 c3 : Bool) (j : Fin 4),
                  (sumFin 4 (fun t : Fin 4 => if (if t.val == 0 then c0 else if t.val == 1 then c1 else if t.val == 2 then c2 else c3) then 2 ^ t.val else 0)).testBit j.val =
                  (if j.val == 0 then c0 else if j.val == 1 then c1 else if j.val == 2 then c2 else c3) := by decide
              have hs : sumFin 4 (fun j => if f j then 2 ^ j.val else 0) =
                  sumFin 4 (fun t : Fin 4 => if (if t.val == 0 then f ⟨0, by decide⟩ else if t.val == 1 then f ⟨1, by decide⟩ else if t.val == 2 then f ⟨2, by decide⟩ else f ⟨3, by decide⟩) then 2 ^ t.val else 0) := by
                apply sumFin_congr; intro ⟨tv, htv⟩; match tv with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
              rw [hs, hdec]; rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
            | m' + 5 => omega
          exact hgen (cardBool MLad) (by omega) _
        have hlbits_lt : lbits < 2 ^ m := by
          have hgen : ∀ (n : Nat) (f : Fin n → Bool), sumFin n (fun j => if f j then 2 ^ j.val else 0) < 2 ^ n := by
            intro n; induction n with
            | zero => intro _; simp [sumFin]
            | succ n' ihn =>
              intro f; simp only [sumFin, Nat.pow_succ]
              have := ihn (fun j => f j.castSucc)
              cases f (Fin.last n') <;> simp <;> omega
          rw [← hMLad_card]; exact hgen (cardBool MLad) _
        have hlbits_lt16 : lbits < 16 := by
          have hm4 : m ≤ 4 := by omega
          have hpow : 2 ^ m ≤ 16 := by
            match m with | 0 | 1 | 2 | 3 | 4 => decide | m' + 5 => omega
          omega
        -- Verify `card6LadCount2 lbits m false = cardBool MA` and `card6LadCount2 lbits m true = cardBool MB`:
        have hcnt_B : card6LadCount2 lbits m true = cardBool MB := by
          unfold card6LadCount2
          have hcast : sumFin m (fun i => if lbits.testBit i.val == true then 1 else 0) =
              sumFin (cardBool MLad) (fun i => if lbits.testBit i.val == true then 1 else 0) := by
            rw [hMLad_card]
          rw [hcast]
          have hcongr : sumFin (cardBool MLad) (fun i => if lbits.testBit i.val == true then 1 else 0) =
              sumFin (cardBool MLad) (fun i => if MB (sortedTupleOfPred MLad i) then 1 else 0) := by
            apply sumFin_congr; intro i; rw [hlbits_bit i]
            have hmL := sortedTupleOfPred_mem MLad i
            have hMp : M (sortedTupleOfPred MLad i) = true := ((Bool.and_eq_true _ _).mp hmL).1
            dsimp only [MB]; simp [hMp]
          rw [hcongr]
          have hinjL := inj_of_strictMono (sortedTupleOfPred_strictMono MLad)
          have h1 := cardBool_tupleMask_and (sortedTupleOfPred MLad) hinjL (fun _ => true) MB
          rw [tupleMask_sortedTupleOfPred] at h1
          have hMB_sub : (fun p => MLad p && MB p) = MB := by
            funext p; dsimp only [MLad, MB]; cases M p <;> cases (partyRole2 k p == ⟨7, by decide⟩) <;> simp
          rw [hMB_sub] at h1; rw [h1]; unfold cardBool; simp
        have hcnt_A : card6LadCount2 lbits m false = cardBool MA := by
          have htot : card6LadCount2 lbits m false + card6LadCount2 lbits m true = m := by
            unfold card6LadCount2; rw [← sumFin_add_nat]
            have h1 : sumFin m (fun i => (if lbits.testBit i.val == false then 1 else 0) + (if lbits.testBit i.val == true then 1 else 0)) =
                sumFin m (fun _ => 1) := by
              apply sumFin_congr; intro i; cases lbits.testBit i.val <;> rfl
            rw [h1]
            clear h1; induction m with | zero => rfl | succ m' ihm => simp [sumFin, ihm]
          omega
        -- Query `checkCard6_2_all` at `code = bmask * 16 + lbits`:
        let code := bmask * 16 + lbits
        have hcode_lt : code < 2048 := by omega
        have hchk := checkCard6_2_all code hcode_lt
        unfold checkCard6Code2 at hchk; dsimp only at hchk
        have hdb : code / 16 = bmask := by dsimp [code]; omega
        have hdl : code % 16 = lbits := by dsimp [code]; omega
        rw [hdb, hdl] at hchk
        have hcond1 : (2 ≤ popMask7 bmask && popMask7 bmask ≤ 6) = true := by
          dsimp only [bcnt] at hbcnt_bounds; simp [hbcnt_bounds.1, hbcnt_bounds.2]
        have hcond2 : (lbits < 2 ^ m && card6LadCount2 lbits m false ≤ 2 && card6LadCount2 lbits m true ≤ 2) = true := by
          simp [hlbits_lt, hcnt_A, hcnt_B, hA_le2, hB_le2]
        change (if (2 ≤ popMask7 bmask && popMask7 bmask ≤ 6) = true then _ else true) = true at hchk
        rw [hcond1] at hchk; simp only [↓reduceIte] at hchk
        change (if (lbits < 2 ^ m && card6LadCount2 lbits m false ≤ 2 && card6LadCount2 lbits m true ≤ 2) = true then _ else true) = true at hchk
        rw [hcond2] at hchk; simp only [↓reduceIte] at hchk
        -- Split `pickHeavy2Card6 bmask lbits < 6` vs `== 6` using top-level `family2_bridge_card6`:
        by_cases hch6 : pickHeavy2Card6 bmask lbits < 6
        · simp only [hch6, ↓reduceIte] at hchk
          left
          rcases family2_bridge_card6 k M M bmask m lbits (pickHeavy2Card6 bmask lbits) hMLad_card hlbits_bit hbmask_bit (fun _ _ _ => rfl) hchk with ⟨h, hMh, hns, _⟩
          exact ⟨h, hMh, hns⟩
        · simp only [hch6, ↓reduceIte] at hchk
          by_cases hch_eq : pickHeavy2Card6 bmask lbits = 6
          · have hb6 : (pickHeavy2Card6 bmask lbits == 6) = true := beq_iff_eq.mpr hch_eq
            rw [hb6] at hchk; simp only [↓reduceIte, Bool.and_eq_true] at hchk
            rcases hchk with ⟨hnot4_bit, hnoSep7⟩
            have hbf4 : bmask.testBit 4 = false := by
              cases h : bmask.testBit 4
              · rfl
              · rw [h] at hnot4_bit; exact absurd hnot4_bit (by decide)
            have hM4_false : M ⟨4, by omega⟩ = false := by
              have hb4 := hbmask_bit ⟨4, by decide⟩
              have h4eq : liftBaseParty k ⟨4, by decide⟩ = ⟨4, by omega⟩ := by apply Fin.ext; unfold liftBaseParty; simp
              rw [h4eq] at hb4; rw [← hb4, hbf4]
            let M7 : Fin (6 + k + 1) → Bool := fun p => M p || (p == ⟨4, by omega⟩)
            have hbit7 : ∀ q : Fin 7, (bmask + 16).testBit q.val = M7 (liftBaseParty k q) := by
              have hdec : ∀ (bm : Nat) (hbm : bm < 128), bm.testBit 4 = false → ∀ q : Fin 7,
                  (bm + 16).testBit q.val = (bm.testBit q.val || (q.val == 4)) := by
                have hAll : allPow2 7 0 (fun bm =>
                    if bm < 128 then
                      if !bm.testBit 4 then
                        allFin 7 (fun q => (bm + 16).testBit q.val == (bm.testBit q.val || (q.val == 4)))
                      else true
                    else true) = true := by decide
                intro bm hbm hbf q
                have h1 := (allPow2_eq_true_iff 7 0 _).mp hAll bm (Nat.zero_le _) hbm
                simp only [hbm, hbf, ↓reduceIte, Bool.not_false] at h1
                exact beq_iff_eq.mp (allFin_eq_true_iff.mp h1 q)
              intro q
              rw [hdec bmask hbmask_lt hbf4 q, hbmask_bit q]
              dsimp only [M7]; unfold liftBaseParty
              by_cases hq6 : q.val < 6
              · simp only [hq6, ↓reduceDIte]
                by_cases hq4 : q.val = 4
                · have h1 : (⟨q.val, by omega⟩ : Fin (6 + k + 1)) = ⟨4, by omega⟩ := Fin.ext hq4
                  simp [hq4]
                · have h1 : (⟨q.val, by omega⟩ : Fin (6 + k + 1)) ≠ ⟨4, by omega⟩ := fun h => hq4 (congrArg Fin.val h)
                  simp [beq_false_of_ne hq4, beq_false_of_ne h1]
              · have hq4 : q.val ≠ 4 := by omega
                have h1 : (⟨6 + k, by omega⟩ : Fin (6 + k + 1)) ≠ ⟨4, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp [hq6, beq_false_of_ne hq4, beq_false_of_ne h1]
            have hM7_lad : ∀ p : Fin (6 + k + 1), 6 ≤ p.val → p.val < 6 + k → M7 p = M p := by
              intro p h6 hlt; dsimp only [M7]
              have hne4 : p ≠ ⟨4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              simp [beq_false_of_ne hne4]
            let h4Idx := sumFin 4 (fun q => if bmask.testBit q.val then 1 else 0)
            rcases family2_bridge_card6 k M M7 (bmask + 16) m lbits h4Idx hMLad_card hlbits_bit hbit7 hM7_lad hnoSep7 with ⟨h, _, hns7, hEqSort⟩
            -- Verify `sortedTupleOfPred M7 h4Idx = ⟨4, by omega⟩`!
            have hcardM7 : cardBool M7 = 7 := by
              have hsplit7 : cardBool M7 = cardBool M + 1 := by
                unfold cardBool
                have hpt : ∀ p : Fin (6 + k + 1),
                    (if M7 p then 1 else 0) = (if M p then 1 else 0) + (if p == ⟨4, by omega⟩ then 1 else 0) := by
                  intro p; dsimp only [M7]
                  by_cases hp4 : p = ⟨4, by omega⟩
                  · subst hp4; simp [hM4_false]
                  · simp [beq_false_of_ne hp4]
                rw [sumFin_congr _ _ _ hpt, sumFin_add_nat, sumFin_ite_eq ⟨4, by omega⟩ (fun _ => 1)]
              omega
            have hh4_lt : h4Idx < cardBool M7 := by
              have hle4 : h4Idx ≤ 4 := by
                dsimp only [h4Idx]
                have hgen : ∀ (n : Nat) (f : Fin n → Bool), sumFin n (fun q => if f q then 1 else 0) ≤ n := by
                  intro n; induction n with | zero => intro _; exact Nat.le_refl 0 | succ n' ih => intro f; simp only [sumFin]; have := ih (fun q => f q.castSucc); cases f (Fin.last n') <;> simp <;> omega
                exact hgen 4 _
              omega
            have hsort_eq4 : sortedTupleOfPred M7 ⟨h4Idx, hh4_lt⟩ = ⟨4, by omega⟩ := by
              have hmem4 : M7 ⟨4, by omega⟩ = true := by dsimp only [M7]; simp
              rcases (mem_sortedTupleOfPred_iff M7 ⟨4, by omega⟩).mp hmem4 with ⟨idx4, hidx4⟩
              -- `idx4.val` equals the number of elements `< 4` in `M7`, which equals `h4Idx`!
              have hidx4_eq : idx4.val = h4Idx := by
                have hlt4_card : cardBool (fun p : Fin (6 + k + 1) => M7 p && decide (p.val < 4)) = h4Idx := by
                  have hinj4 : ∀ a b : Fin 4, (⟨a.val, by omega⟩ : Fin (6 + k + 1)) = ⟨b.val, by omega⟩ → a = b :=
                    fun a b h => Fin.ext (congrArg (fun x : Fin (6 + k + 1) => x.val) h)
                  have htm : (fun p : Fin (6 + k + 1) => M7 p && decide (p.val < 4)) =
                      fun p => tupleMask (fun q : Fin 4 => ⟨q.val, by omega⟩) (fun _ => true) p && M7 p := by
                    funext p; unfold tupleMask
                    by_cases hp4 : p.val < 4
                    · have hs : sumFin 4 (fun i => if true && ((⟨i.val, by omega⟩ : Fin (6 + k + 1)) == p) then 1 else 0) = 1 := by
                        have hc : sumFin 4 (fun i => if true && ((⟨i.val, by omega⟩ : Fin (6 + k + 1)) == p) then 1 else 0) =
                            sumFin 4 (fun i => if i == ⟨p.val, hp4⟩ then 1 else 0) := by
                          apply sumFin_congr; intro i
                          by_cases hi : i = ⟨p.val, hp4⟩
                          · subst hi; simp
                          · have hne : (⟨i.val, by omega⟩ : Fin (6 + k + 1)) ≠ p := fun h => hi (Fin.ext (congrArg (fun x : Fin (6 + k + 1) => x.val) h))
                            simp only [beq_false_of_ne hne, beq_false_of_ne hi, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                        rw [hc, sumFin_ite_eq ⟨p.val, hp4⟩ (fun _ => 1)]
                      rw [hs]; simp [hp4]
                    · have hs : sumFin 4 (fun i => if true && ((⟨i.val, by omega⟩ : Fin (6 + k + 1)) == p) then 1 else 0) = 0 := by
                        have hc : sumFin 4 (fun i => if true && ((⟨i.val, by omega⟩ : Fin (6 + k + 1)) == p) then 1 else 0) =
                            sumFin 4 (fun _ => 0) := by
                          apply sumFin_congr; intro i
                          have hne : (⟨i.val, by omega⟩ : Fin (6 + k + 1)) ≠ p := fun h => by
                            have := congrArg (fun x : Fin (6 + k + 1) => x.val) h; dsimp at this; omega
                          simp only [beq_false_of_ne hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                        rw [hc, sumFin_zero]
                      rw [hs]; simp [hp4]
                  rw [htm, cardBool_tupleMask_and _ hinj4 (fun _ => true) M7]
                  dsimp only [h4Idx]; apply sumFin_congr; intro q
                  have hbmq := hbmask_bit ⟨q.val, by omega⟩
                  have hlq : liftBaseParty k ⟨q.val, by omega⟩ = ⟨q.val, by omega⟩ := by
                    have hq6 : q.val < 6 := by have := q.isLt; omega
                    apply Fin.ext; unfold liftBaseParty; simp [hq6]
                  rw [hlq] at hbmq
                  have hne4 : (⟨q.val, by omega⟩ : Fin (6 + k + 1)) ≠ ⟨4, by omega⟩ := fun h => by
                    have := congrArg (fun x : Fin (6 + k + 1) => x.val) h; dsimp at this; omega
                  dsimp only [M7]; simp [beq_false_of_ne hne4, hbmq]
                have hlt4_idx : cardBool (fun p : Fin (6 + k + 1) => M7 p && decide (p.val < 4)) = idx4.val := by
                  have hinj7 := inj_of_strictMono (sortedTupleOfPred_strictMono M7)
                  have h1 := cardBool_tupleMask_and (sortedTupleOfPred M7) hinj7 (fun _ => true) (fun p => decide (p.val < 4))
                  rw [tupleMask_sortedTupleOfPred] at h1
                  rw [h1]
                  have hterm : ∀ i : Fin (cardBool M7),
                      (if true && decide ((sortedTupleOfPred M7 i).val < 4) then 1 else 0) =
                      if i.val < idx4.val then 1 else 0 := by
                    intro i
                    by_cases hi : i.val < idx4.val
                    · have hlt := sortedTupleOfPred_strictMono M7 i idx4 hi
                      rw [hidx4] at hlt; simp [hi, hlt]
                    · have hge : ¬ ((sortedTupleOfPred M7 i).val < 4) := by
                        by_cases heq : i.val = idx4.val
                        · have : i = idx4 := Fin.ext heq; subst this; rw [hidx4]; simp
                        · have hgt := sortedTupleOfPred_strictMono M7 idx4 i (by omega)
                          rw [hidx4] at hgt; dsimp at hgt; omega
                      simp [hi, hge]
                  rw [sumFin_congr _ _ _ hterm]
                  have hsum_lt : ∀ (n m0 : Nat), m0 ≤ n → sumFin n (fun i : Fin n => if i.val < m0 then 1 else 0) = m0 := by
                    intro n; induction n with
                    | zero => intro m0 hm0; simp [sumFin]; omega
                    | succ n' ihn =>
                      intro m0 hm0; simp only [sumFin, Fin.val_castSucc, Fin.val_last]
                      by_cases hm : m0 ≤ n'
                      · have hnot : ¬ (n' < m0) := by omega
                        simp [hnot, ihn m0 hm]
                      · have hmeq : m0 = n' + 1 := by omega
                        subst hmeq
                        have hlt : n' < n' + 1 := by omega
                        have hall : sumFin n' (fun i : Fin n' => if i.val < n' + 1 then 1 else 0) =
                            sumFin n' (fun i : Fin n' => if i.val < n' then 1 else 0) := by
                          apply sumFin_congr; intro i; have := i.isLt; simp [this, Nat.lt_succ_of_lt this]
                        rw [hall, ihn n' (Nat.le_refl _)]; simp [hlt]
                  exact hsum_lt (cardBool M7) idx4.val (Nat.le_of_lt idx4.isLt)
                omega
              have heqFin : (⟨h4Idx, hh4_lt⟩ : Fin (cardBool M7)) = idx4 := Fin.ext hidx4_eq.symm
              rw [heqFin, hidx4]
            have hh_eq4 : h = ⟨4, by omega⟩ := (hEqSort hh4_lt).trans hsort_eq4
            right
            refine ⟨hM6, hM4_false, ?_⟩
            dsimp only [M7] at hns7; rw [hh_eq4] at hns7; exact hns7
          · simp [beq_false_of_ne hch_eq] at hchk

/-- Complete all-`k` even-parity vanishing for ALL `|M| = 2p ≥ 6` via 3-step induction:
    (A) `|M| = 6, M 4 = true`; (B) `|M| = 6, M 4 = false` (via `flower7`); (C) `|M| = 2p ≥ 8`. -/
theorem family2_evenParity_cardGe6 (k : Nat)
    (D : (Fin (6 + k) → Bool) → Int)
    (hbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (hsat : ∀ w : Fin (6 + k + 1) → Nat,
      evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
      evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0)
    (hcard4 : ∀ M : Fin (6 + k + 1) → Bool, cardBool M = 4 → evalPhys D (evenParityInt M) = 0) :
    ∀ M : Fin (6 + k + 1) → Bool, 6 ≤ cardBool M → cardBool M % 2 = 0 →
      evalPhys D (evenParityInt M) = 0 := by
  have hcard2 : ∀ S : Fin (6 + k + 1) → Bool, cardBool S = 2 → evalPhys D (evenParityInt S) = 0 := by
    intro S hS2
    let u := sortedTupleOfPred S ⟨0, by omega⟩
    let v := sortedTupleOfPred S ⟨1, by omega⟩
    have hlt : u.val < v.val := sortedTupleOfPred_strictMono S ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
    have hne : u ≠ v := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    have hpw : evenParityInt S = fun X => Int.ofNat (boolDist (X u) (X v)) := by
      funext X; unfold evenParityInt evenParityNat
      have hinj := inj_of_strictMono (sortedTupleOfPred_strictMono S)
      have h1 := cardBool_tupleMask_and (sortedTupleOfPred S) hinj (fun _ => true) X
      rw [tupleMask_sortedTupleOfPred] at h1
      rw [h1]
      have hcast : sumFin (cardBool S) (fun i => if true && X (sortedTupleOfPred S i) then 1 else 0) =
          (if X u then 1 else 0) + (if X v then 1 else 0) := by
        have h2 : ∀ (n : Nat) (hn : n = 2) (f : Fin n → Nat),
            sumFin n f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
          intro n hn f; subst hn; simp [sumFin]
        rw [h2 (cardBool S) hS2]; simp [u, v]
      rw [hcast]; unfold boolDist; cases X u <;> cases X v <;> rfl
    rw [hpw]; exact hbell u v hne
  have hlt6 : ∀ S : Fin (6 + k + 1) → Bool, 2 ≤ cardBool S → cardBool S < 6 → cardBool S % 2 = 0 →
      evalPhys D (evenParityInt S) = 0 := by
    intro S h2 h6 hev
    have hcases : cardBool S = 2 ∨ cardBool S = 4 := by omega
    rcases hcases with h | h
    · exact hcard2 S h
    · exact hcard4 S h
  -- Step A: `|M| = 6` and `M 4 = true`:
  have hcard6_has4 : ∀ M : Fin (6 + k + 1) → Bool, cardBool M = 6 → M ⟨4, by omega⟩ = true →
      evalPhys D (evenParityInt M) = 0 := by
    intro M h6 hM4
    rcases family2_zero_sep_exists k M (by omega) (by omega) with ⟨h, hMh, hns⟩ | ⟨_, hfalse, _⟩
    · apply evalPhys_evenParity_flower2p_step D hbell M h hMh (by omega) (by omega)
      · apply hsat
        exact flower_zero_sep_saturates (termsL2 k) (termsR2 k)
          (family2_purifier_false k).1 (family2_purifier_false k).2
          (physNetCoeff2 k) (evalPhys_physNetCoeff2 k) (family2_superbalanced k)
          M h hMh (by omega)
          (fun e he => hns e (List.mem_append_left _ he))
          (fun e he => hns e (List.mem_append_right _ he))
      · intro S h2 hlt hev; exact hlt6 S h2 (by omega) hev
    · rw [hM4] at hfalse; contradiction
  -- Step B: `|M| = 6` (general):
  have hcard6 : ∀ M : Fin (6 + k + 1) → Bool, cardBool M = 6 → evalPhys D (evenParityInt M) = 0 := by
    intro M h6
    rcases family2_zero_sep_exists k M (by omega) (by omega) with ⟨h, hMh, hns⟩ | ⟨_, hM4f, hns7⟩
    · apply evalPhys_evenParity_flower2p_step D hbell M h hMh (by omega) (by omega)
      · apply hsat
        exact flower_zero_sep_saturates (termsL2 k) (termsR2 k)
          (family2_purifier_false k).1 (family2_purifier_false k).2
          (physNetCoeff2 k) (evalPhys_physNetCoeff2 k) (family2_superbalanced k)
          M h hMh (by omega)
          (fun e he => hns e (List.mem_append_left _ he))
          (fun e he => hns e (List.mem_append_right _ he))
      · intro S h2 hlt hev; exact hlt6 S h2 (by omega) hev
    · apply evalPhys_evenParity_flower7_step D hbell M ⟨4, by omega⟩ hM4f h6
      · apply hsat
        have hM7_card : 4 ≤ cardBool (fun p => M p || (p == ⟨4, by omega⟩)) := by
          have hge : cardBool M ≤ cardBool (fun p => M p || (p == ⟨4, by omega⟩)) := by
            unfold cardBool
            have hmono : ∀ (n : Nat) (f g : Fin n → Nat), (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g := by
              intro n; induction n with | zero => intro _ _ _; exact Nat.le_refl 0 | succ n' ih => intro f g h; simp only [sumFin]; have := ih _ _ (fun i => h i.castSucc); have := h (Fin.last n'); omega
            exact hmono _ _ _ (fun p => by cases hMp : M p <;> simp [hMp])
          omega
        exact flower_zero_sep_saturates (termsL2 k) (termsR2 k)
          (family2_purifier_false k).1 (family2_purifier_false k).2
          (physNetCoeff2 k) (evalPhys_physNetCoeff2 k) (family2_superbalanced k)
          (fun p => M p || (p == ⟨4, by omega⟩)) ⟨4, by omega⟩ (by simp) hM7_card
          (fun e he => hns7 e (List.mem_append_left _ he))
          (fun e he => hns7 e (List.mem_append_right _ he))
      · exact hlt6
      · exact hcard6_has4
  -- Step C: Strong induction on `n = cardBool M` for all even `|M| ≥ 6`:
  have hStrong : ∀ (n : Nat) (M : Fin (6 + k + 1) → Bool),
      cardBool M ≤ n → 2 ≤ cardBool M → cardBool M % 2 = 0 → evalPhys D (evenParityInt M) = 0 := by
    intro n; induction n with
    | zero => intro M hle h2 _; omega
    | succ n' ih =>
      intro M hle h2 hev
      by_cases hlt : cardBool M ≤ n'
      · exact ih M hlt h2 hev
      · have heq : cardBool M = n' + 1 := by omega
        by_cases hlt6' : cardBool M < 6
        · exact hlt6 M h2 hlt6' hev
        · by_cases heq6 : cardBool M = 6
          · exact hcard6 M heq6
          · have hge8 : 8 ≤ cardBool M := by omega
            rcases family2_zero_sep_exists k M (by omega) hev with ⟨h, hMh, hns⟩ | ⟨h6, _, _⟩
            · apply evalPhys_evenParity_flower2p_step D hbell M h hMh (by omega) hev
              · apply hsat
                exact flower_zero_sep_saturates (termsL2 k) (termsR2 k)
                  (family2_purifier_false k).1 (family2_purifier_false k).2
                  (physNetCoeff2 k) (evalPhys_physNetCoeff2 k) (family2_superbalanced k)
                  M h hMh (by omega)
                  (fun e he => hns e (List.mem_append_left _ he))
                  (fun e he => hns e (List.mem_append_right _ he))
              · intro S hS2 hSlt hSev; exact ih S (by omega) hS2 hSev
            · omega
  intro M h6 hev
  exact hStrong (cardBool M) M (Nat.le_refl _) (by omega) hev

/-! ## 6. Main All-`k` Facetness, Conical Indecomposability, and No Two-Stage `l1` Split -/

/-- Exact all-`k` hyperplane uniqueness: any integer functional `D` vanishing on `∅` and on all
    positive-weight star graphs that saturate `k24_2ladder_G1` is an integer multiple of `physNetCoeff2 k`! -/
theorem family2_hyperplane_unique (k : Nat)
    (D : (Fin (6 + k) → Bool) → Int)
    (hD0 : D (fun _ => false) = 0)
    (hsat : ∀ w : Fin (6 + k + 1) → Nat,
      evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
      evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0) :
    ∀ A : Fin (6 + k) → Bool, D A = D (primSub2 k) * physNetCoeff2 k A := by
  let anchorM := liftBasePred k (baseG1Pred42 baseG1AnchorIdx)
  let c : Int := evalPhys D (evenParityInt anchorM)
  let R : (Fin (6 + k) → Bool) → Int := fun A => 4 * D A + c * physNetCoeff2 k A
  have hR0 : R (fun _ => false) = 0 := by
    dsimp only [R]; rw [hD0, physNetCoeff2_empty]; simp
  have hRsat : ∀ w : Fin (6 + k + 1) → Nat,
      evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
      evalPhys R (fun X => Int.ofNat (starEntropy w X)) = 0 := by
    intro w hw; dsimp only [R]
    rw [evalPhys_add_left_fn, evalPhys_smul_left_fn, evalPhys_smul_left_fn, hsat w hw, hw]
    simp
  have hRbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys R (fun X => Int.ofNat (boolDist (X u) (X v))) = 0 := by
    intro u v hne
    have hconv : (fun X => Int.ofNat (boolDist (X u) (X v))) =
        fun X => Int.ofNat (starEntropy (wBellPair u v) X) := by
      funext X; rw [starEntropy_wBellPair hne X]
    rw [hconv]; apply hRsat; rw [← hconv]; exact family2_superbalanced k u v hne
  have hRanchor : evalPhys R (evenParityInt anchorM) = 0 := by
    dsimp only [R]
    rw [evalPhys_add_left_fn, evalPhys_smul_left_fn, evalPhys_smul_left_fn, family2_anchor_val k]
    dsimp only [c]; omega
  have hRcard4 := family2_evenParity_card4 k R hRbell hRsat hRanchor
  have hRcardGe6 := family2_evenParity_cardGe6 k R hRbell hRsat hRcard4
  have hReven : ∀ M : Fin (6 + k + 1) → Bool, 2 ≤ cardBool M → cardBool M % 2 = 0 →
      evalPhys R (evenParityInt M) = 0 := by
    intro M h2 hev
    by_cases hM2 : cardBool M = 2
    · let u := sortedTupleOfPred M ⟨0, by omega⟩
      let v := sortedTupleOfPred M ⟨1, by omega⟩
      have hne : u ≠ v := fun h => Nat.ne_of_lt (sortedTupleOfPred_strictMono M ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one) (congrArg Fin.val h)
      have hpw : evenParityInt M = fun X => Int.ofNat (boolDist (X u) (X v)) := by
        funext X; unfold evenParityInt evenParityNat
        have hinj := inj_of_strictMono (sortedTupleOfPred_strictMono M)
        have h1 := cardBool_tupleMask_and (sortedTupleOfPred M) hinj (fun _ => true) X
        rw [tupleMask_sortedTupleOfPred] at h1; rw [h1]
        have h2s : ∀ (n : Nat) (hn : n = 2) (f : Fin n → Nat), sumFin n f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
          intro n hn f; subst hn; simp [sumFin]
        rw [h2s (cardBool M) hM2]; unfold boolDist; simp [u, v]; cases X u <;> cases X v <;> rfl
      rw [hpw]; exact hRbell u v hne
    · by_cases hM4 : cardBool M = 4
      · exact hRcard4 M hM4
      · exact hRcardGe6 M (by omega) hev
  have hRzero := phys_functional_eq_zero_of_evenParity_zero R hR0 hReven
  have hc_eq : c = -(4 * D (primSub2 k)) := by
    have hp := hRzero (primSub2 k)
    dsimp only [R] at hp; rw [physNetCoeff2_primSub2 k] at hp; omega
  intro A
  have hA := hRzero A
  dsimp only [R] at hA; rw [hc_eq] at hA
  have hmul : 4 * D A = 4 * (D (primSub2 k) * physNetCoeff2 k A) := by
    have h1 : -(4 * D (primSub2 k)) * physNetCoeff2 k A = -(4 * (D (primSub2 k) * physNetCoeff2 k A)) := by
      rw [Int.neg_mul, Int.mul_assoc]
    omega
  omega

/-- **Main Theorem 1 (All-`N` Superbalanced Facetness of `k24_2ladder_G1`):**
    For EVERY `k : Nat` (`N = 6 + k ≥ 6`), `k24_2ladder_G1` is a valid (over `RatWeight` and `Nat`),
    superbalanced, primitive (`gcd = 1`), `nnz = 22 + 2k` facet of the `N`-party holographic entropy cone
    whose hyperplane is uniquely spanned by its saturating positive-weight star graphs, strictly positive
    on `posStar2 k`, and bounded by `K(4) ≤ 4`. -/
theorem family2_is_facet (k : Nat) :
    -- 1. Valid over rational edge weights (`RatWeight`)
    (∀ {V : Nat} (edges : List (Fin V × Fin V × RatWeight)),
      (∀ e ∈ edges, (0 : RatWeight) ≤ e.2.2) →
      ∀ bdyRegion : Fin V → Option (Fin (6 + k + 1)),
        closedFormRHS2 k (minCutEntropy edges bdyRegion) ≤
          closedFormLHS2 k (minCutEntropy edges bdyRegion)) ∧
    -- 2. Superbalanced (vanishes on all Bell pairs)
    (∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (boolDist (X u) (X v))) = 0) ∧
    -- 3. Exact `nnz = 22 + 2k` pairwise-distinct terms and `ℤ`-primitivity (`gcd = 1`)
    (((termsL2 k ++ termsR2 k).map Prod.snd).Nodup ∧
     ((termsL2 k ++ termsR2 k).map Prod.snd).length = 22 + 2 * k ∧
     ∀ d : Int, (∀ A, d ∣ physNetCoeff2 k A) → d = 1 ∨ d = -1) ∧
    -- 4. Strictly positive on a holographic star graph (`4 > 0`)
    (evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy (posStar2 k) X)) = 4) ∧
    -- 5. Hyperplane uniqueness over all saturating positive-weight star graphs (codimension-1 facet!)
    (∀ D : (Fin (6 + k) → Bool) → Int, D (fun _ => false) = 0 →
      (∀ w : Fin (6 + k + 1) → Nat,
        evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
        evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0) →
      ∀ A, D A = D (primSub2 k) * physNetCoeff2 k A) :=
  ⟨fun edges hw bdy => family2_valid_rat k edges hw bdy,
   family2_superbalanced k,
   ⟨(family2_terms_pairwise_distinct k).1, (family2_terms_pairwise_distinct k).2, family2_primitive k⟩,
   family2_strict_pos_witness k,
   family2_hyperplane_unique k⟩

theorem family2_conically_indecomposable (k : Nat)
    (Q1 Q2 : (Fin (6 + k) → Bool) → Int)
    (hsum : ∀ A, physNetCoeff2 k A = Q1 A + Q2 A)
    (h01 : Q1 (fun _ => false) = 0) (h02 : Q2 (fun _ => false) = 0)
    (hnn1 : ∀ w : Fin (6 + k + 1) → Nat, 0 ≤ evalPhys Q1 (fun X => Int.ofNat (starEntropy w X)))
    (hnn2 : ∀ w : Fin (6 + k + 1) → Nat, 0 ≤ evalPhys Q2 (fun X => Int.ofNat (starEntropy w X))) :
    ∃ c1 c2 : Int, c1 + c2 = 1 ∧
      (∀ A, Q1 A = c1 * physNetCoeff2 k A) ∧ (∀ A, Q2 A = c2 * physNetCoeff2 k A) :=
  facet_conical_indecomposable (physNetCoeff2 k) (primSub2 k) (physNetCoeff2_primSub2 k)
    (fun D hD0 hsat => ⟨D (primSub2 k), family2_hyperplane_unique k D hD0 hsat⟩)
    Q1 Q2 hsum h01 h02 hnn1 hnn2

theorem family2_no_l1_split (k : Nat) {L1 K R1 L2 R2 : Nat}
    (wL1 : Fin L1 → Nat) (wC : Fin K → Nat) (wR1 : Fin R1 → Nat)
    (wL2 : Fin L2 → Nat) (wR2 : Fin R2 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (subL1 : Fin L1 → (Fin (6 + k + 1) → Bool))
    (subL2 : Fin L2 → (Fin (6 + k + 1) → Bool))
    (hsplit : FeedForwardSplit wL1 wC wR1 wL2 wR2 f1 f2 subL1 subL2)
    (hQ_eq : ∀ A, physNetCoeff2 k A = ffQTot wL1 wR1 wL2 wR2 f1 f2 subL1 subL2 A) :
    (∀ A, ffQ1 wL1 wC wR1 f1 subL1 A = 0) ∨
    (∀ A, ffQ2 wC wL2 wR2 f1 f2 subL1 subL2 A = 0) :=
  facet_no_l1_split (physNetCoeff2 k) (primSub2 k) (physNetCoeff2_primSub2 k)
    (posStar2 k) (by rw [family2_strict_pos_witness k]; decide)
    (fun D hD0 hsat => ⟨D (primSub2 k), family2_hyperplane_unique k D hD0 hsat⟩)
    wL1 wC wR1 wL2 wR2 f1 f2 subL1 subL2 hsplit hQ_eq

/-! ## 7. Bonus All-`k` Exact Tripartite Form of `k24_2ladder_G1` at Purifier `O` (`5 / 6 / 6 + ⌈k/2⌉` Terms!) -/

/-- Holographic non-negative conditional tripartite information
    `-I_3(X : Y : Z | W) = S(XYW) + S(XZW) + S(YZW) + S(W) - S(XW) - S(YW) - S(ZW) - S(XYZW)`. -/
def negTriInfo {P : Nat} (S : (Fin P → Bool) → Int) (X Y Z W : Fin P → Bool) : Int :=
  S (fun p => X p || Y p || W p) + S (fun p => X p || Z p || W p) +
  S (fun p => Y p || Z p || W p) + S W -
  S (fun p => X p || W p) - S (fun p => Y p || W p) -
  S (fun p => Z p || W p) - S (fun p => X p || Y p || Z p || W p)

/-- Exact all-`k` Tripartite Form at purifier `O` for `k24_2ladder_G1`:
    uses `5` (`k = 0`), `6` (`k = 1`), and `6 + ⌈k/2⌉` (`k ≥ 2`) non-negative integer `-I_3` terms!
    Holds identically for EVERY function `S : (Fin (6 + k + 1) → Bool) → Int` with `S ∅ = 0`. -/
theorem family2_tripartite_form (k : Nat) (S : (Fin (6 + k + 1) → Bool) → Int)
    (hS0 : S (fun _ => false) = 0) :
    let p0 (p : Fin (6 + k + 1)) : Bool := p.val == 0
    let p1 (p : Fin (6 + k + 1)) : Bool := p.val == 1
    let p2 (p : Fin (6 + k + 1)) : Bool := p.val == 2
    let p3 (p : Fin (6 + k + 1)) : Bool := p.val == 3
    let p4 (p : Fin (6 + k + 1)) : Bool := p.val == 4
    let p5 (p : Fin (6 + k + 1)) : Bool := p.val == 5
    let alad (p : Fin (6 + k + 1)) : Bool := isALadGe2 k 0 p
    let blad (p : Fin (6 + k + 1)) : Bool := isBLadLt2 k (bCount2 k) p
    let t1 := negTriInfo S p2 p3 (fun p => p5 p || alad p) (fun _ => false)
    let t2 := negTriInfo S (fun p => p0 p || isB2 k p) p3 p4 (fun p => p5 p || alad p)
    let t3 := negTriInfo S (fun p => p0 p || isB2 k p) (fun p => p2 p || p5 p) p4 alad
    let t4 := negTriInfo S p0 (isB2 k) p5 (fun p => p4 p || alad p)
    let t5 := negTriInfo S (isA2 k) (isB2 k) (fun p => p2 p || p3 p || p5 p) (fun _ => false)
    let tA := if 1 ≤ aCount2 k then
        negTriInfo S (fun p => p1 p || p4 p) (fun p => p2 p || p3 p || p5 p) alad (fun _ => false)
      else 0
    let tB := if 1 ≤ bCount2 k then
        negTriInfo S p5 alad blad (fun p => p1 p || p4 p)
      else 0
    let tStep := sumFinW (aCount2 k - 1) (fun j =>
        let t := j.val + 1
        let bt (p : Fin (6 + k + 1)) : Bool :=
          decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val)
        negTriInfo S (fun p => p2 p || p3 p) (isALadGe2 k t) bt (fun p => p4 p || p5 p || isBPre2 k j.val p))
    t1 + t2 + t3 + t4 + t5 + tA + tB + tStep = closedFormLHS2 k S - closedFormRHS2 k S := by
  intro p0 p1 p2 p3 p4 p5 alad blad t1 t2 t3 t4 t5 tA tB tStep
  have htele : ∀ (n : Nat) (f : Nat → Int),
      sumFinW n (fun j => f (j.val + 1) - f j.val) = f n - f 0 := by
    intro n f; induction n with
    | zero => simp [sumFinW]
    | succ m ih => simp only [sumFinW, Fin.val_last, Fin.val_castSucc, ih]; omega
  have hS_congr : ∀ {X Y : Fin (6 + k + 1) → Bool}, (∀ p, X p = Y p) → S X = S Y :=
    fun h => congrArg S (funext h)
  -- Express `t1 + t2 + t3 + t4 + t5` against the 10 baseL + 12 baseR terms:
  have hBase5 :
      t1 + t2 + t3 + t4 + t5 =
      (sumFinW 10 (fun i => Int.ofNat (w2BaseL i) * S (sub2BaseL k i)) -
       sumFinW 12 (fun j => Int.ofNat (w2BaseR j) * S (sub2BaseR k j))) -
      S (sub2BaseL k ⟨1, by decide⟩) + S (sub2BaseR k ⟨6, by decide⟩) + S (sub2BaseR k ⟨8, by decide⟩) +
      S alad - S (fun p => p2 p || p3 p || p5 p || alad p) +
      S (fun p => isB2 k p || p4 p || p5 p || alad p) -
      S (fun p => isB2 k p || p4 p || alad p) := by
    dsimp only [t1, t2, t3, t4, t5]; unfold negTriInfo
    have hLsum : ∀ f : Fin 10 → Int, sumFinW 10 (fun i => Int.ofNat (w2BaseL i) * f i) =
        f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ +
        2 * f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ + f ⟨9, by decide⟩ := fun f => by
      simp only [sumFinW]; change ((((((((((0 + 1 * f ⟨0, by decide⟩) + 1 * f ⟨1, by decide⟩) +
        1 * f ⟨2, by decide⟩) + 1 * f ⟨3, by decide⟩) + 1 * f ⟨4, by decide⟩) + 2 * f ⟨5, by decide⟩) +
        1 * f ⟨6, by decide⟩) + 1 * f ⟨7, by decide⟩) + 1 * f ⟨8, by decide⟩) + 1 * f ⟨9, by decide⟩) = _; omega
    have hRsum : ∀ f : Fin 12 → Int, sumFinW 12 (fun j => Int.ofNat (w2BaseR j) * f j) =
        2 * f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ +
        f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + 2 * f ⟨8, by decide⟩ + f ⟨9, by decide⟩ +
        f ⟨10, by decide⟩ + f ⟨11, by decide⟩ := fun f => by
      simp only [sumFinW]; change ((((((((((((0 + 2 * f ⟨0, by decide⟩) + 1 * f ⟨1, by decide⟩) +
        1 * f ⟨2, by decide⟩) + 1 * f ⟨3, by decide⟩) + 1 * f ⟨4, by decide⟩) + 1 * f ⟨5, by decide⟩) +
        1 * f ⟨6, by decide⟩) + 1 * f ⟨7, by decide⟩) + 2 * f ⟨8, by decide⟩) + 1 * f ⟨9, by decide⟩) +
        1 * f ⟨10, by decide⟩) + 1 * f ⟨11, by decide⟩) = _; omega
    rw [hLsum, hRsum]
    simp only [hS0]
    -- Pointwise Boolean subset equalities matching every single term!
    have eL0 : S (fun p => p0 p || p5 p || (p4 p || alad p)) = S (sub2BaseL k ⟨0, by decide⟩) :=
      hS_congr (fun p => by simp [p0, p4, p5, alad, sub2BaseL, isZRem2]; cases (p.val == 0) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> rfl)
    have eL2 : S (fun p => (p2 p || p5 p) || p4 p || alad p) = S (sub2BaseL k ⟨2, by decide⟩) :=
      hS_congr (fun p => by simp [p2, p4, p5, alad, sub2BaseL, isZRem2]; cases (p.val == 2) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> rfl)
    have eL3 : S (fun p => p3 p || p4 p || (p5 p || alad p)) = S (sub2BaseL k ⟨3, by decide⟩) :=
      hS_congr (fun p => by simp [p3, p4, p5, alad, sub2BaseL, isZRem2]; cases (p.val == 3) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> rfl)
    have eL4 : S (fun p => p2 p || p3 p || false) = S (sub2BaseL k ⟨4, by decide⟩) :=
      hS_congr (fun p => by simp [p2, p3, sub2BaseL])
    have eL5a : S (fun p => (p0 p || isB2 k p) || p4 p || alad p) = S (sub2BaseL k ⟨5, by decide⟩) :=
      hS_congr (fun p => by simp [p0, p4, alad, sub2BaseL, isA2]; cases (p.val == 0) <;> cases isB2 k p <;> cases (p.val == 4) <;> cases isALadGe2 k 0 p <;> rfl)
    have eL5b : S (fun p => p0 p || isB2 k p || (p4 p || alad p)) = S (sub2BaseL k ⟨5, by decide⟩) :=
      hS_congr (fun p => by simp [p0, p4, alad, sub2BaseL, isA2]; cases (p.val == 0) <;> cases isB2 k p <;> cases (p.val == 4) <;> cases isALadGe2 k 0 p <;> rfl)
    have eL6 : S (fun p => (p0 p || isB2 k p) || (p2 p || p5 p) || alad p) = S (sub2BaseL k ⟨6, by decide⟩) :=
      hS_congr (fun p => by simp [p0, p2, p5, alad, sub2BaseL, isA2]; cases (p.val == 0) <;> cases isB2 k p <;> cases (p.val == 2) <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> rfl)
    have eL7 : S (fun p => (p0 p || isB2 k p) || p3 p || (p5 p || alad p)) = S (sub2BaseL k ⟨7, by decide⟩) :=
      hS_congr (fun p => by simp [p0, p3, p5, alad, sub2BaseL, isA2]; cases (p.val == 0) <;> cases isB2 k p <;> cases (p.val == 3) <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> rfl)
    have eL8 : S (fun p => isA2 k p || (p2 p || p3 p || p5 p) || false) = S (sub2BaseL k ⟨8, by decide⟩) :=
      hS_congr (fun p => by simp [p2, p3, p5, sub2BaseL]; cases isA2 k p <;> cases (p.val == 2) <;> cases (p.val == 3) <;> cases (p.val == 5) <;> rfl)
    have eL9 : S (fun p => isB2 k p || (p2 p || p3 p || p5 p) || false) = S (sub2BaseL k ⟨9, by decide⟩) :=
      hS_congr (fun p => by simp [p2, p3, p5, sub2BaseL]; cases isB2 k p <;> cases (p.val == 2) <;> cases (p.val == 3) <;> cases (p.val == 5) <;> rfl)
    have eR0a : S (fun p => p4 p || (p5 p || alad p)) = S (sub2BaseR k ⟨0, by decide⟩) :=
      hS_congr (fun p => by simp [p4, p5, alad, sub2BaseR, isZRem2]; cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> rfl)
    have eR0b : S (fun p => p5 p || (p4 p || alad p)) = S (sub2BaseR k ⟨0, by decide⟩) :=
      hS_congr (fun p => by simp [p4, p5, alad, sub2BaseR, isZRem2]; cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> rfl)
    have eR1 : S (fun p => isA2 k p || false) = S (sub2BaseR k ⟨1, by decide⟩) := hS_congr (fun p => by simp [sub2BaseR])
    have eR2 : S (fun p => isB2 k p || false) = S (sub2BaseR k ⟨2, by decide⟩) := hS_congr (fun p => by simp [sub2BaseR])
    have eR3 : S (fun p => p2 p || false) = S (sub2BaseR k ⟨3, by decide⟩) := hS_congr (fun p => by simp [p2, sub2BaseR])
    have eR4 : S (fun p => p3 p || false) = S (sub2BaseR k ⟨4, by decide⟩) := hS_congr (fun p => by simp [p3, sub2BaseR])
    have eR5 : S (fun p => p0 p || (p4 p || alad p)) = S (sub2BaseR k ⟨5, by decide⟩) :=
      hS_congr (fun p => by simp [p0, p4, alad, sub2BaseR, isA2]; cases (p.val == 0) <;> cases (p.val == 4) <;> cases isALadGe2 k 0 p <;> rfl)
    have eR7 : S (fun p => (p0 p || isB2 k p) || (p5 p || alad p)) = S (sub2BaseR k ⟨7, by decide⟩) :=
      hS_congr (fun p => by simp [p0, p5, alad, sub2BaseR, isA2]; cases (p.val == 0) <;> cases isB2 k p <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> rfl)
    have eR8 : S (fun p => (p2 p || p3 p || p5 p) || false) = S (sub2BaseR k ⟨8, by decide⟩) := hS_congr (fun p => by simp [p2, p3, p5, sub2BaseR])
    have eR9 : S (fun p => isA2 k p || isB2 k p || (p2 p || p3 p || p5 p) || false) = S (sub2BaseR k ⟨9, by decide⟩) :=
      hS_congr (fun p => by simp [p2, p3, p5, sub2BaseR]; cases isA2 k p <;> cases isB2 k p <;> cases (p.val == 2) <;> cases (p.val == 3) <;> cases (p.val == 5) <;> rfl)
    have eR10 : S (fun p => (p0 p || isB2 k p) || (p2 p || p5 p) || p4 p || alad p) = S (sub2BaseR k ⟨10, by decide⟩) :=
      hS_congr (fun p => by simp [p0, p2, p4, p5, alad, sub2BaseR, isA2]; cases (p.val == 0) <;> cases isB2 k p <;> cases (p.val == 2) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> rfl)
    have eR11 : S (fun p => (p0 p || isB2 k p) || p3 p || p4 p || (p5 p || alad p)) = S (sub2BaseR k ⟨11, by decide⟩) :=
      hS_congr (fun p => by simp [p0, p3, p4, p5, alad, sub2BaseR, isA2]; cases (p.val == 0) <;> cases isB2 k p <;> cases (p.val == 3) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> rfl)
    have c1 : S (fun p => p2 p || (p5 p || alad p) || false) = S (fun p => (p2 p || p5 p) || alad p) :=
      hS_congr (fun p => by simp; cases p2 p <;> cases p5 p <;> cases alad p <;> rfl)
    have c2 : S (fun p => p3 p || (p5 p || alad p) || false) = S (fun p => p3 p || (p5 p || alad p)) :=
      hS_congr (fun p => by simp)
    have c3 : S (fun p => (p5 p || alad p) || false) = S (fun p => p5 p || alad p) := hS_congr (fun p => by simp)
    have c4' : S (fun p => (p0 p || isB2 k p) || p4 p || (p5 p || alad p)) = S (fun p => p0 p || isB2 k p || p5 p || (p4 p || alad p)) :=
      hS_congr (fun p => by cases p0 p <;> cases isB2 k p <;> cases p4 p <;> cases p5 p <;> cases alad p <;> rfl)
    have c5 : S (fun p => (p0 p || isB2 k p) || alad p) = S (fun p => isA2 k p || isB2 k p || false) :=
      hS_congr (fun p => by simp [p0, alad, isA2]; cases (p.val == 0) <;> cases isB2 k p <;> cases isALadGe2 k 0 p <;> rfl)
    have c6 : S (fun p => p2 p || p3 p || (p5 p || alad p) || false) = S (fun p => p2 p || p3 p || p5 p || alad p) :=
      hS_congr (fun p => by simp; cases p2 p <;> cases p3 p <;> cases p5 p <;> cases alad p <;> rfl)
    have c7 : S (fun p => isB2 k p || p5 p || (p4 p || alad p)) = S (fun p => isB2 k p || p4 p || p5 p || alad p) :=
      hS_congr (fun p => by cases isB2 k p <;> cases p4 p <;> cases p5 p <;> cases alad p <;> rfl)
    have c8 : S (fun p => isB2 k p || (p4 p || alad p)) = S (fun p => isB2 k p || p4 p || alad p) :=
      hS_congr (fun p => by cases isB2 k p <;> cases p4 p <;> cases alad p <;> rfl)
    rw [eL0, eL2, eL3, eL4, eL5a, eL5b, eL6, eL7, eL8, eL9,
        eR0a, eR0b, eR1, eR2, eR3, eR4, eR5, eR7, eR8, eR9, eR10, eR11,
        c1, c2, c3, c4', c5, c6, c7, c8]
    omega
  -- Rewrite the goal RHS using `evalWeightedTerms_listOfFin`:
  unfold closedFormLHS2 closedFormRHS2 termsL2 termsR2
  simp only [evalWeightedTerms_append, evalWeightedTerms_listOfFin, nsmulW_int_eq, nsmulW_one]
  rw [hBase5]
  -- Case split on `k = 0`, `k = 1`, `k ≥ 2`:
  by_cases hk0 : k = 0
  · subst hk0
    have ha0 : aCount2 0 = 0 := rfl
    have hb0 : bCount2 0 = 0 := rfl
    have halad0 : alad = fun _ => false := by funext p; dsimp only [alad]; unfold isALadGe2; simp; omega
    have hB0 : isB2 0 = p1 := by funext p; unfold isB2 isBLadLt2 bCount2; simp [p1]
    have h1 : S (fun p => p2 p || p3 p || p5 p || alad p) = S (sub2BaseR 0 ⟨8, by decide⟩) := by
      rw [halad0]; exact hS_congr (fun p => by simp [p2, p3, p5, sub2BaseR])
    have h2 : S (fun p => isB2 0 p || p4 p || p5 p || alad p) = S (sub2BaseL 0 ⟨1, by decide⟩) := by
      rw [halad0, hB0]; exact hS_congr (fun p => by
        have hnoA : isALadGe2 0 0 p = false := by unfold isALadGe2; simp; omega
        simp [p1, p4, p5, sub2BaseL, isZRem2, hnoA]
        cases (p.val == 1) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> rfl)
    have h3 : S (fun p => isB2 0 p || p4 p || alad p) = S (sub2BaseR 0 ⟨6, by decide⟩) := by
      rw [halad0, hB0]; exact hS_congr (fun p => by simp [p1, p4, sub2BaseR, isB2, isBLadLt2, bCount2])
    have hsumA0 : ∀ g : Fin (aCount2 0) → Int, sumFinW (aCount2 0) g = 0 := fun _ => rfl
    have hsumB0 : ∀ g : Fin (bCount2 0) → Int, sumFinW (bCount2 0) g = 0 := fun _ => rfl
    have hsumS0 : ∀ g : Fin (aCount2 0 - 1) → Int, sumFinW (aCount2 0 - 1) g = 0 := fun _ => rfl
    dsimp only [tA, tB, tStep]
    rw [hsumA0, hsumA0, hsumB0, hsumB0, hsumS0, h1, h2, h3, halad0, hS0]
    simp only [ha0, hb0]; omega
  · by_cases hk1 : k = 1
    · subst hk1
      have ha1 : aCount2 1 = 1 := rfl
      have hb1 : bCount2 1 = 0 := rfl
      have hB1 : isB2 1 = p1 := by funext p; unfold isB2 isBLadLt2 bCount2; simp [p1]
      have hsumA1 : ∀ g : Fin (aCount2 1) → Int, sumFinW (aCount2 1) g = g ⟨0, by decide⟩ := fun g => by
        change 0 + g ⟨0, by decide⟩ = _; omega
      have hsumB1 : ∀ g : Fin (bCount2 1) → Int, sumFinW (bCount2 1) g = 0 := fun _ => rfl
      have hsumS1 : ∀ g : Fin (aCount2 1 - 1) → Int, sumFinW (aCount2 1 - 1) g = 0 := fun _ => rfl
      dsimp only [tA, tB, tStep]
      rw [hsumA1, hsumA1, hsumB1, hsumB1, hsumS1]
      simp only [ha1, hb1, Nat.le_refl, ↓reduceIte]
      unfold negTriInfo; rw [hS0]
      have hAL0 : S (fun p => (p1 p || p4 p) || (p2 p || p3 p || p5 p) || false) = S (sub2StepAL 1 ⟨0, by decide⟩) :=
        hS_congr (fun p => by
          simp [p1, p2, p3, p4, p5, sub2StepAL, isZRem2, isBPre2, isALadGe2, isBLadLt2]
          by_cases h6 : p.val < 6
          · rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢; match pv with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | m + 6 => omega
          · have : p.val = 6 ∨ p.val = 7 := by omega
            rcases this with h | h <;> simp [h])
      have hAR0 : S (fun p => (p1 p || p4 p) || (p2 p || p3 p || p5 p) || alad p || false) = S (sub2StepAR 1 ⟨0, by decide⟩) :=
        hS_congr (fun p => by
          simp [p1, p2, p3, p4, p5, alad, sub2StepAR, isZRem2, isBPre2, isBLadLt2]
          cases (p.val == 1) <;> cases (p.val == 2) <;> cases (p.val == 3) <;> cases (p.val == 4) <;> cases (p.val == 5) <;>
            cases isALadGe2 1 0 p <;> rfl)
      have h14 : S (fun p => (p1 p || p4 p) || false) = S (sub2BaseR 1 ⟨6, by decide⟩) :=
        hS_congr (fun p => by simp [p1, p4, sub2BaseR, hB1])
      have h235 : S (fun p => (p2 p || p3 p || p5 p) || false) = S (sub2BaseR 1 ⟨8, by decide⟩) :=
        hS_congr (fun p => by simp [p2, p3, p5, sub2BaseR])
      have h1Z0 : S (fun p => isB2 1 p || p4 p || p5 p || alad p) = S (sub2BaseL 1 ⟨1, by decide⟩) := by
        rw [hB1]; exact hS_congr (fun p => by simp [p1, p4, p5, alad, sub2BaseL, isZRem2]; cases (p.val == 1) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 1 0 p <;> rfl)
      have h14a : S (fun p => (p1 p || p4 p) || alad p || false) = S (fun p => isB2 1 p || p4 p || alad p) := by
        rw [hB1]; exact hS_congr (fun p => by simp)
      have h235a : S (fun p => (p2 p || p3 p || p5 p) || alad p || false) = S (fun p => p2 p || p3 p || p5 p || alad p) :=
        hS_congr (fun p => by simp)
      have hal : S (fun p => alad p || false) = S alad := hS_congr (fun p => by simp)
      rw [hAL0, hAR0, h14, h235, h1Z0, h14a, h235a, hal]
      omega
    · -- General case `k ≥ 2` (`1 ≤ aCount2 k` and `1 ≤ bCount2 k`)!
      have ha1 : 1 ≤ aCount2 k := by unfold aCount2; omega
      have hb1 : 1 ≤ bCount2 k := by unfold bCount2; omega
      dsimp only [tA, tB, tStep]; simp only [ha1, hb1, ↓reduceIte]
      -- Define the two telescoping sequences `F34(j) = S(45 B_pre(j) 23)` and `F56(j) = S(45 B_pre(j))`:
      let F34 (j : Nat) : Int := S (fun p => p4 p || p5 p || isBPre2 k j p || p2 p || p3 p)
      let F56 (j : Nat) : Int := S (fun p => p4 p || p5 p || isBPre2 k j p)
      -- Show every summand `j : Fin (aCount2 k - 1)` of `tStep` equals:
      --   `S(stepAL j) - S(stepAR (j+1)) + S(stepBL j) - S(stepBR j) + (F34 (j+1) - F34 j) - (F56 (j+1) - F56 j)`!
      have hStepTerm : ∀ j : Fin (aCount2 k - 1),
          (let t := j.val + 1
           let bt (p : Fin (6 + k + 1)) : Bool :=
             decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val)
           negTriInfo S (fun p => p2 p || p3 p) (isALadGe2 k t) bt (fun p => p4 p || p5 p || isBPre2 k j.val p)) =
          (S (sub2StepAL k ⟨j.val, by omega⟩) - S (sub2StepAR k ⟨j.val + 1, by omega⟩)) +
          (S (sub2StepBL k ⟨j.val, by unfold aCount2 bCount2 at *; omega⟩) - S (sub2StepBR k ⟨j.val, by unfold aCount2 bCount2 at *; omega⟩)) +
          (F34 (j.val + 1) - F34 j.val) - (F56 (j.val + 1) - F56 j.val) := by
        intro j; dsimp only [F34, F56]; unfold negTriInfo
        have hBp_succ : ∀ p, (decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val) || isBPre2 k j.val p) =
            isBPre2 k (j.val + 1) p := by
          intro p; unfold isBPre2 isBLadLt2
          by_cases h1 : 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1
          · by_cases hlt : (p.val - 6) / 2 < j.val
            · have hlt1 : (p.val - 6) / 2 < j.val + 1 := by omega
              simp [h1, hlt, hlt1]
            · by_cases heq : (p.val - 6) / 2 = j.val
              · have hlt1 : (p.val - 6) / 2 < j.val + 1 := by omega
                simp [h1, heq]
              · have hnl1 : ¬ ((p.val - 6) / 2 < j.val + 1) := by omega
                simp [h1, hlt, heq, hnl1]
          · have h1' : ¬ (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val) :=
              fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
            have h2' : ¬ (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 < j.val) :=
              fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
            have h3' : ¬ (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 < j.val + 1) :=
              fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
            simp [h1', h2', h3']
        have s1 : S (fun p => (p2 p || p3 p) || isALadGe2 k (j.val + 1) p || (p4 p || p5 p || isBPre2 k j.val p)) =
            S (sub2StepAL k ⟨j.val, by omega⟩) :=
          hS_congr (fun p => by simp [p2, p3, p4, p5, sub2StepAL, isZRem2]; cases (p.val == 2) <;> cases (p.val == 3) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k (j.val + 1) p <;> cases isBPre2 k j.val p <;> rfl)
        have s2 : S (fun p => (p2 p || p3 p) || decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val) || (p4 p || p5 p || isBPre2 k j.val p)) =
            S (fun p => p4 p || p5 p || isBPre2 k (j.val + 1) p || p2 p || p3 p) :=
          hS_congr (fun p => by rw [← hBp_succ p]; cases p2 p <;> cases p3 p <;> cases p4 p <;> cases p5 p <;> cases decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val) <;> cases isBPre2 k j.val p <;> rfl)
        have s3 : S (fun p => isALadGe2 k (j.val + 1) p || decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val) || (p4 p || p5 p || isBPre2 k j.val p)) =
            S (sub2StepBL k ⟨j.val, by unfold aCount2 bCount2 at *; omega⟩) :=
          hS_congr (fun p => by simp only [p4, p5, sub2StepBL, isZRem2, ← hBp_succ p]; cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k (j.val + 1) p <;> cases decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val) <;> cases isBPre2 k j.val p <;> rfl)
        have s4 : S (fun p => (p2 p || p3 p) || (p4 p || p5 p || isBPre2 k j.val p)) =
            S (fun p => p4 p || p5 p || isBPre2 k j.val p || p2 p || p3 p) :=
          hS_congr (fun p => by cases p2 p <;> cases p3 p <;> cases p4 p <;> cases p5 p <;> cases isBPre2 k j.val p <;> rfl)
        have s5 : S (fun p => isALadGe2 k (j.val + 1) p || (p4 p || p5 p || isBPre2 k j.val p)) =
            S (sub2StepBR k ⟨j.val, by unfold aCount2 bCount2 at *; omega⟩) :=
          hS_congr (fun p => by simp [p4, p5, sub2StepBR, isZRem2]; cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k (j.val + 1) p <;> cases isBPre2 k j.val p <;> rfl)
        have s6 : S (fun p => decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val) || (p4 p || p5 p || isBPre2 k j.val p)) =
            S (fun p => p4 p || p5 p || isBPre2 k (j.val + 1) p) :=
          hS_congr (fun p => by rw [← hBp_succ p]; cases p4 p <;> cases p5 p <;> cases decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val) <;> cases isBPre2 k j.val p <;> rfl)
        have s7 : S (fun p => (p2 p || p3 p) || isALadGe2 k (j.val + 1) p || decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val) || (p4 p || p5 p || isBPre2 k j.val p)) =
            S (sub2StepAR k ⟨j.val + 1, by omega⟩) :=
          hS_congr (fun p => by simp only [p2, p3, p4, p5, sub2StepAR, isZRem2, ← hBp_succ p]; cases (p.val == 2) <;> cases (p.val == 3) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k (j.val + 1) p <;> cases decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val) <;> cases isBPre2 k j.val p <;> rfl)
        rw [s1, s2, s3, s4, s5, s6, s7]; omega
      -- Sum `hStepTerm` and apply `htele`!
      have sumFinW_sub_int : ∀ (m : Nat) (g1 g2 : Fin m → Int),
          sumFinW m (fun i => g1 i - g2 i) = sumFinW m g1 - sumFinW m g2 := by
        intro m g1 g2; induction m with | zero => rfl | succ n ih => simp only [sumFinW, ih (fun i => g1 i.castSucc) (fun i => g2 i.castSucc)]; omega
      have hStepSum :
          sumFinW (aCount2 k - 1) (fun j =>
            let t := j.val + 1
            let bt (p : Fin (6 + k + 1)) : Bool :=
              decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = j.val)
            negTriInfo S (fun p => p2 p || p3 p) (isALadGe2 k t) bt (fun p => p4 p || p5 p || isBPre2 k j.val p)) =
          sumFinW (aCount2 k - 1) (fun j => S (sub2StepAL k ⟨j.val, by omega⟩)) -
          sumFinW (aCount2 k - 1) (fun j => S (sub2StepAR k ⟨j.val + 1, by omega⟩)) +
          sumFinW (aCount2 k - 1) (fun j => S (sub2StepBL k ⟨j.val, by unfold aCount2 bCount2 at *; omega⟩)) -
          sumFinW (aCount2 k - 1) (fun j => S (sub2StepBR k ⟨j.val, by unfold aCount2 bCount2 at *; omega⟩)) +
          (F34 (aCount2 k - 1) - F34 0) - (F56 (aCount2 k - 1) - F56 0) := by
        rw [sumFinW_congr _ _ _ hStepTerm, sumFinW_sub_int, sumFinW_add, sumFinW_add,
            sumFinW_sub_int, sumFinW_sub_int, htele, htele]
        omega
      rw [hStepSum]
      -- Evaluate `tA + tB`:
      have htAB :
          negTriInfo S (fun p => p1 p || p4 p) (fun p => p2 p || p3 p || p5 p) alad (fun _ => false) +
          negTriInfo S p5 alad blad (fun p => p1 p || p4 p) =
          F34 0 - S (sub2StepAR k ⟨0, by omega⟩) + F56 (bCount2 k) - F56 0 +
          S (sub2BaseL k ⟨1, by decide⟩) - S (sub2BaseR k ⟨6, by decide⟩) - S (sub2BaseR k ⟨8, by decide⟩) -
          S alad + S (fun p => p2 p || p3 p || p5 p || alad p) -
          S (fun p => isB2 k p || p4 p || p5 p || alad p) +
          S (fun p => isB2 k p || p4 p || alad p) := by
        unfold negTriInfo; rw [hS0]
        dsimp only [F34, F56]
        have e1 : S (fun p => (p1 p || p4 p) || (p2 p || p3 p || p5 p) || false) =
            S (fun p => p4 p || p5 p || isBPre2 k 0 p || p2 p || p3 p) :=
          hS_congr (fun p => by simp [p1, p2, p3, p4, p5, isBPre2, isBLadLt2]; cases (p.val == 1) <;> cases (p.val == 2) <;> cases (p.val == 3) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> rfl)
        have e2 : S (fun p => (p1 p || p4 p) || alad p || false) = S (fun p => alad p || (p1 p || p4 p)) :=
          hS_congr (fun p => by simp; cases p1 p <;> cases p4 p <;> cases alad p <;> rfl)
        have e3 : S (fun p => (p2 p || p3 p || p5 p) || alad p || false) = S (fun p => p2 p || p3 p || p5 p || alad p) :=
          hS_congr (fun p => by simp)
        have e4 : S (fun p => (p1 p || p4 p) || false) = S (fun p => p1 p || p4 p) := hS_congr (fun p => by simp)
        have e5 : S (fun p => (p2 p || p3 p || p5 p) || false) = S (sub2BaseR k ⟨8, by decide⟩) :=
          hS_congr (fun p => by simp [p2, p3, p5, sub2BaseR])
        have e6 : S (fun p => alad p || false) = S alad := hS_congr (fun p => by simp)
        have e7 : S (fun p => (p1 p || p4 p) || (p2 p || p3 p || p5 p) || alad p || false) = S (sub2StepAR k ⟨0, by omega⟩) :=
          hS_congr (fun p => by simp [p1, p2, p3, p4, p5, alad, sub2StepAR, isZRem2, isBPre2, isBLadLt2]; cases (p.val == 1) <;> cases (p.val == 2) <;> cases (p.val == 3) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> rfl)
        have e8 : S (fun p => p5 p || alad p || (p1 p || p4 p)) = S (sub2BaseL k ⟨1, by decide⟩) :=
          hS_congr (fun p => by simp [p1, p4, p5, alad, sub2BaseL, isZRem2]; cases (p.val == 1) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> rfl)
        have e9 : S (fun p => p5 p || blad p || (p1 p || p4 p)) = S (fun p => p4 p || p5 p || isBPre2 k (bCount2 k) p) :=
          hS_congr (fun p => by simp [p1, p4, p5, blad, isBPre2]; cases (p.val == 1) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases isBLadLt2 k (bCount2 k) p <;> rfl)
        have e10 : S (fun p => alad p || blad p || (p1 p || p4 p)) = S (fun p => isB2 k p || p4 p || alad p) :=
          hS_congr (fun p => by simp [p1, p4, alad, blad, isB2]; cases (p.val == 1) <;> cases (p.val == 4) <;> cases isALadGe2 k 0 p <;> cases isBLadLt2 k (bCount2 k) p <;> rfl)
        have e11 : S (fun p => p5 p || (p1 p || p4 p)) = S (fun p => p4 p || p5 p || isBPre2 k 0 p) :=
          hS_congr (fun p => by simp [p1, p4, p5, isBPre2, isBLadLt2]; cases (p.val == 1) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> rfl)
        have e12 : S (fun p => blad p || (p1 p || p4 p)) = S (sub2BaseR k ⟨6, by decide⟩) :=
          hS_congr (fun p => by simp [p1, p4, blad, sub2BaseR, isB2]; cases (p.val == 1) <;> cases (p.val == 4) <;> cases isBLadLt2 k (bCount2 k) p <;> rfl)
        have e13 : S (fun p => p5 p || alad p || blad p || (p1 p || p4 p)) = S (fun p => isB2 k p || p4 p || p5 p || alad p) :=
          hS_congr (fun p => by simp [p1, p4, p5, alad, blad, isB2]; cases (p.val == 1) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases isALadGe2 k 0 p <;> cases isBLadLt2 k (bCount2 k) p <;> rfl)
        rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]; omega
      -- Split `sumFinW (aCount2 k)` on LHS (`AL`) at last term `a - 1` and on RHS (`AR`) at first term `0`!
      have hcast_eq : ∀ {m n : Nat} (h : m = n) (g : Nat → Int),
          sumFinW m (fun j => g j.val) = sumFinW n (fun j => g j.val) := by
        intro m n h g; subst h; rfl
      have hcast_last : ∀ {m n : Nat} (h : m = n + 1) (g : Nat → Int),
          sumFinW m (fun j => g j.val) = sumFinW n (fun j => g j.val) + g n := by
        intro m n h g; subst h; rfl
      have hshift_nat : ∀ (n : Nat) (g : Nat → Int),
          sumFinW (n + 1) (fun j => g j.val) = g 0 + sumFinW n (fun j => g (j.val + 1)) := by
        intro n; induction n with
        | zero => intro g; simp [sumFinW]
        | succ m ih =>
          intro g
          change sumFinW (m + 1) (fun j => g j.val) + g (m + 1) =
            g 0 + (sumFinW m (fun j => g (j.val + 1)) + g (m + 1))
          rw [ih g]; omega
      have hcast_first : ∀ {m n : Nat} (h : m = n + 1) (g : Nat → Int),
          sumFinW m (fun j => g j.val) = g 0 + sumFinW n (fun j => g (j.val + 1)) := by
        intro m n h g; subst h; exact hshift_nat n g
      have hAL_split : sumFinW (aCount2 k) (fun t => S (sub2StepAL k t)) =
          sumFinW (aCount2 k - 1) (fun j => S (sub2StepAL k ⟨j.val, by omega⟩)) + F34 (aCount2 k - 1) := by
        let gAL (t : Nat) : Int := S (fun p => isZRem2 k (t + 1) p || isBPre2 k t p || (p.val == 2) || (p.val == 3))
        have hlast : gAL (aCount2 k - 1) = F34 (aCount2 k - 1) := by
          dsimp only [gAL, F34]; apply hS_congr; intro p
          have hnoA : isALadGe2 k (aCount2 k - 1 + 1) p = false := by
            unfold isALadGe2 aCount2; simp; omega
          simp [isZRem2, hnoA, p2, p3, p4, p5]
        have h1 : sumFinW (aCount2 k) (fun t => S (sub2StepAL k t)) = sumFinW (aCount2 k) (fun t => gAL t.val) := rfl
        have h2 : sumFinW (aCount2 k - 1) (fun j => S (sub2StepAL k ⟨j.val, by omega⟩)) = sumFinW (aCount2 k - 1) (fun j => gAL j.val) := rfl
        rw [h1, h2, hcast_last (show aCount2 k = (aCount2 k - 1) + 1 by omega) gAL, hlast]
      have hAR_split : sumFinW (aCount2 k) (fun t => S (sub2StepAR k t)) =
          S (sub2StepAR k ⟨0, by omega⟩) + sumFinW (aCount2 k - 1) (fun j => S (sub2StepAR k ⟨j.val + 1, by omega⟩)) := by
        let gAR (t : Nat) : Int := S (fun p => isZRem2 k t p || isBPre2 k t p || (p.val == 2) || (p.val == 3))
        exact hcast_first (show aCount2 k = (aCount2 k - 1) + 1 by omega) gAR
      -- Compare `bCount2 k` vs `aCount2 k - 1`: either `b = a - 1` (odd `k`) or `b = a` (even `k`)!
      have hba_cases : bCount2 k = aCount2 k - 1 ∨ bCount2 k = (aCount2 k - 1) + 1 := by
        unfold aCount2 bCount2; omega
      let gBL (t : Nat) : Int := S (fun p => isZRem2 k (t + 1) p || isBPre2 k (t + 1) p)
      let gBR (t : Nat) : Int := S (fun p => isZRem2 k (t + 1) p || isBPre2 k t p)
      rcases hba_cases with hba | hba
      · have hBL_eq : sumFinW (bCount2 k) (fun t => S (sub2StepBL k t)) =
            sumFinW (aCount2 k - 1) (fun j => S (sub2StepBL k ⟨j.val, by unfold aCount2 bCount2 at *; omega⟩)) :=
          hcast_eq hba gBL
        have hBR_eq : sumFinW (bCount2 k) (fun t => S (sub2StepBR k t)) =
            sumFinW (aCount2 k - 1) (fun j => S (sub2StepBR k ⟨j.val, by unfold aCount2 bCount2 at *; omega⟩)) :=
          hcast_eq hba gBR
        rw [hAL_split, hAR_split, hBL_eq, hBR_eq]
        have ht := htAB; rw [hba] at ht; omega
      · have hBL_split : sumFinW (bCount2 k) (fun t => S (sub2StepBL k t)) =
            sumFinW (aCount2 k - 1) (fun j => S (sub2StepBL k ⟨j.val, by unfold aCount2 bCount2 at *; omega⟩)) + F56 (bCount2 k) := by
          have hlast : gBL (aCount2 k - 1) = F56 (bCount2 k) := by
            dsimp only [gBL, F56]; apply hS_congr; intro p
            have hnoA : isALadGe2 k (aCount2 k - 1 + 1) p = false := by
              unfold isALadGe2 aCount2; simp; omega
            have heqB : aCount2 k - 1 + 1 = bCount2 k := by omega
            unfold isZRem2; rw [hnoA, heqB]; simp [p4, p5]
          have h1 : sumFinW (bCount2 k) (fun t => S (sub2StepBL k t)) = sumFinW (bCount2 k) (fun t => gBL t.val) := rfl
          have h2 : sumFinW (aCount2 k - 1) (fun j => S (sub2StepBL k ⟨j.val, by unfold aCount2 bCount2 at *; omega⟩)) = sumFinW (aCount2 k - 1) (fun j => gBL j.val) := rfl
          rw [h1, h2, hcast_last hba gBL, hlast]
        have hBR_split : sumFinW (bCount2 k) (fun t => S (sub2StepBR k t)) =
            sumFinW (aCount2 k - 1) (fun j => S (sub2StepBR k ⟨j.val, by unfold aCount2 bCount2 at *; omega⟩)) + F56 (aCount2 k - 1) := by
          have hlast : gBR (aCount2 k - 1) = F56 (aCount2 k - 1) := by
            dsimp only [gBR, F56]; apply hS_congr; intro p
            have hnoA : isALadGe2 k (aCount2 k - 1 + 1) p = false := by
              unfold isALadGe2 aCount2; simp; omega
            simp [isZRem2, hnoA, p4, p5]
          have h1 : sumFinW (bCount2 k) (fun t => S (sub2StepBR k t)) = sumFinW (bCount2 k) (fun t => gBR t.val) := rfl
          have h2 : sumFinW (aCount2 k - 1) (fun j => S (sub2StepBR k ⟨j.val, by unfold aCount2 bCount2 at *; omega⟩)) = sumFinW (aCount2 k - 1) (fun j => gBR j.val) := rfl
          rw [h1, h2, hcast_last hba gBR, hlast]
        rw [hAL_split, hAR_split, hBL_split, hBR_split]
        have := htAB; omega

end HECK24

end

end Papers.hec_ladder_facets
