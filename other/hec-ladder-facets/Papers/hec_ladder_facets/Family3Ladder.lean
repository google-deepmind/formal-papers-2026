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

public import Papers.hec_ladder_facets.Family3Ladder6

/-!
# Family3Ladder

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

private theorem family3_bridge_fb (k : Nat) (M M' : Fin (6 + k + 1) → Bool)
    (bmask' m lcode abits hIdx : Nat)
    (hMLad_card : cardBool (fun p => M p && (partyRole3 k p == ⟨6, by decide⟩ || partyRole3 k p == ⟨7, by decide⟩ || partyRole3 k p == ⟨8, by decide⟩)) = m)
    (hdigit_eq : ∀ i : Fin (cardBool (fun p => M p && (partyRole3 k p == ⟨6, by decide⟩ || partyRole3 k p == ⟨7, by decide⟩ || partyRole3 k p == ⟨8, by decide⟩))),
      digit3 lcode i.val =
        let r := (partyRole3 k (sortedTupleOfPred (fun p => M p && (partyRole3 k p == ⟨6, by decide⟩ || partyRole3 k p == ⟨7, by decide⟩ || partyRole3 k p == ⟨8, by decide⟩)) i)).val
        if r == 6 then 0 else if r == 7 then 1 else 2)
    (habits_bit : ∀ i : Fin (cardBool (fun p => M p && (partyRole3 k p == ⟨6, by decide⟩ || partyRole3 k p == ⟨7, by decide⟩ || partyRole3 k p == ⟨8, by decide⟩))),
      abits.testBit i.val = adjBC3 (sortedTupleOfPred (fun p => M p && (partyRole3 k p == ⟨6, by decide⟩ || partyRole3 k p == ⟨7, by decide⟩ || partyRole3 k p == ⟨8, by decide⟩))) i)
    (hb'_bit : ∀ q : Fin 7, bmask'.testBit q.val = M' (liftBaseParty k q))
    (hM'_lad : ∀ p : Fin (6 + k + 1), 6 ≤ p.val → p.val < 6 + k → M' p = M p)
    (hnoSep :
      let bPre' := sumFin 6 (fun q => if bmask'.testBit q.val then 1 else 0)
      fbNoSep3 (fbRoleVec3 bmask' m lcode) bPre' m lcode abits hIdx = true) :
    ∃ h : Fin (6 + k + 1), M' h = true ∧
      (∀ e ∈ termsL3 k ++ termsR3 k, isSeparating M' h e.2 = false) ∧
      ((hh : hIdx < cardBool M') → h = sortedTupleOfPred M' ⟨hIdx, hh⟩) := by
  let MLad : Fin (6 + k + 1) → Bool := fun p =>
    M p && (partyRole3 k p == ⟨6, by decide⟩ || partyRole3 k p == ⟨7, by decide⟩ || partyRole3 k p == ⟨8, by decide⟩)
  have hMLad_card' : cardBool MLad = m := hMLad_card
  have hdigit_eq' : ∀ i : Fin (cardBool MLad),
      digit3 lcode i.val =
        let r := (partyRole3 k (sortedTupleOfPred MLad i)).val
        if r == 6 then 0 else if r == 7 then 1 else 2 := hdigit_eq
  have habits_bit' : ∀ i : Fin (cardBool MLad),
      abits.testBit i.val = adjBC3 (sortedTupleOfPred MLad) i := habits_bit
  let bPre' := sumFin 6 (fun q => if bmask'.testBit q.val then 1 else 0)
  have hBaseL_role : ∀ (i : Fin 10) (p : Fin (6 + k + 1)), sub3BaseL k i p = baseRole3L i (partyRole3 k p) := sub3BaseL_eq_baseRole3L k
  have hBaseR_role : ∀ (j : Fin 12) (p : Fin (6 + k + 1)), sub3BaseR k j p = baseRole3R j (partyRole3 k p) := sub3BaseR_eq_baseRole3R k
  let base05List : List (Fin (6 + k + 1)) :=
    (listOfFin 6 (fun q => (q, bmask'.testBit q.val))).filterMap (fun e => if e.2 then some ⟨e.1.val, by omega⟩ else none)
  let ladList : List (Fin (6 + k + 1)) := listOfFin (cardBool MLad) (fun i => sortedTupleOfPred MLad i)
  let oList : List (Fin (6 + k + 1)) := if bmask'.testBit 6 then [Fin.last (6 + k)] else []
  let ptsList' := base05List ++ ladList ++ oList
  have hbase05_len : base05List.length = bPre' := by
    have hgen : ∀ {α : Type} (n : Nat) (g : Fin n → α) (f : Fin n → Bool),
        ((listOfFin n (fun q => (g q, f q))).filterMap (fun e => if e.2 then some e.1 else none)).length =
        sumFin n (fun q => if f q then 1 else 0) := by
      intro α n; induction n with | zero => intro _ _; rfl | succ n' ihn =>
        intro g f; simp only [listOfFin, List.filterMap_append, List.length_append, List.filterMap_cons, List.filterMap_nil, sumFin]
        rw [ihn (fun q => g q.castSucc) (fun q => f q.castSucc)]; cases f (Fin.last n') <;> simp
    have h1 := hgen 6 (fun q : Fin 6 => q) (fun q => bmask'.testBit q.val)
    have hmap : ∀ (xs : List (Fin 6 × Bool)),
        (xs.filterMap (fun e => if e.2 then some (⟨e.1.val, by omega⟩ : Fin (6 + k + 1)) else none)).length =
        (xs.filterMap (fun e => if e.2 then some e.1 else none)).length := by
      intro xs; induction xs with | nil => rfl | cons hd tl ih => rcases hd with ⟨a, b⟩; cases b <;> simp [ih]
    dsimp only [base05List]; rw [hmap, h1]
  have hroles_eq_map : fbRoleVec3 bmask' m lcode = ptsList'.map (partyRole3 k) := by
    unfold fbRoleVec3; dsimp only [ptsList', base05List, ladList, oList]; simp only [List.map_append]
    congr 1
    · congr 1
      · have hfm : ∀ (xs : List (Fin 6 × Bool)),
            (xs.filterMap (fun e => if e.2 then some (⟨e.1.val, by omega⟩ : Fin 10) else none)) =
            (xs.filterMap (fun e => if e.2 then some (⟨e.1.val, by omega⟩ : Fin (6 + k + 1)) else none)).map (partyRole3 k) := by
          intro xs; induction xs with | nil => rfl | cons hd tl ih =>
            rcases hd with ⟨a, b⟩; cases b; simp [ih]; simp [ih, partyRole3, a.isLt]
        exact hfm _
      · have hmap_lof : ∀ {α β : Type} (n : Nat) (f : Fin n → α) (g : α → β), (listOfFin n f).map g = listOfFin n (fun i => g (f i)) := by
          intro α β n f g; induction n with | zero => rfl | succ n' ih => simp [listOfFin, ih]
        rw [hmap_lof]
        have hcast : ∀ (n : Nat) (hn : n = cardBool MLad),
            listOfFin n (fun i => let d := digit3 lcode i.val; if d == 0 then (⟨6, by decide⟩ : Fin 10) else if d == 1 then ⟨7, by decide⟩ else ⟨8, by decide⟩) =
            listOfFin (cardBool MLad) (fun i => partyRole3 k (sortedTupleOfPred MLad i)) := by
          intro n hn; subst hn
          have hfn : (fun i : Fin (cardBool MLad) => let d := digit3 lcode i.val; if d == 0 then (⟨6, by decide⟩ : Fin 10) else if d == 1 then ⟨7, by decide⟩ else ⟨8, by decide⟩) =
              fun i => partyRole3 k (sortedTupleOfPred MLad i) := by
            funext i; dsimp only; rw [hdigit_eq i]
            have h678 := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad i)).2
            dsimp only [MLad] at h678
            rcases (Bool.or_eq_true _ _).mp h678 with h67 | h8
            · rcases (Bool.or_eq_true _ _).mp h67 with h6 | h7
              · rw [beq_iff_eq.mp h6]; decide
              · rw [beq_iff_eq.mp h7]; decide
            · rw [beq_iff_eq.mp h8]; decide
          rw [hfn]
        exact hcast m hMLad_card.symm
    · cases bmask'.testBit 6; rfl; have hnot6 : ¬ (6 + k < 6) := (by omega); simp [partyRole3, Fin.last, hnot6]
  have hpts_eq_trueElems : ptsList' = trueElems M' := by
    have hpw : List.Pairwise (fun a b : Fin (6 + k + 1) => a.val < b.val) ptsList' := by
      have hbase_pw : List.Pairwise (fun a b : Fin (6 + k + 1) => a.val < b.val) base05List := by
        have hgen : ∀ (n : Nat) (g : Fin n → Fin (6 + k + 1)),
            (∀ a b : Fin n, a.val < b.val → (g a).val < (g b).val) →
            ∀ (f : Fin n → Bool),
            List.Pairwise (fun a b : Fin (6 + k + 1) => a.val < b.val)
              ((listOfFin n (fun q => (g q, f q))).filterMap (fun e => if e.2 then some e.1 else none)) := by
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
              rcases (mem_listOfFin_iff3 _ _ _).mp hmem with ⟨i, hi⟩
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
            List.Pairwise (fun a b : Fin (6 + k + 1) => a.val < b.val) (listOfFin n (fun i => sortedTupleOfPred MLad ⟨i.val, by omega⟩)) := by
          intro n; induction n with | zero => intro _; exact List.Pairwise.nil | succ n' ihn =>
            intro hn; simp only [listOfFin]; rw [List.pairwise_append]
            refine ⟨ihn (by omega), List.pairwise_singleton _ _, ?_⟩
            intro a ha b hb; rw [List.mem_singleton] at hb; subst hb
            rcases (mem_listOfFin_iff3 _ _ _).mp ha with ⟨i, rfl⟩
            exact sortedTupleOfPred_strictMono MLad ⟨i.val, by omega⟩ ⟨n', by omega⟩ i.isLt
        exact hgen (cardBool MLad) (Nat.le_refl _)
      have ho_pw : List.Pairwise (fun a b : Fin (6 + k + 1) => a.val < b.val) oList := by dsimp only [oList]; cases bmask'.testBit 6 <;> simp
      dsimp only [ptsList']; rw [List.pairwise_append]
      refine ⟨?_, ho_pw, ?_⟩
      · rw [List.pairwise_append]; refine ⟨hbase_pw, hlad_pw, ?_⟩
        intro a ha b hb
        rcases List.mem_filterMap.mp ha with ⟨⟨q, bq⟩, _, hsome⟩; cases bq <;> simp at hsome; subst hsome
        rcases (mem_listOfFin_iff3 _ _ _).mp hb with ⟨i, rfl⟩
        have hmL := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad i)).2
        have hb6 : 6 ≤ (sortedTupleOfPred MLad i).val := by
          unfold partyRole3 at hmL; by_cases hlt : (sortedTupleOfPred MLad i).val < 6
          · simp [hlt, Fin.ext_iff] at hmL; rcases hmL with (h | h) | h <;> omega
          · omega
        dsimp only; have := q.isLt; omega
      · intro a ha b hb
        dsimp only [oList] at hb; cases hbo : bmask'.testBit 6 <;> simp [hbo] at hb; subst hb
        simp only [List.mem_append] at ha
        rcases ha with ha | ha
        · rcases List.mem_filterMap.mp ha with ⟨⟨q, bq⟩, _, hsome⟩; cases bq <;> simp at hsome; subst hsome; have := q.isLt; simp [Fin.last]; omega
        · rcases (mem_listOfFin_iff3 _ _ _).mp ha with ⟨i, rfl⟩
          have hmL := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad i)).2
          have hlt : (sortedTupleOfPred MLad i).val < 6 + k := by
            unfold partyRole3 at hmL; by_cases hlt6 : (sortedTupleOfPred MLad i).val < 6
            · simp [hlt6, Fin.ext_iff] at hmL; rcases hmL with (h | h) | h <;> omega
            · by_cases hltk : (sortedTupleOfPred MLad i).val < 6 + k; exact hltk; simp [hlt6, hltk] at hmL
          simp [Fin.last]; exact hlt
    have hmem_iff : ∀ p : Fin (6 + k + 1), p ∈ ptsList' ↔ p ∈ trueElems M' := by
      intro p; rw [mem_trueElems_iff]; dsimp only [ptsList', base05List, ladList, oList]
      simp only [List.mem_append, List.mem_filterMap, mem_listOfFin_iff3]
      by_cases h6 : p.val < 6
      · have hnotL : ¬ (∃ i : Fin (cardBool MLad), sortedTupleOfPred MLad i = p) := by
          rintro ⟨i, hi⟩; have hmL := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad i)).2
          rw [hi] at hmL; unfold partyRole3 at hmL; simp [h6, Fin.ext_iff] at hmL; rcases hmL with (h | h) | h <;> omega
        have hnotO : ¬ (p ∈ if bmask'.testBit 6 then [Fin.last (6 + k)] else []) := by cases bmask'.testBit 6 <;> simp [Fin.last, Fin.ext_iff] <;> omega
        simp only [hnotL, hnotO, or_false]; constructor
        · rintro ⟨⟨q, bq⟩, ⟨i, hi⟩, hsome⟩
          have hq : q = i := congrArg Prod.fst hi.symm; have hbq : bq = bmask'.testBit i.val := congrArg Prod.snd hi.symm
          rw [hq] at hsome; cases hbq_v : bq <;> simp [hbq_v] at hsome
          have hp_eq : p = liftBaseParty k ⟨i.val, by omega⟩ := by rw [← hsome]; apply Fin.ext; unfold liftBaseParty; simp [i.isLt]
          rw [hp_eq, ← hb'_bit ⟨i.val, by omega⟩, ← hbq, hbq_v]
        · intro hMp
          have hbit : bmask'.testBit p.val = true := by
            have h := hb'_bit ⟨p.val, by omega⟩; unfold liftBaseParty at h; simp [h6] at h; exact h.trans hMp
          exact ⟨(⟨p.val, h6⟩, true), ⟨⟨p.val, h6⟩, by simp [hbit]⟩, by simp⟩
      · by_cases hlt : p.val < 6 + k
        · have hnotB : ¬ (∃ a, (∃ i : Fin 6, (i, bmask'.testBit i.val) = a) ∧ (if a.2 then some (⟨a.1.val, by omega⟩ : Fin (6 + k + 1)) else none) = some p) := by
            rintro ⟨⟨q, bq⟩, _, hsome⟩; cases bq <;> simp at hsome; have := congrArg (fun x : Fin (6 + k + 1) => x.val) hsome; dsimp at this; omega
          have hnotO : ¬ (p ∈ if bmask'.testBit 6 then [Fin.last (6 + k)] else []) := by cases bmask'.testBit 6 <;> simp [Fin.last, Fin.ext_iff] <;> omega
          simp only [hnotB, hnotO, false_or, or_false]; rw [← mem_sortedTupleOfPred_iff MLad p]; dsimp only [MLad]
          have h678 : (partyRole3 k p == ⟨6, by decide⟩ || partyRole3 k p == ⟨7, by decide⟩ || partyRole3 k p == ⟨8, by decide⟩) = true := by
            unfold partyRole3; simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
            cases ((p.val - 6) % 3 == 0) <;> cases ((p.val - 6) % 3 == 1) <;> decide
          rw [h678, Bool.and_true, hM'_lad p (by omega) hlt]
        · have hpO : p = Fin.last (6 + k) := Fin.ext (by have := p.isLt; simp [Fin.last]; omega)
          have hnotB : ¬ (∃ a, (∃ i : Fin 6, (i, bmask'.testBit i.val) = a) ∧ (if a.2 then some (⟨a.1.val, by omega⟩ : Fin (6 + k + 1)) else none) = some p) := by
            rintro ⟨⟨q, bq⟩, _, hsome⟩; cases bq <;> simp at hsome; have := congrArg (fun x : Fin (6 + k + 1) => x.val) hsome; dsimp at this; omega
          have hnotL : ¬ (∃ i : Fin (cardBool MLad), sortedTupleOfPred MLad i = p) := by
            rintro ⟨i, hi⟩; have hmL := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad i)).2
            rw [hi] at hmL; unfold partyRole3 at hmL; simp [h6, hlt] at hmL
          simp only [hnotB, hnotL, false_or]; rw [hpO]
          have hbit := hb'_bit ⟨6, by decide⟩
          have hl6 : liftBaseParty k ⟨6, by decide⟩ = Fin.last (6 + k) := Fin.ext (by unfold liftBaseParty; simp [Fin.last])
          dsimp only at hbit; rw [hl6] at hbit; rw [← hbit]; cases bmask'.testBit 6 <;> simp
    have huniq : ∀ (l1 l2 : List (Fin (6 + k + 1))),
        List.Pairwise (fun a b => a.val < b.val) l1 → List.Pairwise (fun a b => a.val < b.val) l2 →
        (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2 := by
      intro l1; induction l1 with
      | nil => intro l2 _ _ hiff; cases l2 with | nil => rfl | cons y ys => exact False.elim ((hiff y).mpr (.head ys) |> List.not_mem_nil)
      | cons x xs ih =>
        intro l2 hp1 hp2 hiff; cases l2 with
        | nil => exact False.elim ((hiff x).mp (.head xs) |> List.not_mem_nil)
        | cons y ys =>
          have hx_in := (hiff x).mp (.head xs); have hy_in := (hiff y).mpr (.head ys)
          have hxy : x = y := by
            rcases List.mem_cons.mp hx_in with rfl | hxys; rfl
            rcases List.mem_cons.mp hy_in with rfl | hyxs; rfl
            have := (List.pairwise_cons.mp hp1).1 y hyxs; have := (List.pairwise_cons.mp hp2).1 x hxys; omega
          subst hxy; congr 1
          apply ih ys (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2; intro z
          have hnx1 : x ∉ xs := fun h => Nat.lt_irrefl x.val ((List.pairwise_cons.mp hp1).1 x h)
          have hnx2 : x ∉ ys := fun h => Nat.lt_irrefl x.val ((List.pairwise_cons.mp hp2).1 x h)
          have hz := hiff z; simp only [List.mem_cons] at hz
          constructor
          · intro hzx; rcases hz.mp (Or.inr hzx) with rfl | hzy; exact False.elim (hnx1 hzx); exact hzy
          · intro hzy; rcases hz.mpr (Or.inr hzy) with rfl | hzx; exact False.elim (hnx2 hzy); exact hzx
    exact huniq ptsList' (trueElems M') hpw (pairwise_lt_trueElems M') hmem_iff
  let roles' := fbRoleVec3 bmask' m lcode
  have hlen_eq : roles'.length = cardBool M' := by
    dsimp only [roles']; rw [hroles_eq_map, List.length_map, hpts_eq_trueElems, length_trueElems]
  change fbNoSep3 roles' bPre' m lcode abits hIdx = true at hnoSep
  unfold fbNoSep3 at hnoSep
  by_cases hh_lt : hIdx < roles'.length
  · rw [dite_eq_left hh_lt] at hnoSep; rcases (Bool.and_eq_true _ _).mp hnoSep with ⟨hbaseOk, hstepOk⟩
    have hh_card : hIdx < cardBool M' := hlen_eq ▸ hh_lt
    let hP := sortedTupleOfPred M' ⟨hIdx, hh_card⟩
    refine ⟨hP, sortedTupleOfPred_mem M' ⟨hIdx, hh_card⟩, ?_, fun _ => rfl⟩
    have hrAt_eq : ∀ i : Fin roles'.length, roles'.get i = partyRole3 k (sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩) := by
      intro i; unfold sortedTupleOfPred
      have hi_pts : i.val < ptsList'.length := by
        have h0 := i.isLt; have h1 : roles'.length = ptsList'.length := by dsimp only [roles']; rw [hroles_eq_map, List.length_map]
        omega
      have hget : roles'.get i = partyRole3 k (ptsList'.get ⟨i.val, hi_pts⟩) := by
        dsimp only [roles']; simp only [hroles_eq_map, List.get_eq_getElem, List.getElem_map]
      rw [hget]; apply congrArg (partyRole3 k); simp only [List.get_eq_getElem, hpts_eq_trueElems]
    have hnoSep_pat : ∀ (X : Fin (6 + k + 1) → Bool) (pat : Fin roles'.length → Bool),
        (∀ i : Fin roles'.length, X (sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩) = pat i) →
        (!isSepMask3 roles'.length pat ⟨hIdx, hh_lt⟩) = true → isSeparating M' hP X = false := by
      intro X pat hmatch hns
      cases hsep : isSeparating M' hP X with
      | false => rfl
      | true =>
        exfalso; have hallM := allFin_eq_true_iff.mp hsep
        have hsm : isSepMask3 roles'.length pat ⟨hIdx, hh_lt⟩ = true := by
          unfold isSepMask3; rw [allFin_eq_true_iff]; intro i
          by_cases hieq : i = ⟨hIdx, hh_lt⟩
          · subst hieq; simp
          · simp only [beq_false_of_ne hieq, Bool.false_eq_true, ↓reduceIte]
            have hneP : sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩ ≠ hP := fun heq =>
              hieq (Fin.ext (congrArg (fun x : Fin (cardBool M') => x.val) (inj_of_strictMono (sortedTupleOfPred_strictMono M') _ _ heq)))
            have hm := hallM (sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩)
            simp only [sortedTupleOfPred_mem M', bne_iff_ne.mpr hneP, Bool.and_self, ↓reduceIte] at hm
            rw [hmatch i, hmatch ⟨hIdx, hh_lt⟩] at hm; exact hm
        rw [hsm] at hns; simp at hns
    have hlad_get : ∀ (i : Fin roles'.length) (hge : bPre' ≤ i.val) (hlt : i.val < bPre' + m),
        sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩ = sortedTupleOfPred MLad ⟨i.val - bPre', by omega⟩ := by
      intro i hge hlt
      have hLHS : sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩ =
          (trueElems M')[i.val]'(by rw [length_trueElems]; exact hlen_eq ▸ i.isLt) := by
        unfold sortedTupleOfPred; simp only [List.get_eq_getElem]
      rw [hLHS]; simp only [← hpts_eq_trueElems]; dsimp only [ptsList']
      have hlen1 : (base05List ++ ladList).length = bPre' + m := by simp [List.length_append, hbase05_len, ladList, listOfFin_length3, hMLad_card']
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]; simp only [hbase05_len, ladList]
      exact getElem_listOfFin3 (cardBool MLad) (fun j => sortedTupleOfPred MLad j) (i.val - bPre') _
    have hStepOrd3 : ∀ (tA tB : Nat) (htBA : tB ≤ tA) (htAB : tA ≤ tB + 1) (kind : Fin 3) (Y : Fin (6 + k + 1) → Bool),
        (∀ p, Y p = match kind.val with
          | 0 => (p.val == 4) || (p.val == 5) || isALadGe3 k tA p || isBPre3 k tB p || isC3 k p || (p.val == 3)
          | 1 => isZRem3 k tA p || isBPre3 k tB p
          | _ => (p.val == 4) || (p.val == 5) || isA3 k p || isBPre3 k tB p || isCLadGe3 k tA p || (p.val == 3)) →
        isSeparating M' hP Y = false := by
      intro tA tB htBA htAB kind Y hY
      let cB_v := sumFin (cardBool MLad) (fun j => if ((sortedTupleOfPred MLad j).val - 6) / 3 < tB then 1 else 0)
      let cA_v := sumFin (cardBool MLad) (fun j => if ((sortedTupleOfPred MLad j).val - 6) / 3 < tA then 1 else 0)
      have hle_m : ∀ t0, sumFin (cardBool MLad) (fun j => if ((sortedTupleOfPred MLad j).val - 6) / 3 < t0 then 1 else 0) ≤ m := by
        intro t0; have hgen : ∀ (n : Nat) (f : Fin n → Bool), sumFin n (fun j => if f j then 1 else 0) ≤ n := by
          intro n; induction n with | zero => intro _; exact Nat.le_refl 0 | succ n' ih => intro f; simp only [sumFin]; have := ih (fun j => f j.castSucc); cases f (Fin.last n') <;> simp <;> omega
        have h1 := hgen (cardBool MLad) (fun j => decide (((sortedTupleOfPred MLad j).val - 6) / 3 < t0))
        have h2 : sumFin (cardBool MLad) (fun j => if ((sortedTupleOfPred MLad j).val - 6) / 3 < t0 then 1 else 0) =
            sumFin (cardBool MLad) (fun j => if decide (((sortedTupleOfPred MLad j).val - 6) / 3 < t0) then 1 else 0) := by
          apply sumFin_congr; intro j; by_cases h : ((sortedTupleOfPred MLad j).val - 6) / 3 < t0 <;> simp [h]
        omega
      have hcB_le : cB_v ≤ m := hle_m tB; have hcA_le : cA_v ≤ m := hle_m tA
      have hcBA : cB_v ≤ cA_v := by
        have hmono : ∀ (n : Nat) (f g : Fin n → Nat), (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g := by
          intro n; induction n with | zero => intro _ _ _; exact Nat.le_refl 0 | succ n' ih => intro f g hle; simp only [sumFin]; have := ih _ _ (fun i => hle i.castSucc); have := hle (Fin.last n'); omega
        exact hmono _ _ _ (fun j => by
          by_cases h1 : ((sortedTupleOfPred MLad j).val - 6) / 3 < tB
          · have h2 : ((sortedTupleOfPred MLad j).val - 6) / 3 < tA := by omega
            simp [h1, h2]
          · simp [h1])
      have hpref : ∀ (t0 : Nat) (j : Fin (cardBool MLad)),
          (((sortedTupleOfPred MLad j).val - 6) / 3 < t0) ↔
          j.val < sumFin (cardBool MLad) (fun i => if ((sortedTupleOfPred MLad i).val - 6) / 3 < t0 then 1 else 0) := by
        intro t0 j
        have hgen : ∀ (n : Nat) (f : Fin n → Bool),
            (∀ a b : Fin n, a.val < b.val → f b = true → f a = true) →
            ∀ i : Fin n, f i = true ↔ i.val < sumFin n (fun u => if f u then 1 else 0) := by
          intro n; induction n with
          | zero => intro _ _ i; exact Fin.elim0 i
          | succ n' ihn =>
            intro f hmono i; simp only [sumFin]
            have hsum_le : sumFin n' (fun u => if f u.castSucc then 1 else 0) ≤ n' := by
              clear hmono ihn i; induction n' with | zero => exact Nat.le_refl 0 | succ n'' ih => simp only [sumFin]; have := ih (fun u => f u.castSucc); cases f (Fin.last n'').castSucc <;> simp <;> omega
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
              · have hj_t := hmono j0.castSucc (Fin.last n') j0.isLt hlast
                have hs : sumFin n' (fun u => if f u.castSucc then 1 else 0) = n' := by
                  have hall : ∀ u : Fin n', f u.castSucc = true := fun u => hmono u.castSucc (Fin.last n') u.isLt hlast
                  rw [sumFin_congr n' _ (fun _ => 1) (fun u => by simp [hall u])]
                  have hones : ∀ k0, sumFin k0 (fun _ => 1) = k0 := fun k0 => by induction k0 with | zero => rfl | succ m ih => simp [sumFin, ih]
                  exact hones n'
                simp [hj_t, hs]; exact Nat.lt_succ_of_lt j0.isLt
        have h1 := hgen (cardBool MLad) (fun u => decide (((sortedTupleOfPred MLad u).val - 6) / 3 < t0))
          (fun a b hab hb => by simp only [decide_eq_true_eq] at *; have := sortedTupleOfPred_strictMono MLad a b hab; omega) j
        have h2 : sumFin (cardBool MLad) (fun u => if decide (((sortedTupleOfPred MLad u).val - 6) / 3 < t0) then 1 else 0) =
            sumFin (cardBool MLad) (fun u => if ((sortedTupleOfPred MLad u).val - 6) / 3 < t0 then 1 else 0) := by
          apply sumFin_congr; intro u; by_cases h : ((sortedTupleOfPred MLad u).val - 6) / 3 < t0 <;> simp [h]
        rw [h2] at h1; simpa using h1
      have hgapOk : fbGapOk3 lcode abits m cB_v cA_v = true := by
        unfold fbGapOk3; rw [allFin_eq_true_iff]; intro j
        by_cases hcond : (cB_v ≤ j.val && j.val + 1 < cA_v) = true
        · simp only [hcond, ↓reduceIte]; rcases (Bool.and_eq_true _ _).mp hcond with ⟨h1, h2⟩
          simp only [decide_eq_true_eq] at h1 h2
          let j0 : Fin (cardBool MLad) := ⟨j.val, by omega⟩
          let j1 : Fin (cardBool MLad) := ⟨j.val + 1, by omega⟩
          have hj0_ge : ¬ (((sortedTupleOfPred MLad j0).val - 6) / 3 < tB) := fun h => by have := (hpref tB j0).mp h; dsimp [j0] at this; omega
          have hj0_lt : ((sortedTupleOfPred MLad j0).val - 6) / 3 < tA := (hpref tA j0).mpr (by dsimp [j0]; omega)
          have hj1_ge : ¬ (((sortedTupleOfPred MLad j1).val - 6) / 3 < tB) := fun h => by have := (hpref tB j1).mp h; dsimp [j1] at this; omega
          have hj1_lt : ((sortedTupleOfPred MLad j1).val - 6) / 3 < tA := (hpref tA j1).mpr (by dsimp [j1]; omega)
          have hst0 : ((sortedTupleOfPred MLad j0).val - 6) / 3 = tB := by omega
          have hst1 : ((sortedTupleOfPred MLad j1).val - 6) / 3 = tB := by omega
          have hlt01 := sortedTupleOfPred_strictMono MLad j0 j1 (by dsimp [j0, j1]; omega)
          have hbounds : ∀ (u : Fin (cardBool MLad)), 6 ≤ (sortedTupleOfPred MLad u).val ∧ (sortedTupleOfPred MLad u).val < 6 + k := by
            intro u; have hmL := ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MLad u)).2
            unfold partyRole3 at hmL; by_cases hlt6 : (sortedTupleOfPred MLad u).val < 6
            · simp [hlt6, Fin.ext_iff] at hmL; rcases hmL with (h | h) | h <;> omega
            · by_cases hltk : (sortedTupleOfPred MLad u).val < 6 + k; exact ⟨by omega, hltk⟩; simp [hlt6, hltk] at hmL
          have hb0 := hbounds j0; have hb1 := hbounds j1
          have hmod_lt : ((sortedTupleOfPred MLad j0).val - 6) % 3 < ((sortedTupleOfPred MLad j1).val - 6) % 3 := by omega
          have hd_eq_mod : ∀ (u : Fin (cardBool MLad)), digit3 lcode u.val = ((sortedTupleOfPred MLad u).val - 6) % 3 := by
            intro u; rw [hdigit_eq' u]; have hbu := hbounds u
            unfold partyRole3; have hnot6 : ¬ ((sortedTupleOfPred MLad u).val < 6) := by omega
            simp only [hnot6, hbu.2, ↓reduceDIte, ↓reduceIte]
            have hlt3 : ((sortedTupleOfPred MLad u).val - 6) % 3 < 3 := Nat.mod_lt _ (by decide)
            rcases hm : ((sortedTupleOfPred MLad u).val - 6) % 3 with _ | _ | _ | n <;> first | rfl | omega
          have hd0 := hd_eq_mod j0; have hd1 := hd_eq_mod j1; dsimp [j0, j1] at hd0 hd1
          rw [hd0, hd1]; simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hmod_lt, ?_⟩
          by_cases h12 : ((sortedTupleOfPred MLad j0).val - 6) % 3 = 1 ∧ ((sortedTupleOfPred MLad j1).val - 6) % 3 = 2
          · have hbit := habits_bit' j0; dsimp [j0] at hbit; rw [hbit]
            have hadjT : adjBC3 (sortedTupleOfPred MLad) j0 = true := by
              unfold adjBC3; have hlt' : j0.val + 1 < cardBool MLad := by dsimp [j0]; omega
              simp only [hlt', ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              have hnot60 : ¬ ((sortedTupleOfPred MLad j0).val < 6) := by omega
              have hnot61 : ¬ ((sortedTupleOfPred MLad j1).val < 6) := by omega
              have hsucc : (sortedTupleOfPred MLad ⟨j0.val + 1, hlt'⟩).val = (sortedTupleOfPred MLad j0).val + 1 := by
                change (sortedTupleOfPred MLad j1).val = (sortedTupleOfPred MLad j0).val + 1; omega
              refine ⟨⟨?_, ?_⟩, hsucc⟩
              · unfold partyRole3; simp [hnot60, hb0.2, h12.1]
              · change partyRole3 k (sortedTupleOfPred MLad j1) = ⟨8, by decide⟩
                unfold partyRole3; simp [hnot61, hb1.2, h12.2]
            rw [show adjBC3 (sortedTupleOfPred MLad) ⟨j.val, by omega⟩ = true from hadjT]; simp
          · have hbf : (((sortedTupleOfPred MLad ⟨j.val, by omega⟩).val - 6) % 3 == 1 && ((sortedTupleOfPred MLad ⟨j.val + 1, by omega⟩).val - 6) % 3 == 2) = false := by
              apply Bool.eq_false_iff.mpr; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h12 h
            rw [hbf]; rfl
        · have hcf : (cB_v ≤ j.val && j.val + 1 < cA_v) = false := Bool.eq_false_iff.mpr hcond
          simp [hcf]
      have hNotC_adj : ¬ (cB_v = cA_v ∧ 0 < cB_v ∧ cB_v < m ∧ abits.testBit (cB_v - 1) = true) := by
        rintro ⟨hceq, hpos, hltm, hbt⟩
        let j0 : Fin (cardBool MLad) := ⟨cB_v - 1, by omega⟩
        let j1 : Fin (cardBool MLad) := ⟨cB_v, by omega⟩
        have hj0_lt : ((sortedTupleOfPred MLad j0).val - 6) / 3 < tB := (hpref tB j0).mpr (by dsimp [j0]; omega)
        have hj1_ge : ¬ (((sortedTupleOfPred MLad j1).val - 6) / 3 < tA) := fun h => by have := (hpref tA j1).mp h; dsimp [j1] at this; omega
        have hbi := habits_bit' j0; dsimp [j0] at hbi; rw [hbi] at hbt
        unfold adjBC3 at hbt
        have hlt' : cB_v - 1 + 1 < cardBool MLad := by omega
        simp only [hlt', ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbt
        have hj1_eq : (⟨cB_v - 1 + 1, hlt'⟩ : Fin (cardBool MLad)) = j1 := Fin.ext (by dsimp [j1]; omega)
        rw [hj1_eq] at hbt
        have same_block : ∀ p q : Fin (6 + k + 1),
            partyRole3 k p = ⟨7, by decide⟩ → q.val = p.val + 1 →
            (q.val - 6) / 3 = (p.val - 6) / 3 := by
          intro p q hrole hsucc
          unfold partyRole3 at hrole
          by_cases h6 : p.val < 6
          · rw [dite_eq_left h6] at hrole
            have bad : p.val = 7 := congrArg Fin.val hrole
            omega
          rw [dite_eq_right h6] at hrole
          by_cases htop : p.val < 6 + k
          · rw [ite_eq_left htop] at hrole
            by_cases hz : (p.val - 6) % 3 = 0
            · simp [hz] at hrole
            by_cases ho : (p.val - 6) % 3 = 1
            · omega
            simp [beq_false_of_ne hz, beq_false_of_ne ho] at hrole
          · rw [ite_eq_right htop] at hrole
            contradiction
        have hsame_div := same_block (sortedTupleOfPred MLad j0)
          (sortedTupleOfPred MLad j1) hbt.1.1 hbt.2
        omega
      let cBFin : Fin (m + 1) := ⟨cB_v, by omega⟩; let cAFin : Fin (m + 1) := ⟨cA_v, by omega⟩
      have hst2 := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hstepOk cBFin) cAFin
      have hcond_ba : (cBFin.val ≤ cAFin.val && fbGapOk3 lcode abits m cBFin.val cAFin.val) = true := by
        simp [cBFin, cAFin, hcBA, hgapOk]
      dsimp only at hst2; rw [hcond_ba] at hst2; simp only [↓reduceIte] at hst2
      rcases (Bool.and_eq_true _ _).mp hst2 with ⟨hstAB, hstC⟩
      rcases (Bool.and_eq_true _ _).mp hstAB with ⟨hstA, hstB⟩
      have hlad_idx : ∀ i : Fin roles'.length, ¬ ((sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩).val < 6) →
          (sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩).val < 6 + k → bPre' ≤ i.val ∧ i.val < bPre' + m := by
        intro i hnot6 hlt
        let p := sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩
        have hi_pts : i.val < ptsList'.length := by
          have h0 := i.isLt; have h1 : roles'.length = ptsList'.length := by dsimp only [roles']; rw [hroles_eq_map, List.length_map]
          omega
        have hget_p : ptsList'[i.val]'hi_pts = p := by
          dsimp only [p]; unfold sortedTupleOfPred; simp [List.get_eq_getElem, hpts_eq_trueElems]
        constructor
        · apply Decidable.byContradiction; intro hlt_b
          have h1 : p ∈ base05List := by
            rw [← hget_p]; dsimp only [ptsList']
            rw [List.getElem_append_left (by simp [List.length_append, hbase05_len]; omega),
                List.getElem_append_left (by rw [hbase05_len]; omega)]; exact List.getElem_mem _
          rcases List.mem_filterMap.mp h1 with ⟨⟨q, bq⟩, _, hsome⟩; cases bq <;> simp at hsome
          have := congrArg Fin.val hsome; dsimp at this; omega
        · apply Decidable.byContradiction; intro hge_bm
          have hlen1 : (base05List ++ ladList).length = bPre' + m := by simp [List.length_append, hbase05_len, ladList, listOfFin_length3, hMLad_card']
          have h1 : p ∈ oList := by rw [← hget_p]; dsimp only [ptsList']; rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _
          dsimp only [oList] at h1; cases hb6 : bmask'.testBit 6 <;> simp [hb6] at h1
          have := congrArg Fin.val h1; simp [Fin.last] at this; omega
      rcases kind with ⟨kv, hkv⟩
      match kv with
      | 0 =>
        apply hnoSep_pat Y _ _ hstA
        intro i; rw [hY]; dsimp only; rw [hrAt_eq i]
        generalize hp_eq0 : sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩ = p
        by_cases h6 : p.val < 6
        · have hrp : (partyRole3 k p).val = p.val := by unfold partyRole3; simp [h6]
          simp only [hrp, h6, ↓reduceIte]; unfold isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3
          have hpv : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4 ∨ p.val = 5 := by omega
          rcases hpv with hv | hv | hv | hv | hv | hv <;> simp [hv]
        · by_cases hlt : p.val < 6 + k
          · have hb := hlad_idx i (by rw [hp_eq0]; exact h6) (by rw [hp_eq0]; exact hlt); have hp_eq : p = sortedTupleOfPred MLad ⟨i.val - bPre', by omega⟩ := hp_eq0.symm.trans (hlad_get i hb.1 hb.2)
            have h0 : 6 ≤ p.val := by omega
            have hpne : p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
            have hlt3 : (p.val - 6) % 3 < 3 := Nat.mod_lt _ (by decide)
            unfold partyRole3; simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
            rcases hmod : (p.val - 6) % 3 with _ | _ | _ | n
            · have hne1 : (p.val - 6) % 3 ≠ 1 := (by omega); have hne2 : (p.val - 6) % 3 ≠ 2 := by omega
              change _ = decide (cA_v ≤ i.val - bPre')
              have hiff := hpref tA ⟨i.val - bPre', by omega⟩; rw [← hp_eq] at hiff
              have hge : decide (tA ≤ (p.val - 6) / 3) = decide (cA_v ≤ i.val - bPre') :=
                decide_le_eq_of_lt_eq_3 (decide_eq_decide.mpr hiff)
              unfold isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3
              simp [h0, hlt, hmod, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2.1, beq_false_of_ne hpne.2.2.2.1, beq_false_of_ne hpne.2.2.2.2, hge]
            · have hne0 : (p.val - 6) % 3 ≠ 0 := (by omega); have hne2 : (p.val - 6) % 3 ≠ 2 := by omega
              change _ = decide (i.val - bPre' < cB_v)
              have hiff := hpref tB ⟨i.val - bPre', by omega⟩; rw [← hp_eq] at hiff
              have hlt' : decide ((p.val - 6) / 3 < tB) = decide (i.val - bPre' < cB_v) := decide_eq_decide.mpr hiff
              unfold isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3
              simp [h0, hlt, hmod, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2.1, beq_false_of_ne hpne.2.2.2.1, beq_false_of_ne hpne.2.2.2.2, hlt']
            · change _ = true; unfold isC3 isCLadGe3; simp [h0, hlt, hmod]
            · omega
          · have hpne : p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
            unfold partyRole3; simp only [h6, hlt, ↓reduceDIte]; change _ = false
            unfold isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3
            simp [hlt, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2.1, beq_false_of_ne hpne.2.2.2.1, beq_false_of_ne hpne.2.2.2.2]
      | 1 =>
        apply hnoSep_pat Y _ _ hstB
        intro i; rw [hY]; dsimp only; rw [hrAt_eq i]
        generalize hp_eq0 : sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩ = p
        by_cases h6 : p.val < 6
        · have hrp : (partyRole3 k p).val = p.val := by unfold partyRole3; simp [h6]
          simp only [hrp, h6, ↓reduceIte]; unfold isZRem3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
          have hpv : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4 ∨ p.val = 5 := by omega
          rcases hpv with hv | hv | hv | hv | hv | hv <;> simp [hv]
        · by_cases hlt : p.val < 6 + k
          · have hb := hlad_idx i (by rw [hp_eq0]; exact h6) (by rw [hp_eq0]; exact hlt); have hp_eq : p = sortedTupleOfPred MLad ⟨i.val - bPre', by omega⟩ := hp_eq0.symm.trans (hlad_get i hb.1 hb.2)
            have h0 : 6 ≤ p.val := by omega
            have hpne : p.val ≠ 1 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
            have hlt3 : (p.val - 6) % 3 < 3 := Nat.mod_lt _ (by decide)
            unfold partyRole3; simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
            rcases hmod : (p.val - 6) % 3 with _ | _ | _ | n
            · have hne1 : (p.val - 6) % 3 ≠ 1 := (by omega); have hne2 : (p.val - 6) % 3 ≠ 2 := by omega
              change _ = decide (cA_v ≤ i.val - bPre')
              have hiff := hpref tA ⟨i.val - bPre', by omega⟩; rw [← hp_eq] at hiff
              have hge : decide (tA ≤ (p.val - 6) / 3) = decide (cA_v ≤ i.val - bPre') :=
                decide_le_eq_of_lt_eq_3 (decide_eq_decide.mpr hiff)
              unfold isZRem3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3; simp [h0, hlt, hmod, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2, hge]
            · have hne0 : (p.val - 6) % 3 ≠ 0 := (by omega); have hne2 : (p.val - 6) % 3 ≠ 2 := by omega
              change _ = decide (i.val - bPre' < cB_v)
              have hiff := hpref tB ⟨i.val - bPre', by omega⟩; rw [← hp_eq] at hiff
              have hlt' : decide ((p.val - 6) / 3 < tB) = decide (i.val - bPre' < cB_v) := decide_eq_decide.mpr hiff
              unfold isZRem3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3; simp [h0, hlt, hmod, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2, hlt']
            · have hne0 : (p.val - 6) % 3 ≠ 0 := (by omega); have hne1 : (p.val - 6) % 3 ≠ 1 := by omega
              change _ = decide (cA_v ≤ i.val - bPre')
              have hiff := hpref tA ⟨i.val - bPre', by omega⟩; rw [← hp_eq] at hiff
              have hge : decide (tA ≤ (p.val - 6) / 3) = decide (cA_v ≤ i.val - bPre') :=
                decide_le_eq_of_lt_eq_3 (decide_eq_decide.mpr hiff)
              unfold isZRem3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3; simp [h0, hlt, hmod, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2, hge]
            · omega
          · have hpne : p.val ≠ 1 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
            unfold partyRole3; simp only [h6, hlt, ↓reduceDIte]; change _ = false
            unfold isZRem3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3; simp [hlt, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2]
      | 2 =>
        have hnot_guard : (cBFin.val == cAFin.val && 0 < cBFin.val && cBFin.val < m && abits.testBit (cBFin.val - 1)) = false := by
          cases hg : (cBFin.val == cAFin.val && 0 < cBFin.val && cBFin.val < m && abits.testBit (cBFin.val - 1)) with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
            exact False.elim (hNotC_adj ⟨hg.1.1.1, hg.1.1.2, hg.1.2, hg.2⟩)
        have hokC := hstC; rw [hnot_guard] at hokC; simp only [Bool.false_eq_true, ↓reduceIte] at hokC
        apply hnoSep_pat Y _ _ hokC
        intro i; rw [hY]; dsimp only; rw [hrAt_eq i]
        generalize hp_eq0 : sortedTupleOfPred M' ⟨i.val, hlen_eq ▸ i.isLt⟩ = p
        by_cases h6 : p.val < 6
        · have hrp : (partyRole3 k p).val = p.val := by unfold partyRole3; simp [h6]
          simp only [hrp, h6, ↓reduceIte]; unfold isA3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
          have hpv : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4 ∨ p.val = 5 := by omega
          rcases hpv with hv | hv | hv | hv | hv | hv <;> simp [hv]
        · by_cases hlt : p.val < 6 + k
          · have hb := hlad_idx i (by rw [hp_eq0]; exact h6) (by rw [hp_eq0]; exact hlt); have hp_eq : p = sortedTupleOfPred MLad ⟨i.val - bPre', by omega⟩ := hp_eq0.symm.trans (hlad_get i hb.1 hb.2)
            have h0 : 6 ≤ p.val := by omega
            have hpne : p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
            have hlt3 : (p.val - 6) % 3 < 3 := Nat.mod_lt _ (by decide)
            unfold partyRole3; simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
            rcases hmod : (p.val - 6) % 3 with _ | _ | _ | n
            · change _ = true; unfold isA3 isALadGe3; simp [h0, hlt, hmod]
            · have hne0 : (p.val - 6) % 3 ≠ 0 := (by omega); have hne2 : (p.val - 6) % 3 ≠ 2 := by omega
              change _ = decide (i.val - bPre' < cB_v)
              have hiff := hpref tB ⟨i.val - bPre', by omega⟩; rw [← hp_eq] at hiff
              have hlt' : decide ((p.val - 6) / 3 < tB) = decide (i.val - bPre' < cB_v) := decide_eq_decide.mpr hiff
              unfold isA3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
              simp [h0, hlt, hmod, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2.1, beq_false_of_ne hpne.2.2.2.1, beq_false_of_ne hpne.2.2.2.2, hlt']
            · have hne0 : (p.val - 6) % 3 ≠ 0 := (by omega); have hne1 : (p.val - 6) % 3 ≠ 1 := by omega
              change _ = decide (cA_v ≤ i.val - bPre')
              have hiff := hpref tA ⟨i.val - bPre', by omega⟩; rw [← hp_eq] at hiff
              have hge : decide (tA ≤ (p.val - 6) / 3) = decide (cA_v ≤ i.val - bPre') :=
                decide_le_eq_of_lt_eq_3 (decide_eq_decide.mpr hiff)
              unfold isA3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
              simp [h0, hlt, hmod, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2.1, beq_false_of_ne hpne.2.2.2.1, beq_false_of_ne hpne.2.2.2.2, hge]
            · omega
          · have hpne : p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
            unfold partyRole3; simp only [h6, hlt, ↓reduceDIte]; change _ = false
            unfold isA3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
            simp [hlt, beq_false_of_ne hpne.1, beq_false_of_ne hpne.2.1, beq_false_of_ne hpne.2.2.1, beq_false_of_ne hpne.2.2.2.1, beq_false_of_ne hpne.2.2.2.2]
      | _ + 3 => omega
    intro e he; unfold termsL3 termsR3 at he; simp only [List.mem_append, mem_listOfFin_iff3] at he
    rcases he with (((⟨i, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | (((⟨j, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · apply hnoSep_pat (sub3BaseL k i) (fun idx0 => basePattern3 ⟨i.val, by omega⟩ (roles'.get idx0))
      · intro idx0; rw [hBaseL_role, ← hrAt_eq idx0]; unfold basePattern3; simp [i.isLt]
      · exact allFin_eq_true_iff.mp hbaseOk ⟨i.val, by omega⟩
    · exact hStepOrd3 (t.val + 1) t.val (by omega) (by omega) ⟨0, by decide⟩ (sub3StepAL k t) (fun _ => rfl)
    · exact hStepOrd3 (t.val + 1) (t.val + 1) (by omega) (by omega) ⟨1, by decide⟩ (sub3StepBL k t) (fun _ => rfl)
    · exact hStepOrd3 (t.val + 1) t.val (by omega) (by omega) ⟨2, by decide⟩ (sub3StepCL k t) (fun _ => rfl)
    · apply hnoSep_pat (sub3BaseR k j) (fun idx0 => basePattern3 ⟨j.val + 10, by omega⟩ (roles'.get idx0))
      · intro idx0; rw [hBaseR_role, ← hrAt_eq idx0]; unfold basePattern3
        have hnot10 : ¬ (j.val + 10 < 10) := by omega
        simp only [hnot10, ↓reduceDIte]
        exact congrArg (fun x => baseRole3R x _) (Fin.ext (by dsimp; omega))
      · exact allFin_eq_true_iff.mp hbaseOk ⟨j.val + 10, by omega⟩
    · exact hStepOrd3 t.val t.val (by omega) (by omega) ⟨0, by decide⟩ (sub3StepAR k t) (fun _ => rfl)
    · exact hStepOrd3 (t.val + 1) t.val (by omega) (by omega) ⟨1, by decide⟩ (sub3StepBR k t) (fun _ => rfl)
    · exact hStepOrd3 t.val t.val (by omega) (by omega) ⟨2, by decide⟩ (sub3StepCR k t) (fun _ => rfl)
  · rw [dite_eq_right hh_lt] at hnoSep; exact absurd hnoSep (by decide)

theorem family3_zero_sep_exists (k : Nat) (M : Fin (6 + k + 1) → Bool)
    (hcard6 : 6 ≤ cardBool M) (heven : cardBool M % 2 = 0) :
    (∃ h : Fin (6 + k + 1), M h = true ∧
      (∀ e ∈ termsL3 k ++ termsR3 k, isSeparating M h e.2 = false)) ∨
    (cardBool M = 6 ∧ M ⟨4, by omega⟩ = false ∧
      ∀ e ∈ termsL3 k ++ termsR3 k,
        isSeparating (fun p => M p || (p == ⟨4, by omega⟩)) ⟨4, by omega⟩ e.2 = false) := by
  let MA : Fin (6 + k + 1) → Bool := fun p => M p && (partyRole3 k p == ⟨6, by decide⟩)
  let MB : Fin (6 + k + 1) → Bool := fun p => M p && (partyRole3 k p == ⟨7, by decide⟩)
  let MC : Fin (6 + k + 1) → Bool := fun p => M p && (partyRole3 k p == ⟨8, by decide⟩)
  -- Case 1: `3 ≤ cardBool MA`
  by_cases hA3 : 3 ≤ cardBool MA
  · left
    let h0 := sortedTupleOfPred MA ⟨0, by omega⟩; let h1 := sortedTupleOfPred MA ⟨1, by omega⟩; let h2 := sortedTupleOfPred MA ⟨2, by omega⟩
    have hm0 := sortedTupleOfPred_mem MA ⟨0, by omega⟩; have hm1 := sortedTupleOfPred_mem MA ⟨1, by omega⟩; have hm2 := sortedTupleOfPred_mem MA ⟨2, by omega⟩
    have hlt01 := sortedTupleOfPred_strictMono MA ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
    have hlt12 := sortedTupleOfPred_strictMono MA ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.lt_succ_self 1)
    refine ⟨h1, ((Bool.and_eq_true _ _).mp hm1).1, fun e he =>
      monotone_middle_not_sep M e.2 h0 h1 h2 ((Bool.and_eq_true _ _).mp hm0).1 ((Bool.and_eq_true _ _).mp hm2).1
        (fun h => Nat.ne_of_lt hlt01 (congrArg Fin.val h)) (fun h => Nat.ne_of_lt hlt12 (congrArg Fin.val h).symm)
        (Or.inl ⟨(family3_term_ladder_monotone k e he).1 h0 h1 (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm0).2) (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm1).2) hlt01,
                 (family3_term_ladder_monotone k e he).1 h1 h2 (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm1).2) (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm2).2) hlt12⟩)⟩
  -- Case 2: `3 ≤ cardBool MB`
  · by_cases hB3 : 3 ≤ cardBool MB
    · left
      let h0 := sortedTupleOfPred MB ⟨0, by omega⟩; let h1 := sortedTupleOfPred MB ⟨1, by omega⟩; let h2 := sortedTupleOfPred MB ⟨2, by omega⟩
      have hm0 := sortedTupleOfPred_mem MB ⟨0, by omega⟩; have hm1 := sortedTupleOfPred_mem MB ⟨1, by omega⟩; have hm2 := sortedTupleOfPred_mem MB ⟨2, by omega⟩
      have hlt01 := sortedTupleOfPred_strictMono MB ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
      have hlt12 := sortedTupleOfPred_strictMono MB ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.lt_succ_self 1)
      refine ⟨h1, ((Bool.and_eq_true _ _).mp hm1).1, fun e he =>
        monotone_middle_not_sep M e.2 h0 h1 h2 ((Bool.and_eq_true _ _).mp hm0).1 ((Bool.and_eq_true _ _).mp hm2).1
          (fun h => Nat.ne_of_lt hlt01 (congrArg Fin.val h)) (fun h => Nat.ne_of_lt hlt12 (congrArg Fin.val h).symm)
          (Or.inr ⟨(family3_term_ladder_monotone k e he).2.1 h1 h2 (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm1).2) (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm2).2) hlt12,
                   (family3_term_ladder_monotone k e he).2.1 h0 h1 (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm0).2) (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm1).2) hlt01⟩)⟩
    -- Case 3: `3 ≤ cardBool MC`
    · by_cases hC3 : 3 ≤ cardBool MC
      · left
        let h0 := sortedTupleOfPred MC ⟨0, by omega⟩; let h1 := sortedTupleOfPred MC ⟨1, by omega⟩; let h2 := sortedTupleOfPred MC ⟨2, by omega⟩
        have hm0 := sortedTupleOfPred_mem MC ⟨0, by omega⟩; have hm1 := sortedTupleOfPred_mem MC ⟨1, by omega⟩; have hm2 := sortedTupleOfPred_mem MC ⟨2, by omega⟩
        have hlt01 := sortedTupleOfPred_strictMono MC ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
        have hlt12 := sortedTupleOfPred_strictMono MC ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.lt_succ_self 1)
        refine ⟨h1, ((Bool.and_eq_true _ _).mp hm1).1, fun e he =>
          monotone_middle_not_sep M e.2 h0 h1 h2 ((Bool.and_eq_true _ _).mp hm0).1 ((Bool.and_eq_true _ _).mp hm2).1
            (fun h => Nat.ne_of_lt hlt01 (congrArg Fin.val h)) (fun h => Nat.ne_of_lt hlt12 (congrArg Fin.val h).symm)
            (Or.inl ⟨(family3_term_ladder_monotone k e he).2.2 h0 h1 (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm0).2) (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm1).2) hlt01,
                     (family3_term_ladder_monotone k e he).2.2 h1 h2 (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm1).2) (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm2).2) hlt12⟩)⟩
      -- Case 4: `nA ≤ 2 ∧ nB ≤ 2 ∧ nC ≤ 2`!
      · have hA_le2 : cardBool MA ≤ 2 := by omega
        have hB_le2 : cardBool MB ≤ 2 := by omega
        have hC_le2 : cardBool MC ≤ 2 := by omega
        let nA := cardBool MA; let nB := cardBool MB; let nC := cardBool MC
        let bmask : Nat := sumFin 7 (fun q => if M (liftBaseParty k q) then 2 ^ q.val else 0)
        have hbmask_bit : ∀ q : Fin 7, bmask.testBit q.val = M (liftBaseParty k q) := by
          have hdec : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool) (q : Fin 7),
              (sumFin 7 (fun i : Fin 7 =>
                if (if i.val == 0 then c0 else if i.val == 1 then c1 else if i.val == 2 then c2
                    else if i.val == 3 then c3 else if i.val == 4 then c4 else if i.val == 5 then c5 else c6)
                then 2 ^ i.val else 0)).testBit q.val =
              (if q.val == 0 then c0 else if q.val == 1 then c1 else if q.val == 2 then c2
               else if q.val == 3 then c3 else if q.val == 4 then c4 else if q.val == 5 then c5 else c6) := by decide
          intro q
          have hsum_eq : bmask = sumFin 7 (fun i : Fin 7 =>
              if (if i.val == 0 then M (liftBaseParty k ⟨0, by decide⟩) else if i.val == 1 then M (liftBaseParty k ⟨1, by decide⟩)
                  else if i.val == 2 then M (liftBaseParty k ⟨2, by decide⟩) else if i.val == 3 then M (liftBaseParty k ⟨3, by decide⟩)
                  else if i.val == 4 then M (liftBaseParty k ⟨4, by decide⟩) else if i.val == 5 then M (liftBaseParty k ⟨5, by decide⟩)
                  else M (liftBaseParty k ⟨6, by decide⟩)) then 2 ^ i.val else 0) := by
            dsimp only [bmask]; apply sumFin_congr; intro ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | m + 7 => omega
          rw [hsum_eq, hdec]; rcases q with ⟨qv, hqv⟩; match qv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | m + 7 => omega
        have hbmask_lt : bmask < 128 := by
          have hdec : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool),
              sumFin 7 (fun i : Fin 7 =>
                if (if i.val == 0 then c0 else if i.val == 1 then c1 else if i.val == 2 then c2
                    else if i.val == 3 then c3 else if i.val == 4 then c4 else if i.val == 5 then c5 else c6)
                then 2 ^ i.val else 0) < 128 := by decide
          have hsum_eq : bmask = sumFin 7 (fun i : Fin 7 =>
              if (if i.val == 0 then M (liftBaseParty k ⟨0, by decide⟩) else if i.val == 1 then M (liftBaseParty k ⟨1, by decide⟩)
                  else if i.val == 2 then M (liftBaseParty k ⟨2, by decide⟩) else if i.val == 3 then M (liftBaseParty k ⟨3, by decide⟩)
                  else if i.val == 4 then M (liftBaseParty k ⟨4, by decide⟩) else if i.val == 5 then M (liftBaseParty k ⟨5, by decide⟩)
                  else M (liftBaseParty k ⟨6, by decide⟩)) then 2 ^ i.val else 0) := by
            dsimp only [bmask]; apply sumFin_congr; intro ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | m + 7 => omega
          rw [hsum_eq]; exact hdec _ _ _ _ _ _ _
        have hcard_split : cardBool M = popMask7Of3 bmask + nA + nB + nC := by
          let MBase : Fin (6 + k + 1) → Bool := fun p => M p && isBaseRole3 (partyRole3 k p)
          have hsum4 : cardBool M = cardBool MBase + nA + nB + nC := by
            dsimp only [nA, nB, nC]; unfold cardBool
            have hpt : ∀ p : Fin (6 + k + 1),
                (if M p then 1 else 0) = (((if MBase p then 1 else 0) + (if MA p then 1 else 0)) + (if MB p then 1 else 0)) + (if MC p then 1 else 0) := by
              intro p; dsimp only [MBase, MA, MB, MC]; unfold isBaseRole3 partyRole3
              by_cases hMp : M p = true
              · simp only [hMp, Bool.true_and, ↓reduceIte]
                by_cases h6 : p.val < 6
                · simp only [h6, ↓reduceDIte]
                  have hne6 : ((⟨p.val, by omega⟩ : Fin 10) == ⟨6, by decide⟩) = false := beq_false_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  have hne7 : ((⟨p.val, by omega⟩ : Fin 10) == ⟨7, by decide⟩) = false := beq_false_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  have hne8 : ((⟨p.val, by omega⟩ : Fin 10) == ⟨8, by decide⟩) = false := beq_false_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  rw [hne6, hne7, hne8]; simp
                · by_cases hlt : p.val < 6 + k
                  · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
                    cases ((p.val - 6) % 3 == 0) <;> cases ((p.val - 6) % 3 == 1) <;> decide
                  · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]; decide
              · have hMpf : M p = false := Bool.eq_false_iff.mpr hMp
                simp [hMpf]
            rw [sumFin_congr _ _ _ hpt, sumFin_add_nat, sumFin_add_nat, sumFin_add_nat]
          have hbase_eq : cardBool MBase = popMask7Of3 bmask := by
            have hinj7 := inj_of_strictMono (fun _ _ h => liftBaseParty_strictMono k h)
            have htm : MBase = fun p => tupleMask (liftBaseParty k) (fun _ => true) p && M p := by
              funext p; dsimp only [MBase]; unfold tupleMask isBaseRole3 partyRole3
              by_cases h6 : p.val < 6
              · have hs : sumFin 7 (fun i => if true && (liftBaseParty k i == p) then 1 else 0) = 1 := by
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
                rw [hs]; simp [h6]
              · by_cases hlt : p.val < 6 + k
                · have hs : sumFin 7 (fun i => if true && (liftBaseParty k i == p) then 1 else 0) = 0 := by
                    have hc : sumFin 7 (fun i => if true && (liftBaseParty k i == p) then 1 else 0) = sumFin 7 (fun _ => 0) := by
                      apply sumFin_congr; intro i
                      have hne : liftBaseParty k i ≠ p := by
                        intro heq; unfold liftBaseParty at heq
                        by_cases hi6 : i.val < 6 <;> (simp [hi6] at heq; have := congrArg (fun x : Fin (6 + k + 1) => x.val) heq; dsimp at this; omega)
                      simp only [beq_false_of_ne hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                    rw [hc, sumFin_zero]
                  rw [hs]; simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
                  cases ((p.val - 6) % 3 == 0) <;> cases ((p.val - 6) % 3 == 1) <;> cases M p <;> decide
                · have hpO : p = liftBaseParty k ⟨6, by decide⟩ := Fin.ext (by unfold liftBaseParty; simp; omega)
                  have hs : sumFin 7 (fun i => if true && (liftBaseParty k i == p) then 1 else 0) = 1 := by
                    have hc : sumFin 7 (fun i => if true && (liftBaseParty k i == p) then 1 else 0) =
                        sumFin 7 (fun i => if i == ⟨6, by decide⟩ then 1 else 0) := by
                      apply sumFin_congr; intro i
                      by_cases hi : i = ⟨6, by decide⟩
                      · subst hi; simp [hpO]
                      · have hne : liftBaseParty k i ≠ p := fun h => hi (hinj7 i ⟨6, by decide⟩ (h.trans hpO))
                        simp only [beq_false_of_ne hne, beq_false_of_ne hi, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                    rw [hc, sumFin_ite_eq ⟨6, by decide⟩ (fun _ => 1)]
                  rw [hs]; simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]; cases M p <;> decide
            rw [htm, cardBool_tupleMask_and (liftBaseParty k) hinj7 (fun _ => true) M]
            unfold popMask7Of3; apply sumFin_congr; intro q; rw [hbmask_bit q]; simp
          rw [hsum4, hbase_eq]
        -- Shared base-role equalities for `sub3BaseL`/`sub3BaseR`:
        have hBaseL_role : ∀ (i : Fin 10) (p : Fin (6 + k + 1)), sub3BaseL k i p = baseRole3L i (partyRole3 k p) := sub3BaseL_eq_baseRole3L k
        have hBaseR_role : ∀ (j : Fin 12) (p : Fin (6 + k + 1)), sub3BaseR k j p = baseRole3R j (partyRole3 k p) := sub3BaseR_eq_baseRole3R k
        have hBridgeOF3 : ∀ (M' : Fin (6 + k + 1) → Bool) (bmask' : Nat) (hSlot : Fin 13),
            (∀ q : Fin 7, bmask'.testBit q.val = M' (liftBaseParty k q)) →
            (∀ p : Fin (6 + k + 1), 6 ≤ p.val → p.val < 6 + k → M' p = M p) →
            ofNoSep3 bmask' nA nB nC hSlot = true →
            ∃ h : Fin (6 + k + 1), M' h = true ∧
              (∀ e ∈ termsL3 k ++ termsR3 k, isSeparating M' h e.2 = false) ∧
              (∀ hq : hSlot.val < 7, h = liftBaseParty k ⟨hSlot.val, hq⟩) :=
          fun M' bmask' hSlot hb'_bit hM'_lad hofOk =>
            family3_bridge_of k M M' bmask' hSlot hA_le2 hB_le2 hC_le2 hb'_bit hM'_lad hofOk
        -- Helper for `bmask + 16` when `bmask.testBit 4 = false`:
        have hM7_bits : ∀ (hbf4 : bmask.testBit 4 = false),
            M ⟨4, by omega⟩ = false ∧
            (∀ q : Fin 7, (bmask + 16).testBit q.val = (M (liftBaseParty k q) || (liftBaseParty k q == ⟨4, by omega⟩))) ∧
            (∀ p : Fin (6 + k + 1), 6 ≤ p.val → p.val < 6 + k → (M p || (p == ⟨4, by omega⟩)) = M p) := by
          intro hbf4
          have hM4f : M ⟨4, by omega⟩ = false := by
            have hb4 := hbmask_bit ⟨4, by decide⟩
            have h4eq : liftBaseParty k ⟨4, by decide⟩ = ⟨4, by omega⟩ := Fin.ext (by unfold liftBaseParty; simp)
            rw [h4eq] at hb4; rw [← hb4, hbf4]
          refine ⟨hM4f, ?_, ?_⟩
          · have hAll : allPow2 7 0 (fun bm =>
                if bm < 128 then
                  if !bm.testBit 4 then allFin 7 (fun q => (bm + 16).testBit q.val == (bm.testBit q.val || (q.val == 4))) else true
                else true) = true := by decide
            intro q
            have h1 := (allPow2_eq_true_iff 7 0 _).mp hAll bmask (Nat.zero_le _) hbmask_lt
            simp only [hbmask_lt, hbf4, ↓reduceIte, Bool.not_false] at h1
            rw [beq_iff_eq.mp (allFin_eq_true_iff.mp h1 q), hbmask_bit q]
            unfold liftBaseParty; by_cases hq6 : q.val < 6
            · simp only [hq6, ↓reduceDIte]
              by_cases hq4 : q.val = 4
              · have h1' : (⟨q.val, by omega⟩ : Fin (6 + k + 1)) = ⟨4, by omega⟩ := Fin.ext hq4; simp [hq4]
              · have h1' : (⟨q.val, by omega⟩ : Fin (6 + k + 1)) ≠ ⟨4, by omega⟩ := fun h => hq4 (congrArg Fin.val h)
                simp [beq_false_of_ne hq4, beq_false_of_ne h1']
            · have hq4 : q.val ≠ 4 := by omega
              have h1' : (⟨6 + k, by omega⟩ : Fin (6 + k + 1)) ≠ ⟨4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              simp [hq6, beq_false_of_ne hq4, beq_false_of_ne h1']
          · intro p h6 hlt
            have hne4 : p ≠ ⟨4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [beq_false_of_ne hne4]
        -- Query `checkOF3_all`:
        let code := bmask * 27 + nA * 9 + nB * 3 + nC
        have hcode_lt : code < 3456 := by dsimp [code, nA, nB, nC]; omega
        have hchk : checkOF3Code code = true := checkOF3_all code hcode_lt
        unfold checkOF3Code at hchk; dsimp only at hchk
        have hdiv27 : ∀ b x y z : Nat, x < 3 → y < 3 → z < 3 →
            (b * 27 + x * 9 + y * 3 + z) / 27 = b ∧
            ((b * 27 + x * 9 + y * 3 + z) % 27) / 9 = x ∧
            (((b * 27 + x * 9 + y * 3 + z) % 27) % 9) / 3 = y ∧
            ((b * 27 + x * 9 + y * 3 + z) % 27) % 3 = z := by omega
        have hdec27 := hdiv27 bmask nA nB nC (by omega) (by omega) (by omega)
        rw [show code / 27 = bmask from hdec27.1,
            show (code % 27) / 9 = nA from hdec27.2.1,
            show ((code % 27) % 9) / 3 = nB from hdec27.2.2.1,
            show (code % 27) % 3 = nC from hdec27.2.2.2] at hchk
        have hsz_eq : popMask7Of3 bmask + nA + nB + nC = cardBool M := hcard_split.symm
        have hsz_ok : (6 ≤ popMask7Of3 bmask + nA + nB + nC && (popMask7Of3 bmask + nA + nB + nC) % 2 == 0) = true := by
          rw [hsz_eq]; simp [hcard6, heven]
        change (if (6 ≤ popMask7Of3 bmask + nA + nB + nC && (popMask7Of3 bmask + nA + nB + nC) % 2 == 0) = true then _ else true) = true at hchk
        rw [hsz_ok] at hchk; simp only [↓reduceIte] at hchk
        -- Split on `pickHeavy3OF bmask nA nB nC`: `< 13` (order-free M), `= 13` (order-free flower7), `= 14` (16 fallback triples)!
        by_cases hch13 : pickHeavy3OF bmask nA nB nC < 13
        · simp only [hch13, ↓reduceDIte] at hchk
          left
          rcases hBridgeOF3 M bmask ⟨pickHeavy3OF bmask nA nB nC, hch13⟩ hbmask_bit (fun _ _ _ => rfl) hchk with ⟨h, hMh, hns, _⟩
          exact ⟨h, hMh, hns⟩
        · simp only [hch13, ↓reduceDIte] at hchk
          by_cases hch_eq13 : pickHeavy3OF bmask nA nB nC = 13
          · have hb13 : (pickHeavy3OF bmask nA nB nC == 13) = true := beq_iff_eq.mpr hch_eq13
            rw [hb13] at hchk; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨hsz6, hnot4⟩, hof7⟩
            have hM6 : cardBool M = 6 := hcard_split.trans hsz6
            have hbf4 : bmask.testBit 4 = false := by
              cases h : bmask.testBit 4
              · rfl
              · rw [h] at hnot4; exact absurd hnot4 (by decide)
            rcases hM7_bits hbf4 with ⟨hM4f, hbit7, hlad7⟩
            rcases hBridgeOF3 (fun p => M p || (p == ⟨4, by omega⟩)) (bmask + 16) ⟨4, by decide⟩ hbit7 hlad7 hof7 with ⟨h, _, hns7, hEq4⟩
            have hh4 : h = ⟨4, by omega⟩ := (hEq4 (by decide)).trans (Fin.ext (by unfold liftBaseParty; simp))
            right; refine ⟨hM6, hM4f, ?_⟩; rw [hh4] at hns7; exact hns7
          · have hb13f : (pickHeavy3OF bmask nA nB nC == 13) = false := beq_false_of_ne hch_eq13
            rw [hb13f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases hch_eq14 : pickHeavy3OF bmask nA nB nC = 14
            · have hb14 : (pickHeavy3OF bmask nA nB nC == 14) = true := beq_iff_eq.mpr hch_eq14
              rw [hb14] at hchk; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
              rcases hchk with ⟨hsz6, hsome⟩
              have hM6 : cardBool M = 6 := hcard_split.trans hsz6
              cases hfb : fallbackTripleIdx3 bmask nA nB nC with
              | none => simp [hfb] at hsome
              | some idx =>
                -- Verify `fallbackTripleSpec3 idx = (bmask, nA, nB, nC)`!
                have hspec : fallbackTripleSpec3 idx = (bmask, nA, nB, nC) :=
                  fallbackTripleSpec3_of_idx bmask nA nB nC idx hfb
                let m := nA + nB + nC
                let MLad : Fin (6 + k + 1) → Bool := fun p =>
                  M p && (partyRole3 k p == ⟨6, by decide⟩ || partyRole3 k p == ⟨7, by decide⟩ || partyRole3 k p == ⟨8, by decide⟩)
                have hMLad_card : cardBool MLad = m := by
                  have hadd : cardBool MLad = nA + nB + nC := by
                    dsimp only [nA, nB, nC]; unfold cardBool
                    have hpt : ∀ p : Fin (6 + k + 1),
                        (if MLad p then 1 else 0) = ((if MA p then 1 else 0) + (if MB p then 1 else 0)) + (if MC p then 1 else 0) := by
                      intro p; dsimp only [MLad, MA, MB, MC]
                      by_cases hMp : M p = true
                      · simp only [hMp, Bool.true_and]
                        by_cases h6 : partyRole3 k p = ⟨6, by decide⟩
                        · have hne7 : partyRole3 k p ≠ ⟨7, by decide⟩ := fun h => by rw [h6] at h; exact absurd h (by decide)
                          have hne8 : partyRole3 k p ≠ ⟨8, by decide⟩ := fun h => by rw [h6] at h; exact absurd h (by decide)
                          simp [h6]
                        · by_cases h7 : partyRole3 k p = ⟨7, by decide⟩
                          · have hne8 : partyRole3 k p ≠ ⟨8, by decide⟩ := fun h => by rw [h7] at h; exact absurd h (by decide)
                            simp [h7]
                          · simp only [beq_false_of_ne h6, beq_false_of_ne h7, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                      · have hMpf : M p = false := Bool.eq_false_iff.mpr hMp
                        simp [hMpf]
                    rw [sumFin_congr _ _ _ hpt, sumFin_add_nat, sumFin_add_nat]
                  exact hadd
                have hm_le6 : m ≤ 6 := by omega
                let ladDigit (i : Fin (cardBool MLad)) : Nat :=
                  let r := (partyRole3 k (sortedTupleOfPred MLad i)).val
                  if r == 6 then 0 else if r == 7 then 1 else 2
                let lcode : Nat := sumFin (cardBool MLad) (fun i => ladDigit i * 3 ^ i.val)
                let abits : Nat := sumFin (cardBool MLad) (fun i =>
                  if adjBC3 (sortedTupleOfPred MLad) i then 2 ^ i.val else 0)
                have hlad_lt3 : ∀ i : Fin (cardBool MLad), ladDigit i < 3 := fun i => by
                  dsimp only [ladDigit]; split; decide; split; decide; decide
                have hlcode_lt : lcode < 3 ^ m := by
                  rw [← hMLad_card]; exact sumFin_base3_lt (cardBool MLad) ladDigit hlad_lt3
                have hdigit_eq : ∀ i : Fin (cardBool MLad), digit3 lcode i.val = ladDigit i :=
                  sumFin_base3_digit (cardBool MLad) ladDigit hlad_lt3
                have habits_bit : ∀ i : Fin (cardBool MLad), abits.testBit i.val = adjBC3 (sortedTupleOfPred MLad) i :=
                  sumFin_base2_testBit (cardBool MLad) (fun j => adjBC3 (sortedTupleOfPred MLad) j)
                have habits_lt : abits < (if m == 0 then 1 else 2 ^ (m - 1)) := by
                  cases hm_z : cardBool MLad with
                  | zero =>
                    have hm0 : m = 0 := by omega
                    rw [hm0]; dsimp only [abits]; rw [sumFin_cast_eq hm_z]; simp [sumFin]
                  | succ m' =>
                    have hne0 : (m == 0) = false := beq_false_of_ne (by omega)
                    have hsub : m - 1 = m' := by omega
                    rw [hne0, hsub]; simp only [Bool.false_eq_true, ↓reduceIte]
                    dsimp only [abits]; rw [sumFin_cast_eq hm_z]
                    apply sumFin_base2_lt_last_false m' (fun i => adjBC3 (sortedTupleOfPred MLad) ⟨i.val, by omega⟩)
                    unfold adjBC3; have hnl : ¬ (m' + 1 < cardBool MLad) := by omega
                    simp [Fin.last, hnl]
                have habits_lt32 : abits < 32 := by
                  have hlim_le : (if m == 0 then 1 else 2 ^ (m - 1)) ≤ 32 := by
                    match m with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide | _ + 7 => omega
                  omega
                have hcnt_d : ∀ (d : Nat) (rTarget : Fin 10) (MSub : Fin (6 + k + 1) → Bool),
                    (MSub = fun p => M p && (partyRole3 k p == rTarget)) →
                    ((d = 0 ∧ rTarget = ⟨6, by decide⟩) ∨ (d = 1 ∧ rTarget = ⟨7, by decide⟩) ∨ (d = 2 ∧ rTarget = ⟨8, by decide⟩)) →
                    fbCountDigit3 lcode m d = cardBool MSub := by
                  intro d rTarget MSub hMSub hd_spec
                  unfold fbCountDigit3
                  have hcast : sumFin m (fun i => if digit3 lcode i.val == d then 1 else 0) =
                      sumFin (cardBool MLad) (fun i => if digit3 lcode i.val == d then 1 else 0) := by rw [hMLad_card]
                  rw [hcast]
                  have hcongr : sumFin (cardBool MLad) (fun i => if digit3 lcode i.val == d then 1 else 0) =
                      sumFin (cardBool MLad) (fun i => if MSub (sortedTupleOfPred MLad i) then 1 else 0) := by
                    apply sumFin_congr; intro i; rw [hdigit_eq i]; dsimp only [ladDigit]
                    have hmL := sortedTupleOfPred_mem MLad i
                    have hMp := ((Bool.and_eq_true _ _).mp hmL).1
                    have h678 := ((Bool.and_eq_true _ _).mp hmL).2
                    rw [hMSub]; simp only [hMp, Bool.true_and]
                    exact fin10_digit_match (partyRole3 k (sortedTupleOfPred MLad i)) rTarget d h678 hd_spec
                  rw [hcongr]
                  have hinjL := inj_of_strictMono (sortedTupleOfPred_strictMono MLad)
                  have h1 := cardBool_tupleMask_and (sortedTupleOfPred MLad) hinjL (fun _ => true) MSub
                  rw [tupleMask_sortedTupleOfPred] at h1
                  have hsub_eq : (fun p => MLad p && MSub p) = MSub := by
                    funext p; dsimp only [MLad]; rw [hMSub]; dsimp only
                    rcases hd_spec with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                      (cases M p <;> cases (partyRole3 k p == ⟨6, by decide⟩) <;> cases (partyRole3 k p == ⟨7, by decide⟩) <;> cases (partyRole3 k p == ⟨8, by decide⟩) <;> rfl)
                  rw [hsub_eq] at h1; rw [h1]; unfold cardBool; simp
                have hcntA := hcnt_d 0 ⟨6, by decide⟩ MA rfl (Or.inl ⟨rfl, rfl⟩)
                have hcntB := hcnt_d 1 ⟨7, by decide⟩ MB rfl (Or.inr (Or.inl ⟨rfl, rfl⟩))
                have hcntC := hcnt_d 2 ⟨8, by decide⟩ MC rfl (Or.inr (Or.inr ⟨rfl, rfl⟩))
                have hadjVal : fbAdjValid3 lcode abits m = true := by
                  unfold fbAdjValid3; rw [allFin_eq_true_iff]; intro i
                  by_cases hlt : i.val + 1 < m
                  · simp only [hlt, ↓reduceIte]
                    let i0 : Fin (cardBool MLad) := ⟨i.val, by omega⟩
                    let i1 : Fin (cardBool MLad) := ⟨i.val + 1, by omega⟩
                    have hbi := habits_bit i0; dsimp [i0] at hbi; rw [hbi]
                    cases ha : adjBC3 (sortedTupleOfPred MLad) i0
                    · simp
                    · simp only [↓reduceIte]
                      unfold adjBC3 at ha
                      have hlt' : i0.val + 1 < cardBool MLad := by dsimp [i0]; omega
                      simp only [hlt', ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at ha
                      have hd0 := hdigit_eq i0; have hd1 := hdigit_eq i1
                      dsimp [i0, i1, ladDigit] at hd0 hd1 ha
                      rw [hd0, hd1, ha.1.1, ha.1.2]; decide
                  · simp [hlt]
                have hfb_ok : checkFBOneTriple idx lcode = true :=
                  checkFB3_all idx lcode (by rw [hspec]; exact hlcode_lt)
                unfold checkFBOneTriple at hfb_ok; rw [hspec] at hfb_ok; dsimp only at hfb_ok
                have hcondL : (lcode < 3 ^ m && fbCountDigit3 lcode m 0 == nA && fbCountDigit3 lcode m 1 == nB && fbCountDigit3 lcode m 2 == nC) = true := by
                  simp [hlcode_lt, hcntA, hcntB, hcntC, nA, nB, nC]
                change (if (lcode < 3 ^ m && fbCountDigit3 lcode m 0 == nA && fbCountDigit3 lcode m 1 == nB && fbCountDigit3 lcode m 2 == nC) = true then _ else true) = true at hfb_ok
                rw [hcondL] at hfb_ok; simp only [↓reduceIte] at hfb_ok
                have hfb_ab := allFin_eq_true_iff.mp hfb_ok ⟨abits, habits_lt32⟩
                have hcondA : (abits < (if m == 0 then 1 else 2 ^ (m - 1)) && fbAdjValid3 lcode abits m) = true := by
                  rw [decide_eq_true habits_lt, hadjVal]; rfl
                dsimp only at hfb_ab
                change (if (abits < (if m == 0 then 1 else 2 ^ (m - 1)) && fbAdjValid3 lcode abits m) = true then _ else true) = true at hfb_ab
                rw [hcondA] at hfb_ab; simp only [↓reduceIte] at hfb_ab
                -- Split on `pickHeavy3FB idx lcode abits`: `< 6` vs `== 6` using top-level `family3_bridge_fb`:
                by_cases hch6 : pickHeavy3FB idx lcode abits < 6
                · simp only [hch6, ↓reduceIte] at hfb_ab
                  left
                  rcases family3_bridge_fb k M M bmask m lcode abits (pickHeavy3FB idx lcode abits) hMLad_card hdigit_eq habits_bit hbmask_bit (fun _ _ _ => rfl) hfb_ab with ⟨h, hMh, hns, _⟩
                  exact ⟨h, hMh, hns⟩
                · simp only [hch6, ↓reduceIte] at hfb_ab
                  by_cases hch_eq6 : pickHeavy3FB idx lcode abits = 6
                  · have hb6 : (pickHeavy3FB idx lcode abits == 6) = true := beq_iff_eq.mpr hch_eq6
                    rw [hb6] at hfb_ab; simp only [↓reduceIte, Bool.and_eq_true] at hfb_ab
                    rcases hfb_ab with ⟨hnot4_bit, hnoSep7⟩
                    have hbf4 : bmask.testBit 4 = false := by
                      cases h : bmask.testBit 4
                      · rfl
                      · rw [h] at hnot4_bit; exact absurd hnot4_bit (by decide)
                    rcases hM7_bits hbf4 with ⟨hM4f, hbit7, hlad7⟩
                    let M7 : Fin (6 + k + 1) → Bool := fun p => M p || (p == ⟨4, by omega⟩)
                    let h4Idx := sumFin 4 (fun q => if bmask.testBit q.val then 1 else 0)
                    rcases family3_bridge_fb k M M7 (bmask + 16) m lcode abits h4Idx hMLad_card hdigit_eq habits_bit hbit7 hlad7 hnoSep7 with ⟨h, _, hns7, hEqSort⟩
                    have hcardM7 : cardBool M7 = 7 := by
                      have hsp : cardBool M7 = cardBool M + 1 := by
                        unfold cardBool
                        have hpt : ∀ p, (if M7 p then 1 else 0) = (if M p then 1 else 0) + (if p == ⟨4, by omega⟩ then 1 else 0) := by
                          intro p; dsimp only [M7]; by_cases hp4 : p = ⟨4, by omega⟩; subst hp4; simp [hM4f]; simp [beq_false_of_ne hp4]
                        rw [sumFin_congr _ _ _ hpt, sumFin_add_nat, sumFin_ite_eq ⟨4, by omega⟩ (fun _ => 1)]
                      omega
                    have hh4_lt : h4Idx < cardBool M7 := by
                      have hle4 : h4Idx ≤ 4 := by
                        dsimp only [h4Idx]; have hgen : ∀ (n : Nat) (f : Fin n → Bool), sumFin n (fun q => if f q then 1 else 0) ≤ n := by
                          intro n; induction n with | zero => intro _; exact Nat.le_refl 0 | succ n' ih => intro f; simp only [sumFin]; have := ih (fun q => f q.castSucc); cases f (Fin.last n') <;> simp <;> omega
                        exact hgen 4 _
                      omega
                    have hsort_eq4 : sortedTupleOfPred M7 ⟨h4Idx, hh4_lt⟩ = ⟨4, by omega⟩ := by
                      have hmem4 : M7 ⟨4, by omega⟩ = true := by dsimp only [M7]; simp
                      rcases (mem_sortedTupleOfPred_iff M7 ⟨4, by omega⟩).mp hmem4 with ⟨idx4, hidx4⟩
                      have hidx4_eq : idx4.val = h4Idx := by
                        have hlt4_card : cardBool (fun p : Fin (6 + k + 1) => M7 p && decide (p.val < 4)) = h4Idx := by
                          have hinj4 : ∀ a b : Fin 4, (⟨a.val, by omega⟩ : Fin (6 + k + 1)) = ⟨b.val, by omega⟩ → a = b := fun a b h => Fin.ext (congrArg (fun x : Fin (6 + k + 1) => x.val) h)
                          have htm : (fun p : Fin (6 + k + 1) => M7 p && decide (p.val < 4)) =
                              fun p => tupleMask (fun q : Fin 4 => ⟨q.val, by omega⟩) (fun _ => true) p && M7 p := by
                            funext p; unfold tupleMask
                            by_cases hp4 : p.val < 4
                            · have hs : sumFin 4 (fun i => if true && ((⟨i.val, by omega⟩ : Fin (6 + k + 1)) == p) then 1 else 0) = 1 := by
                                have hc : sumFin 4 (fun i => if true && ((⟨i.val, by omega⟩ : Fin (6 + k + 1)) == p) then 1 else 0) =
                                    sumFin 4 (fun i => if i == ⟨p.val, hp4⟩ then 1 else 0) := by
                                  apply sumFin_congr; intro i
                                  by_cases hi : i = ⟨p.val, hp4⟩; subst hi; simp
                                  have hne : (⟨i.val, by omega⟩ : Fin (6 + k + 1)) ≠ p := fun h => hi (Fin.ext (congrArg (fun x : Fin (6 + k + 1) => x.val) h))
                                  simp only [beq_false_of_ne hne, beq_false_of_ne hi, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                                rw [hc, sumFin_ite_eq ⟨p.val, hp4⟩ (fun _ => 1)]
                              rw [hs]; simp [hp4]
                            · have hs : sumFin 4 (fun i => if true && ((⟨i.val, by omega⟩ : Fin (6 + k + 1)) == p) then 1 else 0) = 0 := by
                                have hc : sumFin 4 (fun i => if true && ((⟨i.val, by omega⟩ : Fin (6 + k + 1)) == p) then 1 else 0) = sumFin 4 (fun _ => 0) := by
                                  apply sumFin_congr; intro i; have hne : (⟨i.val, by omega⟩ : Fin (6 + k + 1)) ≠ p := fun h => by have := congrArg (fun x : Fin (6 + k + 1) => x.val) h; dsimp at this; omega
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
                          have hne4 : (⟨q.val, by omega⟩ : Fin (6 + k + 1)) ≠ ⟨4, by omega⟩ := fun h => by have := congrArg (fun x : Fin (6 + k + 1) => x.val) h; dsimp at this; omega
                          dsimp only [M7]; simp [beq_false_of_ne hne4, hbmq]
                        have hlt4_idx : cardBool (fun p : Fin (6 + k + 1) => M7 p && decide (p.val < 4)) = idx4.val := by
                          have hinj7 := inj_of_strictMono (sortedTupleOfPred_strictMono M7)
                          have h1 := cardBool_tupleMask_and (sortedTupleOfPred M7) hinj7 (fun _ => true) (fun p => decide (p.val < 4))
                          rw [tupleMask_sortedTupleOfPred] at h1; rw [h1]
                          have hterm : ∀ i : Fin (cardBool M7),
                              (if true && decide ((sortedTupleOfPred M7 i).val < 4) then 1 else 0) = if i.val < idx4.val then 1 else 0 := by
                            intro i; by_cases hi : i.val < idx4.val
                            · have hlt := sortedTupleOfPred_strictMono M7 i idx4 hi; rw [hidx4] at hlt; simp [hi, hlt]
                            · have hge : ¬ ((sortedTupleOfPred M7 i).val < 4) := by
                                by_cases heq : i.val = idx4.val; have : i = idx4 := Fin.ext heq; subst this; rw [hidx4]; simp
                                have hgt := sortedTupleOfPred_strictMono M7 idx4 i (by omega); rw [hidx4] at hgt; dsimp at hgt; omega
                              simp [hi, hge]
                          rw [sumFin_congr _ _ _ hterm]
                          have hsum_lt : ∀ (n m0 : Nat), m0 ≤ n → sumFin n (fun i : Fin n => if i.val < m0 then 1 else 0) = m0 := by
                            intro n; induction n with | zero => intro m0 hm0; simp [sumFin]; omega | succ n' ihn =>
                              intro m0 hm0; simp only [sumFin, Fin.val_castSucc, Fin.val_last]
                              by_cases hm : m0 ≤ n'
                              · have hnot : ¬ (n' < m0) := (by omega); simp [hnot, ihn m0 hm]
                              · have hmeq : m0 = n' + 1 := (by omega); subst hmeq
                                have hall : sumFin n' (fun i : Fin n' => if i.val < n' + 1 then 1 else 0) = sumFin n' (fun i : Fin n' => if i.val < n' then 1 else 0) := by
                                  apply sumFin_congr; intro i; have := i.isLt; simp [this, Nat.lt_succ_of_lt this]
                                rw [hall, ihn n' (Nat.le_refl _)]; simp
                          exact hsum_lt (cardBool M7) idx4.val (Nat.le_of_lt idx4.isLt)
                        omega
                      have heqFin : (⟨h4Idx, hh4_lt⟩ : Fin (cardBool M7)) = idx4 := Fin.ext hidx4_eq.symm
                      rw [heqFin, hidx4]
                    have hh_eq4 : h = ⟨4, by omega⟩ := (hEqSort hh4_lt).trans hsort_eq4
                    right; refine ⟨hM6, hM4f, ?_⟩; dsimp only [M7] at hns7; rw [hh_eq4] at hns7; exact hns7
                  · simp [beq_false_of_ne hch_eq6] at hfb_ab
            · simp [beq_false_of_ne hch_eq14] at hchk

theorem family3_evenParity_cardGe6 (k : Nat)
    (D : (Fin (6 + k) → Bool) → Int)
    (hbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (hsat : ∀ w : Fin (6 + k + 1) → Nat,
      evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
      evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0)
    (hcard4 : ∀ M : Fin (6 + k + 1) → Bool, cardBool M = 4 → evalPhys D (evenParityInt M) = 0) :
    ∀ M : Fin (6 + k + 1) → Bool, 6 ≤ cardBool M → cardBool M % 2 = 0 →
      evalPhys D (evenParityInt M) = 0 := by
  have hcard2 : ∀ S : Fin (6 + k + 1) → Bool, cardBool S = 2 → evalPhys D (evenParityInt S) = 0 := by
    intro S hS2
    let u := sortedTupleOfPred S ⟨0, by omega⟩; let v := sortedTupleOfPred S ⟨1, by omega⟩
    have hne : u ≠ v := fun h => Nat.ne_of_lt (sortedTupleOfPred_strictMono S ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one) (congrArg Fin.val h)
    have hpw : evenParityInt S = fun X => Int.ofNat (boolDist (X u) (X v)) := by
      funext X; unfold evenParityInt evenParityNat
      have h1 := cardBool_tupleMask_and (sortedTupleOfPred S) (inj_of_strictMono (sortedTupleOfPred_strictMono S)) (fun _ => true) X
      rw [tupleMask_sortedTupleOfPred] at h1; rw [h1]
      have h2 : ∀ (n : Nat) (hn : n = 2) (f : Fin n → Nat), sumFin n f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
        intro n hn f; subst hn; simp [sumFin]
      rw [h2 (cardBool S) hS2]; unfold boolDist; simp [u, v]; cases X u <;> cases X v <;> rfl
    rw [hpw]; exact hbell u v hne
  have hlt6 : ∀ S : Fin (6 + k + 1) → Bool, 2 ≤ cardBool S → cardBool S < 6 → cardBool S % 2 = 0 →
      evalPhys D (evenParityInt S) = 0 := by
    intro S h2 h6 hev; have : cardBool S = 2 ∨ cardBool S = 4 := by omega
    rcases this with h | h; exact hcard2 S h; exact hcard4 S h
  have hcard6_has4 : ∀ M : Fin (6 + k + 1) → Bool, cardBool M = 6 → M ⟨4, by omega⟩ = true →
      evalPhys D (evenParityInt M) = 0 := by
    intro M h6 hM4
    rcases family3_zero_sep_exists k M (by omega) (by omega) with ⟨h, hMh, hns⟩ | ⟨_, hfalse, _⟩
    · apply evalPhys_evenParity_flower2p_step D hbell M h hMh (by omega) (by omega)
      · apply hsat
        exact flower_zero_sep_saturates (termsL3 k) (termsR3 k)
          (family3_purifier_false k).1 (family3_purifier_false k).2
          (physNetCoeff3 k) (evalPhys_physNetCoeff3 k) (family3_superbalanced k)
          M h hMh (by omega) (fun e he => hns e (List.mem_append_left _ he)) (fun e he => hns e (List.mem_append_right _ he))
      · intro S h2 hlt hev; exact hlt6 S h2 (by omega) hev
    · rw [hM4] at hfalse; contradiction
  have hcard6 : ∀ M : Fin (6 + k + 1) → Bool, cardBool M = 6 → evalPhys D (evenParityInt M) = 0 := by
    intro M h6
    rcases family3_zero_sep_exists k M (by omega) (by omega) with ⟨h, hMh, hns⟩ | ⟨_, hM4f, hns7⟩
    · apply evalPhys_evenParity_flower2p_step D hbell M h hMh (by omega) (by omega)
      · apply hsat
        exact flower_zero_sep_saturates (termsL3 k) (termsR3 k)
          (family3_purifier_false k).1 (family3_purifier_false k).2
          (physNetCoeff3 k) (evalPhys_physNetCoeff3 k) (family3_superbalanced k)
          M h hMh (by omega) (fun e he => hns e (List.mem_append_left _ he)) (fun e he => hns e (List.mem_append_right _ he))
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
        exact flower_zero_sep_saturates (termsL3 k) (termsR3 k)
          (family3_purifier_false k).1 (family3_purifier_false k).2
          (physNetCoeff3 k) (evalPhys_physNetCoeff3 k) (family3_superbalanced k)
          (fun p => M p || (p == ⟨4, by omega⟩)) ⟨4, by omega⟩ (by simp) hM7_card
          (fun e he => hns7 e (List.mem_append_left _ he)) (fun e he => hns7 e (List.mem_append_right _ he))
      · exact hlt6
      · exact hcard6_has4
  have hStrong : ∀ (n : Nat) (M : Fin (6 + k + 1) → Bool),
      cardBool M ≤ n → 2 ≤ cardBool M → cardBool M % 2 = 0 → evalPhys D (evenParityInt M) = 0 := by
    intro n; induction n with
    | zero => intro M hle h2 _; omega
    | succ n' ih =>
      intro M hle h2 hev
      by_cases hlt : cardBool M ≤ n'
      · exact ih M hlt h2 hev
      · by_cases hlt6' : cardBool M < 6
        · exact hlt6 M h2 hlt6' hev
        · by_cases heq6 : cardBool M = 6
          · exact hcard6 M heq6
          · rcases family3_zero_sep_exists k M (by omega) hev with ⟨h, hMh, hns⟩ | ⟨h6, _, _⟩
            · apply evalPhys_evenParity_flower2p_step D hbell M h hMh (by omega) hev
              · apply hsat
                exact flower_zero_sep_saturates (termsL3 k) (termsR3 k)
                  (family3_purifier_false k).1 (family3_purifier_false k).2
                  (physNetCoeff3 k) (evalPhys_physNetCoeff3 k) (family3_superbalanced k)
                  M h hMh (by omega) (fun e he => hns e (List.mem_append_left _ he)) (fun e he => hns e (List.mem_append_right _ he))
              · intro S hS2 hSlt hSev; exact ih S (by omega) hS2 hSev
            · omega
  intro M h6 hev; exact hStrong (cardBool M) M (Nat.le_refl _) (by omega) hev

/-! ## 6. Main All-`k` Facetness, Conical Indecomposability, and No Two-Stage `l1` Split -/

theorem family3_hyperplane_unique (k : Nat)
    (D : (Fin (6 + k) → Bool) → Int)
    (hD0 : D (fun _ => false) = 0)
    (hsat : ∀ w : Fin (6 + k + 1) → Nat,
      evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
      evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0) :
    ∀ A : Fin (6 + k) → Bool, D A = D (primSub3 k) * physNetCoeff3 k A := by
  let anchorM := liftBasePred k (baseG1Pred42 baseG1AnchorIdx)
  let c : Int := evalPhys D (evenParityInt anchorM)
  let R : (Fin (6 + k) → Bool) → Int := fun A => 4 * D A + c * physNetCoeff3 k A
  have hR0 : R (fun _ => false) = 0 := by dsimp only [R]; rw [hD0, physNetCoeff3_empty]; simp
  have hRsat : ∀ w : Fin (6 + k + 1) → Nat,
      evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
      evalPhys R (fun X => Int.ofNat (starEntropy w X)) = 0 := by
    intro w hw; dsimp only [R]; rw [evalPhys_add_left_fn, evalPhys_smul_left_fn, evalPhys_smul_left_fn, hsat w hw, hw]; simp
  have hRbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys R (fun X => Int.ofNat (boolDist (X u) (X v))) = 0 := by
    intro u v hne
    have hconv : (fun X => Int.ofNat (boolDist (X u) (X v))) = fun X => Int.ofNat (starEntropy (wBellPair u v) X) := by
      funext X; rw [starEntropy_wBellPair hne X]
    rw [hconv]; apply hRsat; rw [← hconv]; exact family3_superbalanced k u v hne
  have hRanchor : evalPhys R (evenParityInt anchorM) = 0 := by
    dsimp only [R]; rw [evalPhys_add_left_fn, evalPhys_smul_left_fn, evalPhys_smul_left_fn, family3_anchor_val k]; dsimp only [c]; omega
  have hRcard4 := family3_evenParity_card4 k R hRbell hRsat hRanchor
  have hRcardGe6 := family3_evenParity_cardGe6 k R hRbell hRsat hRcard4
  have hReven : ∀ M : Fin (6 + k + 1) → Bool, 2 ≤ cardBool M → cardBool M % 2 = 0 → evalPhys R (evenParityInt M) = 0 := by
    intro M h2 hev
    by_cases hM2 : cardBool M = 2
    · let u := sortedTupleOfPred M ⟨0, by omega⟩; let v := sortedTupleOfPred M ⟨1, by omega⟩
      have hne : u ≠ v := fun h => Nat.ne_of_lt (sortedTupleOfPred_strictMono M ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one) (congrArg Fin.val h)
      have hpw : evenParityInt M = fun X => Int.ofNat (boolDist (X u) (X v)) := by
        funext X; unfold evenParityInt evenParityNat
        have h1 := cardBool_tupleMask_and (sortedTupleOfPred M) (inj_of_strictMono (sortedTupleOfPred_strictMono M)) (fun _ => true) X
        rw [tupleMask_sortedTupleOfPred] at h1; rw [h1]
        have h2s : ∀ (n : Nat) (hn : n = 2) (f : Fin n → Nat), sumFin n f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
          intro n hn f; subst hn; simp [sumFin]
        rw [h2s (cardBool M) hM2]; unfold boolDist; simp [u, v]; cases X u <;> cases X v <;> rfl
      rw [hpw]; exact hRbell u v hne
    · by_cases hM4 : cardBool M = 4
      · exact hRcard4 M hM4
      · exact hRcardGe6 M (by omega) hev
  have hRzero := phys_functional_eq_zero_of_evenParity_zero R hR0 hReven
  have hc_eq : c = -(4 * D (primSub3 k)) := by
    have hp := hRzero (primSub3 k); dsimp only [R] at hp; rw [physNetCoeff3_primSub3 k] at hp; omega
  intro A
  have hA := hRzero A; dsimp only [R] at hA; rw [hc_eq] at hA
  have h1 : -(4 * D (primSub3 k)) * physNetCoeff3 k A = -(4 * (D (primSub3 k) * physNetCoeff3 k A)) := by
    rw [Int.neg_mul, Int.mul_assoc]
  omega

/-- **Main Theorem 2 (All-`N` Superbalanced Facetness of `k24_3ladder_G1`):**
    For EVERY `k : Nat` (`N = 6 + k ≥ 6`), `k24_3ladder_G1` is a valid (over `RatWeight` and `Nat`),
    superbalanced, primitive (`gcd = 1`), `nnz = 22 + 2k` facet of the `N`-party holographic entropy cone
    whose hyperplane is uniquely spanned by its saturating positive-weight star graphs, strictly positive
    on `posStar3 k`, and bounded by `K(4) ≤ 4`. -/
theorem family3_is_facet (k : Nat) :
    (∀ {V : Nat} (edges : List (Fin V × Fin V × RatWeight)),
      (∀ e ∈ edges, (0 : RatWeight) ≤ e.2.2) →
      ∀ bdyRegion : Fin V → Option (Fin (6 + k + 1)),
        closedFormRHS3 k (minCutEntropy edges bdyRegion) ≤
          closedFormLHS3 k (minCutEntropy edges bdyRegion)) ∧
    (∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (boolDist (X u) (X v))) = 0) ∧
    (((termsL3 k ++ termsR3 k).map Prod.snd).Nodup ∧
     ((termsL3 k ++ termsR3 k).map Prod.snd).length = 22 + 2 * k ∧
     ∀ d : Int, (∀ A, d ∣ physNetCoeff3 k A) → d = 1 ∨ d = -1) ∧
    (evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy (posStar3 k) X)) = 4) ∧
    (∀ D : (Fin (6 + k) → Bool) → Int, D (fun _ => false) = 0 →
      (∀ w : Fin (6 + k + 1) → Nat,
        evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
        evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0) →
      ∀ A, D A = D (primSub3 k) * physNetCoeff3 k A) :=
  ⟨fun edges hw bdy => family3_valid_rat k edges hw bdy,
   family3_superbalanced k,
   ⟨(family3_terms_pairwise_distinct k).1, (family3_terms_pairwise_distinct k).2, family3_primitive k⟩,
   family3_strict_pos_witness k,
   family3_hyperplane_unique k⟩

theorem family3_conically_indecomposable (k : Nat)
    (Q1 Q2 : (Fin (6 + k) → Bool) → Int)
    (hsum : ∀ A, physNetCoeff3 k A = Q1 A + Q2 A)
    (h01 : Q1 (fun _ => false) = 0) (h02 : Q2 (fun _ => false) = 0)
    (hnn1 : ∀ w : Fin (6 + k + 1) → Nat, 0 ≤ evalPhys Q1 (fun X => Int.ofNat (starEntropy w X)))
    (hnn2 : ∀ w : Fin (6 + k + 1) → Nat, 0 ≤ evalPhys Q2 (fun X => Int.ofNat (starEntropy w X))) :
    ∃ c1 c2 : Int, c1 + c2 = 1 ∧
      (∀ A, Q1 A = c1 * physNetCoeff3 k A) ∧ (∀ A, Q2 A = c2 * physNetCoeff3 k A) :=
  facet_conical_indecomposable (physNetCoeff3 k) (primSub3 k) (physNetCoeff3_primSub3 k)
    (fun D hD0 hsat => ⟨D (primSub3 k), family3_hyperplane_unique k D hD0 hsat⟩)
    Q1 Q2 hsum h01 h02 hnn1 hnn2

theorem family3_no_l1_split (k : Nat) {L1 K R1 L2 R2 : Nat}
    (wL1 : Fin L1 → Nat) (wC : Fin K → Nat) (wR1 : Fin R1 → Nat)
    (wL2 : Fin L2 → Nat) (wR2 : Fin R2 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (subL1 : Fin L1 → (Fin (6 + k + 1) → Bool))
    (subL2 : Fin L2 → (Fin (6 + k + 1) → Bool))
    (hsplit : FeedForwardSplit wL1 wC wR1 wL2 wR2 f1 f2 subL1 subL2)
    (hQ_eq : ∀ A, physNetCoeff3 k A = ffQTot wL1 wR1 wL2 wR2 f1 f2 subL1 subL2 A) :
    (∀ A, ffQ1 wL1 wC wR1 f1 subL1 A = 0) ∨
    (∀ A, ffQ2 wC wL2 wR2 f1 f2 subL1 subL2 A = 0) :=
  facet_no_l1_split (physNetCoeff3 k) (primSub3 k) (physNetCoeff3_primSub3 k)
    (posStar3 k) (by rw [family3_strict_pos_witness k]; decide)
    (fun D hD0 hsat => ⟨D (primSub3 k), family3_hyperplane_unique k D hD0 hsat⟩)
    wL1 wC wR1 wL2 wR2 f1 f2 subL1 subL2 hsplit hQ_eq

end HECK24

end

end Papers.hec_ladder_facets
