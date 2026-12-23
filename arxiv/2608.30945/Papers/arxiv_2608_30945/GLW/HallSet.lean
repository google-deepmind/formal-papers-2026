/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.GLW.Invariant
public import Papers.arxiv_2608_30945.GLW.Oracles
public import Papers.arxiv_2608_30945.Unweighted.Hall
import Mathlib.Combinatorics.Hall.Basic

/-!
# Inclusion-minimal Hall-deficient set (`hallDeficientSetWith` / `hallDeficientSet`)

Proves `hallDeficientSetWith_spec` (and specializes it to `hallDeficientSet_spec`): when a
matching oracle `matchOracle` satisfying `IsMatchingOracle` finds no matching from
`S.nonterminals` to `S.terminals` saturating `S.terminals`, `S.hallDeficientSetWith matchOracle`
(Algorithm 5, line 1, as in the proof of Proposition 5.9) returns a nonempty duplicate-free
sublist `D` of `S.terminals` forming an inclusion-minimal Hall-deficient set
(`IsMinimalHallDeficient`) in `liveGraph S.adj S.alive`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section HallDeficientSet

private abbrev LiveV (S : Algorithm.GLWState) :=
  {v : Fin S.adj.length // (v : ℕ) ∈ S.alive}

private lemma mem_nonterminals_iff {S : Algorithm.GLWState} {v : ℕ} :
    v ∈ S.nonterminals ↔ v ∈ S.alive ∧ v ∉ S.terminals := by
  simp only [Algorithm.GLWState.nonterminals, List.mem_filter, decide_eq_true_eq]

/-- Hall's theorem between a terminal subset `U` and its pre-terminals in `G`. -/
private lemma hall_preTerminals_iff {V : Type*} [Finite V] (G : Digraph V) (T U : Finset V) :
    (∀ S' ⊆ U, S'.card ≤ (preTerminals G T S').ncard) ↔
      ∃ f : {u // u ∈ U} → V, Function.Injective f ∧ ∀ u, f u ∉ T ∧ G.Adj (f u) u.1 := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let N : {u // u ∈ U} → Finset V :=
    fun u => Finset.univ.filter fun p => p ∉ T ∧ G.Adj p u.1
  have hbiUnion_coe : ∀ s : Finset {u // u ∈ U},
      ((s.biUnion N : Finset V) : Set V) = preTerminals G T (s.image Subtype.val) := by
    intro s
    ext p
    simp only [Finset.mem_coe, Finset.mem_biUnion, N, Finset.mem_filter, Finset.mem_univ,
      true_and, preTerminals, Set.mem_ofPred_eq, Finset.mem_image, Subtype.exists]
    exact ⟨fun ⟨u, hu, hus, hpT, hadj⟩ => ⟨hpT, u, ⟨u, hu, hus, rfl⟩, hadj⟩,
      fun ⟨hpT, u, ⟨_, hu, hus, rfl⟩, hadj⟩ => ⟨u, hu, hus, hpT, hadj⟩⟩
  have hhall : (∀ S' ⊆ U, S'.card ≤ (preTerminals G T S').ncard) ↔
      ∀ s : Finset {u // u ∈ U}, s.card ≤ (s.biUnion N).card := by
    constructor
    · intro h s
      have himg_sub : s.image Subtype.val ⊆ U := fun x hx => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        exact u.2
      have h1 := h (s.image Subtype.val) himg_sub
      rw [Finset.card_image_of_injective s Subtype.val_injective, ← hbiUnion_coe s,
        Set.ncard_coe_finset] at h1
      exact h1
    · intro h S' hS'
      let s : Finset {u // u ∈ U} := Finset.univ.filter fun u => u.1 ∈ S'
      have himg : s.image Subtype.val = S' := by
        ext x
        simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_univ, true_and,
          Subtype.exists]
        exact ⟨fun ⟨_, _, hx, heq⟩ => heq ▸ hx, fun hx => ⟨x, hS' hx, hx, rfl⟩⟩
      have h1 := h s
      rw [← Finset.card_image_of_injective s Subtype.val_injective, himg,
        ← Set.ncard_coe_finset (s.biUnion N), hbiUnion_coe s, himg] at h1
      exact h1
  rw [hhall, Finset.all_card_le_biUnion_card_iff_exists_injective N]
  simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Converting a list `IsTerminalMatching` on `X ⊆ S.terminals` to an injective pre-terminal map. -/
private lemma matching_to_inj {I : WeightedInstance} {S : Algorithm.GLWState} (h : GLWInv I S)
    {X : List ℕ} {M : List (ℕ × ℕ)}
    (hM : Algorithm.IsTerminalMatching S.adj S.nonterminals X M) :
    ∃ f : {u // u ∈ liveTerminalSet S.adj S.alive X} → LiveV S,
      Function.Injective f ∧
      ∀ u, f u ∉ liveTerminalSet S.adj S.alive S.terminals ∧
        (liveGraph S.adj S.alive).Adj (f u) u.1 := by
  have hlen : M.length = X.length := by
    have := congrArg List.length hM.map_snd
    simpa only [List.length_map] using this
  let f : {u // u ∈ liveTerminalSet S.adj S.alive X} → LiveV S := fun u =>
    have huX : (u.val.val : ℕ) ∈ X := (Finset.mem_filter.mp u.property).right
    have hi : X.idxOf (u.val.val : ℕ) < X.length := List.idxOf_lt_length_of_mem huX
    have hiM : X.idxOf (u.val.val : ℕ) < M.length := hlen.symm ▸ hi
    let p := M[X.idxOf (u.val.val : ℕ)].1
    have hp_nt : p ∈ S.nonterminals := hM.fst_mem _ (List.getElem_mem hiM)
    have hp_alive : p ∈ S.alive := (mem_nonterminals_iff.mp hp_nt).left
    ⟨⟨p, h.adj_len.symm ▸ h.alive_lt p hp_alive⟩, hp_alive⟩
  refine ⟨f, ?_, ?_⟩
  · intro u₁ u₂ heq
    have hi₁ : X.idxOf (u₁.val.val : ℕ) < X.length :=
      List.idxOf_lt_length_of_mem (Finset.mem_filter.mp u₁.property).right
    have hi₂ : X.idxOf (u₂.val.val : ℕ) < X.length :=
      List.idxOf_lt_length_of_mem (Finset.mem_filter.mp u₂.property).right
    have hval : (M[X.idxOf (u₁.val.val : ℕ)]'(hlen.symm ▸ hi₁)).1 =
        (M[X.idxOf (u₂.val.val : ℕ)]'(hlen.symm ▸ hi₂)).1 :=
      congrArg (fun x : LiveV S => (x.val : ℕ)) heq
    have hget :
        (M.map Prod.fst)[X.idxOf (u₁.val.val : ℕ)]'(by rw [List.length_map, hlen]; exact hi₁) =
        (M.map Prod.fst)[X.idxOf (u₂.val.val : ℕ)]'(by rw [List.length_map, hlen]; exact hi₂) := by
      simpa only [List.getElem_map] using hval
    have hidx : X.idxOf (u₁.val.val : ℕ) = X.idxOf (u₂.val.val : ℕ) :=
      (List.Nodup.getElem_inj_iff hM.nodup_fst).mp hget
    have h1 := List.getElem_idxOf hi₁
    have h2 := List.getElem_idxOf hi₂
    have heq_val : (u₁.val.val : ℕ) = (u₂.val.val : ℕ) := by
      rw [← h1, ← h2]
      simp only [hidx]
    exact Subtype.ext (Subtype.ext (Fin.ext heq_val))
  · intro u
    have hi : X.idxOf (u.val.val : ℕ) < X.length :=
      List.idxOf_lt_length_of_mem (Finset.mem_filter.mp u.property).right
    have hiM : X.idxOf (u.val.val : ℕ) < M.length := hlen.symm ▸ hi
    have hp_nt : M[X.idxOf (u.val.val : ℕ)].1 ∈ S.nonterminals :=
      hM.fst_mem _ (List.getElem_mem hiM)
    refine ⟨fun hmem => (mem_nonterminals_iff.mp hp_nt).right (Finset.mem_filter.mp hmem).right, ?_⟩
    have hedge := hM.is_edge _ (List.getElem_mem hiM)
    have hsnd : M[X.idxOf (u.val.val : ℕ)].2 = X[X.idxOf (u.val.val : ℕ)] := by
      have hget := congrArg (fun l => l[X.idxOf (u.val.val : ℕ)]?) hM.map_snd
      rw [List.getElem?_map, List.getElem?_eq_getElem hiM, List.getElem?_eq_getElem hi,
        Option.map_some] at hget
      exact Option.some.inj hget
    rw [hsnd, List.getElem_idxOf hi] at hedge
    exact hedge

/-- Existence of a list `IsTerminalMatching` on `X ⊆ S.terminals` (tested by any matching oracle)
is equivalent to Hall's condition on `liveTerminalSet S.adj S.alive X`. -/
private lemma matchOracle_isSome_iff_hall {I : WeightedInstance} {S : Algorithm.GLWState}
    {matchOracle : Algorithm.MatchingOracle} (hMatch : IsMatchingOracle matchOracle)
    (h : GLWInv I S) {X : List ℕ} (hX_nd : X.Nodup) (hX_sub : ∀ t ∈ X, t ∈ S.terminals) :
    (matchOracle S.adj S.nonterminals X).isSome ↔
      ∀ U ⊆ liveTerminalSet S.adj S.alive X,
        U.card ≤ (preTerminals (liveGraph S.adj S.alive)
          (liveTerminalSet S.adj S.alive S.terminals) U).ncard := by
  have hnormX : IsNormalized S.adj X := h.isNormalized.of_subset hX_sub
  have hnt_nd : S.nonterminals.Nodup := h.alive_nodup.filter _
  have hdisj : List.Disjoint S.nonterminals X := fun x hx hmem =>
    (mem_nonterminals_iff.mp hx).2 (hX_sub x hmem)
  have hnt_lt : ∀ p ∈ S.nonterminals, p < S.adj.length := fun p hp =>
    h.adj_len.symm ▸ h.alive_lt p (mem_nonterminals_iff.mp hp).1
  have hX_lt : ∀ t ∈ X, t < S.adj.length := fun t ht => h.terminals_lt (hX_sub t ht)
  rw [hall_preTerminals_iff]
  constructor
  · intro hsome
    obtain ⟨M, hM_eq⟩ := Option.isSome_iff_exists.mp hsome
    exact matching_to_inj h (hMatch.some_spec hnormX hnt_nd hX_nd hdisj hnt_lt hX_lt hM_eq)
  · rintro ⟨f, hinj, hf⟩
    refine hMatch.isSome_of_exists hnormX hnt_nd hX_nd hdisj hnt_lt hX_lt ?_
    let M : List (ℕ × ℕ) := X.attach.map fun ⟨t, ht⟩ =>
      let tL : {u // u ∈ liveTerminalSet S.adj S.alive X} :=
        ⟨⟨⟨t, hX_lt t ht⟩, h.terminals_sub_alive t (hX_sub t ht)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      (((f tL).1 : ℕ), t)
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · simp only [M, List.map_map, Function.comp_def]
      simpa only [id_eq, List.map_id] using List.attach_map_val (l := X) (f := id)
    · simp only [M, List.map_map]
      refine List.Nodup.map ?_ (List.nodup_attach.mpr hX_nd)
      intro a b heq
      have hfeq : f ⟨⟨⟨a.1, hX_lt a.1 a.2⟩, h.terminals_sub_alive a.1 (hX_sub a.1 a.2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩ =
        f ⟨⟨⟨b.1, hX_lt b.1 b.2⟩, h.terminals_sub_alive b.1 (hX_sub b.1 b.2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩ :=
        Subtype.ext (Fin.ext heq)
      exact Subtype.ext (congrArg (fun z => (z.val.val : ℕ)) (hinj hfeq))
    · intro pt hpt
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := List.mem_map.mp hpt
      let tL : {u // u ∈ liveTerminalSet S.adj S.alive X} :=
        ⟨⟨⟨t, hX_lt t ht⟩, h.terminals_sub_alive t (hX_sub t ht)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      exact mem_nonterminals_iff.mpr ⟨(f tL).2, fun hmem =>
        (hf tL).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
    · intro pt hpt
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := List.mem_map.mp hpt
      let tL : {u // u ∈ liveTerminalSet S.adj S.alive X} :=
        ⟨⟨⟨t, hX_lt t ht⟩, h.terminals_sub_alive t (hX_sub t ht)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      exact (hf tL).2

/-- Invariant across `m` iterations of the `shrink` step inside `hallDeficientSetWith`. -/
private lemma shrink_iterate_spec (S : Algorithm.GLWState)
    (matchOracle : Algorithm.MatchingOracle) :
    let shrink (D : List ℕ) : List ℕ :=
      match D.find?
        (fun t => (matchOracle S.adj S.nonterminals (D.erase t)).isNone) with
      | some t => D.erase t
      | none => D
    ∀ (m : ℕ) (D : List ℕ), D.Nodup → (∀ t ∈ D, t ∈ S.terminals) →
      (matchOracle S.adj S.nonterminals D).isNone = true →
      let D' := shrink^[m] D
      D'.Nodup ∧ (∀ t ∈ D', t ∈ S.terminals) ∧
        (matchOracle S.adj S.nonterminals D').isNone = true ∧
        ((∀ t ∈ D',
            (matchOracle S.adj S.nonterminals (D'.erase t)).isSome = true) ∨
          D'.length + m ≤ D.length) := by
  intro shrink m
  induction m with
  | zero =>
    intro D hnd hsub hnone
    exact ⟨hnd, hsub, hnone, Or.inr (Nat.le_refl _)⟩
  | succ k ih =>
    intro D hnd hsub hnone
    obtain ⟨hnd', hsub', hnone', hcase⟩ := ih D hnd hsub hnone
    set D₁ := shrink^[k] D
    have hstep : shrink^[k + 1] D = shrink D₁ := Function.iterate_succ_apply' shrink k D
    rw [hstep]
    unfold shrink
    cases hfind : D₁.find? (fun t =>
        (matchOracle S.adj S.nonterminals (D₁.erase t)).isNone) with
    | none =>
      refine ⟨hnd', hsub', hnone', Or.inl fun t ht => ?_⟩
      have hfalse := List.find?_eq_none.mp hfind t ht
      cases htm : matchOracle S.adj S.nonterminals (D₁.erase t)
      · simp only [htm, Option.isNone_none, not_true_eq_false] at hfalse
      · rfl
    | some t =>
      have ht_mem : t ∈ D₁ := List.mem_of_find?_eq_some hfind
      have ht_none :
          (matchOracle S.adj S.nonterminals (D₁.erase t)).isNone = true :=
        List.find?_some (p := fun t =>
          (matchOracle S.adj S.nonterminals (D₁.erase t)).isNone) hfind
      refine ⟨hnd'.erase t, fun x hx => hsub' x (List.mem_of_mem_erase hx), ht_none, ?_⟩
      rcases hcase with hall | hlen
      · have hsome := hall t ht_mem
        have hnone_eq : matchOracle S.adj S.nonterminals (D₁.erase t) = none :=
          Option.isNone_iff_eq_none.mp ht_none
        simp only [hnone_eq, Option.isSome_none, Bool.false_eq_true] at hsome
      · right
        rw [List.length_erase_of_mem ht_mem]
        have hpos : 0 < D₁.length := List.length_pos_of_mem ht_mem
        omega

/-- Branch 1 of `hallDeficientSet`: a terminal with no pre-terminal forms a singleton minimal
Hall-deficient set. -/
private lemma hallDeficientSet_singleton {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {t : ℕ} (ht_mem : t ∈ S.terminals)
    (ht_pred : (S.nonterminals.all fun p => decide (t ∉ S.adj.getD p [])) = true) :
    ([t] : List ℕ).Nodup ∧ ([t] : List ℕ) ≠ [] ∧ (∀ x ∈ ([t] : List ℕ), x ∈ S.terminals) ∧
      IsMinimalHallDeficient (liveGraph S.adj S.alive)
        (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive [t]) := by
  have ht_lt : t < S.adj.length := h.terminals_lt ht_mem
  have ht_alive : t ∈ S.alive := h.terminals_sub_alive t ht_mem
  have hD_eq : liveTerminalSet S.adj S.alive [t] = {⟨⟨t, ht_lt⟩, ht_alive⟩} := by
    ext v
    simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_singleton, Finset.mem_singleton]
    exact ⟨fun hv => Subtype.ext (Fin.ext hv), fun hv => congrArg (fun z => (z.1 : ℕ)) hv⟩
  have hPT_empty : preTerminals (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive [t]) = ∅ := by
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hpT, u, hu, hadj⟩
    rw [hD_eq, Finset.mem_singleton] at hu
    subst hu
    have hp_nt : (p.1 : ℕ) ∈ S.nonterminals := mem_nonterminals_iff.mpr
      ⟨p.2, fun hm => hpT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
    have hnot := List.all_eq_true.mp ht_pred p.1 hp_nt
    simp only [decide_eq_true_eq] at hnot
    exact hnot hadj
  refine ⟨List.nodup_singleton t, List.cons_ne_nil t [], fun x hx => ?_, ?_, ?_, ?_⟩
  · rw [List.mem_singleton.mp hx]; exact ht_mem
  · intro v hv
    rw [hD_eq, Finset.mem_singleton] at hv
    subst hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_mem⟩
  · rw [hPT_empty, Set.ncard_empty, hD_eq, Finset.card_singleton]
    exact Nat.zero_lt_one
  · intro S' hssub
    rw [hD_eq, Finset.ssubset_singleton_iff] at hssub
    subst hssub
    simp only [Finset.card_empty, Nat.zero_le]

/-- Converting a shrunk matching-deficient terminal list `D` into an `IsMinimalHallDeficient`
certificate on `liveGraph S.adj S.alive`. -/
private lemma hallDeficientSet_of_shrunk {I : WeightedInstance} {S : Algorithm.GLWState}
    {matchOracle : Algorithm.MatchingOracle} (hMatch : IsMatchingOracle matchOracle)
    (h : GLWInv I S) {D : List ℕ} (hnd : D.Nodup) (hsub : ∀ t ∈ D, t ∈ S.terminals)
    (hnone : (matchOracle S.adj S.nonterminals D).isNone = true)
    (hall_erase : ∀ t ∈ D, (matchOracle S.adj S.nonterminals (D.erase t)).isSome = true) :
    IsMinimalHallDeficient (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D) := by
  have hsub_fin : liveTerminalSet S.adj S.alive D ⊆
      liveTerminalSet S.adj S.alive S.terminals := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub _ (Finset.mem_filter.mp hv).right⟩
  have hmin : ∀ U ⊂ liveTerminalSet S.adj S.alive D,
      U.card ≤ (preTerminals (liveGraph S.adj S.alive)
        (liveTerminalSet S.adj S.alive S.terminals) U).ncard := by
    intro U hssub
    obtain ⟨t, htD, htU⟩ := Finset.exists_of_ssubset hssub
    have ht_mem : (t.val : ℕ) ∈ D := (Finset.mem_filter.mp htD).right
    have hhall := (matchOracle_isSome_iff_hall hMatch h (hnd.erase (t.val : ℕ))
      (fun x hx => hsub x (List.mem_of_mem_erase hx))).mp (hall_erase t.val ht_mem)
    refine hhall U fun u hu => ?_
    have huD : (u.val : ℕ) ∈ D := (Finset.mem_filter.mp (hssub.subset hu)).right
    have hne_u : (u.val : ℕ) ≠ (t.val : ℕ) := fun heq =>
      htU (Subtype.ext (Fin.ext heq) ▸ hu)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd.mem_erase_iff.mpr ⟨hne_u, huD⟩⟩
  have hdef : (preTerminals (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D)).ncard <
      (liveTerminalSet S.adj S.alive D).card := by
    have hnot_some : ¬((matchOracle S.adj S.nonterminals D).isSome = true) := by
      have hnone_eq := Option.isNone_iff_eq_none.mp hnone
      simp only [hnone_eq, Option.isSome_none, Bool.false_eq_true, not_false_eq_true]
    rw [matchOracle_isSome_iff_hall hMatch h hnd hsub] at hnot_some
    push Not at hnot_some
    obtain ⟨U, hUD, hUlt⟩ := hnot_some
    rcases eq_or_ssubset_of_subset hUD with rfl | hssub
    · exact hUlt
    · exact absurd (hmin U hssub) (Nat.not_le.mpr hUlt)
  exact ⟨hsub_fin, hdef, hmin⟩

/-- Specification of `Algorithm.GLWState.hallDeficientSetWith` for any matching oracle: when no
matching saturates `S.terminals`, `S.hallDeficientSetWith matchOracle` is a nonempty
duplicate-free sublist of `S.terminals` forming an inclusion-minimal Hall-deficient set in
`liveGraph S.adj S.alive`. -/
theorem hallDeficientSetWith_spec {I : WeightedInstance} {S : Algorithm.GLWState}
    {matchOracle : Algorithm.MatchingOracle} (hMatch : IsMatchingOracle matchOracle)
    (h : GLWInv I S)
    (hnoMatch : matchOracle S.adj S.nonterminals S.terminals = none) :
    let D := S.hallDeficientSetWith matchOracle
    D.Nodup ∧ D ≠ [] ∧ (∀ t ∈ D, t ∈ S.terminals) ∧
      IsMinimalHallDeficient (liveGraph S.adj S.alive)
        (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D) := by
  dsimp only [Algorithm.GLWState.hallDeficientSetWith]
  cases hfind : S.terminals.find? (fun t => S.nonterminals.all fun p => t ∉ S.adj.getD p []) with
  | some t =>
    exact hallDeficientSet_singleton h (List.mem_of_find?_eq_some hfind)
      (List.find?_some (p := fun t => S.nonterminals.all fun p => decide (t ∉ S.adj.getD p []))
        hfind)
  | none =>
    have hnone_init : (matchOracle S.adj S.nonterminals S.terminals).isNone = true := by
      rw [hnoMatch]; rfl
    obtain ⟨hnd, hsub, hnone, hcase⟩ := shrink_iterate_spec S matchOracle S.terminals.length
      S.terminals h.terminals_nodup (fun _ ht => ht) hnone_init
    set D := (fun D : List ℕ =>
      match D.find? (fun t =>
          (matchOracle S.adj S.nonterminals (D.erase t)).isNone) with
      | some t => D.erase t
      | none => D)^[S.terminals.length] S.terminals
    have hne : D ≠ [] := by
      intro hnil
      rw [hnil] at hnone
      have hsome := hMatch.nil_isSome (ps := S.nonterminals)
        (h.isNormalized.of_subset fun _ hm => absurd hm List.not_mem_nil)
        (h.alive_nodup.filter _)
        (fun p hp => h.adj_len.symm ▸ h.alive_lt p (mem_nonterminals_iff.mp hp).left)
      have hnone_eq := Option.isNone_iff_eq_none.mp hnone
      simp only [hnone_eq, Option.isSome_none, Bool.false_eq_true] at hsome
    have hall_erase : ∀ t ∈ D,
        (matchOracle S.adj S.nonterminals (D.erase t)).isSome = true := by
      rcases hcase with hall | hlen
      · exact hall
      · exfalso
        have hpos : 0 < D.length := List.length_pos_of_ne_nil hne
        omega
    exact ⟨hnd, hne, hsub, hallDeficientSet_of_shrunk hMatch h hnd hsub hnone hall_erase⟩

/-- Specification of `Algorithm.GLWState.hallDeficientSet`: when no matching saturates
`S.terminals`, `S.hallDeficientSet` is a nonempty duplicate-free sublist of `S.terminals` forming
an inclusion-minimal Hall-deficient set in `liveGraph S.adj S.alive`. -/
theorem hallDeficientSet_spec {I : WeightedInstance} {S : Algorithm.GLWState} (h : GLWInv I S)
    (hnoMatch : Algorithm.terminalMatching S.adj S.nonterminals S.terminals = none) :
    let D := S.hallDeficientSet
    D.Nodup ∧ D ≠ [] ∧ (∀ t ∈ D, t ∈ S.terminals) ∧
      IsMinimalHallDeficient (liveGraph S.adj S.alive)
        (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D) :=
  hallDeficientSetWith_spec terminalMatching_isMatchingOracle h hnoMatch

end HallDeficientSet

end Papers.arxiv_2608_30945

end
