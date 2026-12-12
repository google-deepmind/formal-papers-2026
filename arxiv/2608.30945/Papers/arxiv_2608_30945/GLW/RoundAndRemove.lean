/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.GLW.Invariant
public import Papers.arxiv_2608_30945.GLW.Oracles
import Papers.arxiv_2608_30945.Bridge.Choices
import Papers.arxiv_2608_30945.Bridge.Iso
import Papers.arxiv_2608_30945.GL.Cycle
import Papers.arxiv_2608_30945.GLW.HallSet
import Papers.arxiv_2608_30945.Unweighted.Hall
import Papers.arxiv_2608_30945.Weighted.Rounding

/-!
# Correctness of `RoundAndRemove` (Algorithm 5, Lemmas 5.6–5.8)

Analyzes `Algorithm.GLWState.roundAndRemoveWith` (and its instance `roundAndRemove`) on a state
`S` satisfying `GLWInv I S` with positive capacities and no matching from pre-terminals to
terminals saturating `S.terminals`:

* `roundAndRemoveWith_step` (and `roundAndRemove_step`): for any matching oracle satisfying
  `IsMatchingOracle`, `S.roundAndRemoveWith matchOracle` returns `some S'` preserving `GLWInv I`
  (using `hallDeficientSetWith_spec`, Lemma 4.6 for the saturating matching on `D \ {t_D}`, the
  weighted bound of Lemma 5.6, and Lemma 5.8) and strictly decreasing `glwMeasure`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section RoundAndRemoveHelpers

private abbrev LiveV (S : Algorithm.GLWState) :=
  {v : Fin S.adj.length // (v : ℕ) ∈ S.alive}

private lemma mem_nonterminals_iff {S : Algorithm.GLWState} {v : ℕ} :
    v ∈ S.nonterminals ↔ v ∈ S.alive ∧ v ∉ S.terminals := by
  simp only [Algorithm.GLWState.nonterminals, List.mem_filter, decide_eq_true_eq]

/-- Helper: effect of `M.foldl (fun part pt => (part.set pt.2 pt.2).set pt.1 pt.2) init` on length
and entries when the first and second components of `M` are duplicate-free and disjoint. -/
private lemma foldl_part_spec :
    ∀ (M : List (ℕ × ℕ)) (init : List ℕ),
      (M.map Prod.fst).Nodup → (M.map Prod.snd).Nodup →
      List.Disjoint (M.map Prod.fst) (M.map Prod.snd) →
      (∀ pt ∈ M, pt.1 < init.length ∧ pt.2 < init.length) →
      let out := M.foldl (fun part pt => (part.set pt.2 pt.2).set pt.1 pt.2) init
      out.length = init.length ∧
      (∀ pt ∈ M, out.getD pt.1 0 = pt.2 ∧ out.getD pt.2 0 = pt.2) ∧
      (∀ x, x ∉ M.map Prod.fst → x ∉ M.map Prod.snd → out.getD x 0 = init.getD x 0)
  | [], init, _, _, _, _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl⟩
  | (p, t) :: rest, init, hnd1, hnd2, hdisj, hlt => by
    simp only [List.map_cons, List.nodup_cons] at hnd1 hnd2
    have hpt_ne : p ≠ t := fun heq =>
      hdisj (a := p) List.mem_cons_self (heq ▸ List.mem_cons_self)
    have hp_lt : p < init.length := (hlt (p, t) List.mem_cons_self).1
    have ht_lt : t < init.length := (hlt (p, t) List.mem_cons_self).2
    let init₁ := (init.set t t).set p t
    have hlen₁ : init₁.length = init.length := by simp only [init₁, List.length_set]
    have hdisj_rest : List.Disjoint (rest.map Prod.fst) (rest.map Prod.snd) := fun x hx hy =>
      hdisj (List.mem_cons_of_mem p hx) (List.mem_cons_of_mem t hy)
    have hlt_rest : ∀ pt ∈ rest, pt.1 < init₁.length ∧ pt.2 < init₁.length := fun pt hpt => by
      rw [hlen₁]; exact hlt pt (List.mem_cons_of_mem _ hpt)
    obtain ⟨hlen_out, hmem_rest, hother_rest⟩ :=
      foldl_part_spec rest init₁ hnd1.right hnd2.right hdisj_rest hlt_rest
    simp only [List.foldl_cons]
    refine ⟨hlen_out.trans hlen₁, ?_, ?_⟩
    · intro pt hpt
      rcases List.mem_cons.mp hpt with rfl | hrest
      · have hp_not_snd : p ∉ rest.map Prod.snd := fun hm =>
          hdisj List.mem_cons_self (List.mem_cons_of_mem t hm)
        have ht_not_fst : t ∉ rest.map Prod.fst := fun hm =>
          hdisj (List.mem_cons_of_mem p hm) List.mem_cons_self
        rw [hother_rest p hnd1.left hp_not_snd, hother_rest t ht_not_fst hnd2.left]
        have hlen_t : (init.set t t).length = init.length := List.length_set
        exact ⟨getD_set_self (init.set t t) (hlen_t.symm ▸ hp_lt),
          (getD_set_ne (init.set t t) hpt_ne).trans (getD_set_self init ht_lt)⟩
      · exact hmem_rest pt hrest
    · intro x hx1 hx2
      simp only [List.map_cons, List.mem_cons, not_or] at hx1 hx2
      rw [hother_rest x hx1.right hx2.right]
      exact (getD_set_ne (init.set t t) (Ne.symm hx1.left)).trans
        (getD_set_ne init (Ne.symm hx2.left))

/-- Helper: `kept.map Prod.fst = ts.filter (· ∉ D)` when `cs.length = ts.length`. -/
private lemma kept_map_fst_eq {ts cs D : List ℕ} (hlen : cs.length = ts.length) :
    ((ts.zip cs).filter (·.1 ∉ D)).map Prod.fst = ts.filter (· ∉ D) := by
  induction ts generalizing cs with
  | nil => simp only [List.zip_nil_left, List.filter_nil, List.map_nil]
  | cons a xs ih =>
    cases cs with
    | nil => simp only [List.length_nil, List.length_cons, Nat.zero_ne_add_one] at hlen
    | cons b ys =>
      simp only [List.zip_cons_cons, List.filter_cons, List.length_cons, Nat.add_right_cancel_iff]
        at hlen ⊢
      split_ifs
      · simp only [List.map_cons, ih hlen]
      · exact ih hlen

/-- Helper: characterizing membership in
`pts = S.nonterminals.filter (fun p => (S.adj.getD p []).any (· ∈ D))`. -/
private lemma mem_pts_iff_preTerminals {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {D : List ℕ} (hD_sub : ∀ t ∈ D, t ∈ S.terminals) (v : LiveV S) :
    (v.1 : ℕ) ∈ (S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)) ↔
      v ∈ preTerminals (liveGraph S.adj S.alive)
        (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D) := by
  simp only [List.mem_filter, mem_nonterminals_iff, List.any_eq_true, decide_eq_true_eq,
    preTerminals, Set.mem_ofPred_eq, liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, hvT⟩, t, ht_adj, htD⟩
    have ht_mem : t ∈ S.terminals := hD_sub t htD
    exact ⟨hvT, ⟨⟨t, h.terminals_lt ht_mem⟩, h.terminals_sub_alive t ht_mem⟩, htD, ht_adj⟩
  · rintro ⟨hvT, t, htD, hadj⟩
    exact ⟨⟨v.2, hvT⟩, t.1, hadj, htD⟩

/-- Helper: `(liveTerminalSet S.adj S.alive D).card = D.length` for `D.Nodup`, `D ⊆ S.terminals`. -/
private lemma card_liveTerminalSet {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {D : List ℕ} (hD_nd : D.Nodup) (hD_sub : ∀ t ∈ D, t ∈ S.terminals) :
    (liveTerminalSet S.adj S.alive D).card = D.length := by
  have hbij : (liveTerminalSet S.adj S.alive D).card = D.toFinset.card := by
    refine Finset.card_bij (fun v _ => (v.1 : ℕ)) ?_ ?_ ?_
    · intro v hv; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ heq; exact Subtype.ext (Fin.ext heq)
    · intro t ht
      have htD : t ∈ D := List.mem_toFinset.mp ht
      exact ⟨⟨⟨t, h.terminals_lt (hD_sub t htD)⟩, h.terminals_sub_alive t (hD_sub t htD)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htD⟩, rfl⟩
  rw [hbij, List.toFinset_card_of_nodup hD_nd]

/-- Helper: `(preTerminals ... (liveTerminalSet ... D)).ncard = pts.length`. -/
private lemma ncard_preTerminals_eq_pts_length {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {D : List ℕ} (hD_sub : ∀ t ∈ D, t ∈ S.terminals) :
    let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    (preTerminals (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D)).ncard =
      pts.length := by
  intro pts
  classical
  have hpts_nd : pts.Nodup := (h.alive_nodup.filter _).filter _
  have hpts_lt : ∀ p ∈ pts, p < S.adj.length := fun p hp =>
    h.adj_len.symm ▸ h.alive_lt p (mem_nonterminals_iff.mp (List.mem_filter.mp hp).left).1
  have hset : preTerminals (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D) =
      ((Finset.univ.filter fun v : LiveV S => (v.1 : ℕ) ∈ pts) : Set (LiveV S)) := by
    ext v
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mem_pts_iff_preTerminals h hD_sub v).symm
  rw [hset, Set.ncard_coe_finset]
  have hbij : (Finset.univ.filter fun v : LiveV S => (v.1 : ℕ) ∈ pts).card = pts.toFinset.card := by
    refine Finset.card_bij (fun v _ => (v.1 : ℕ)) ?_ ?_ ?_
    · intro v hv; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ heq; exact Subtype.ext (Fin.ext heq)
    · intro x hx
      have hx' : x ∈ pts := List.mem_toFinset.mp hx
      have hxa : x ∈ S.alive := (mem_nonterminals_iff.mp (List.mem_filter.mp hx').left).1
      exact ⟨⟨⟨x, hpts_lt x hx'⟩, hxa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩
  rw [hbij, List.toFinset_card_of_nodup hpts_nd]

/-- Helper: certifying `matchOracle S.adj pts (D.erase tD)` succeeds from Lemma 4.6's bijection. -/
private lemma roundAndRemove_matching_isSome {I : WeightedInstance} {S : Algorithm.GLWState}
    {matchOracle : Algorithm.MatchingOracle} (hMatch : IsMatchingOracle matchOracle)
    (h : GLWInv I S) {D : List ℕ} (hD_nd : D.Nodup) (hD_sub : ∀ t ∈ D, t ∈ S.terminals)
    {tD : ℕ} (htD_mem : tD ∈ D)
    (h46 : MinimalHallDeficientStructure (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D)) :
    let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    (matchOracle S.adj pts (D.erase tD)).isSome := by
  intro pts
  let tDL : LiveV S := ⟨⟨tD, h.terminals_lt (hD_sub tD htD_mem)⟩,
    h.terminals_sub_alive tD (hD_sub tD htD_mem)⟩
  obtain ⟨e, he_adj⟩ := h46.exists_matching tDL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htD_mem⟩)
  have hnormDe : IsNormalized S.adj (D.erase tD) :=
    h.isNormalized.of_subset fun t ht => hD_sub t (List.mem_of_mem_erase ht)
  have hpts_nd : pts.Nodup := (h.alive_nodup.filter _).filter _
  have hDe_nd : (D.erase tD).Nodup := hD_nd.erase tD
  have hdisj : List.Disjoint pts (D.erase tD) := fun x hx hmem =>
    (mem_nonterminals_iff.mp (List.mem_filter.mp hx).left).right
      (hD_sub x (List.mem_of_mem_erase hmem))
  have hpts_lt : ∀ p ∈ pts, p < S.adj.length := fun p hp =>
    h.adj_len.symm ▸ h.alive_lt p (mem_nonterminals_iff.mp (List.mem_filter.mp hp).left).left
  have hDe_lt : ∀ t ∈ D.erase tD, t < S.adj.length := fun t ht =>
    h.terminals_lt (hD_sub t (List.mem_of_mem_erase ht))
  refine hMatch.isSome_of_exists hnormDe hpts_nd hDe_nd hdisj hpts_lt hDe_lt ?_
  let lift : {t // t ∈ D.erase tD} → {u // u ∈ (liveTerminalSet S.adj S.alive D).erase tDL} :=
    fun ⟨t, ht⟩ =>
      have htD' : t ∈ D := List.mem_of_mem_erase ht
      have hne : t ≠ tD := (hD_nd.mem_erase_iff.mp ht).left
      ⟨⟨⟨t, hDe_lt t ht⟩, h.terminals_sub_alive t (hD_sub t htD')⟩,
        Finset.mem_erase.mpr ⟨fun heq => hne (congrArg (fun z => (z.val : ℕ)) heq),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htD'⟩⟩⟩
  let M₀ : List (ℕ × ℕ) := (D.erase tD).attach.map fun x => (((e (lift x)).val.val : ℕ), x.val)
  refine ⟨M₀, ?_, ?_, ?_, ?_⟩
  · simp only [M₀, List.map_map, Function.comp_def]
    simpa only [id_eq, List.map_id] using List.attach_map_val (l := D.erase tD) (f := id)
  · simp only [M₀, List.map_map]
    refine List.Nodup.map ?_ (List.nodup_attach.mpr hDe_nd)
    intro a b heq
    have hfeq := e.injective (Subtype.ext (Subtype.ext (Fin.ext heq)))
    exact Subtype.ext (congrArg (fun z => (z.val.val : ℕ)) hfeq)
  · intro pt hpt
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hpt
    exact (mem_pts_iff_preTerminals h hD_sub _).mpr (e (lift x)).property
  · intro pt hpt
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hpt
    exact he_adj (lift x)

/-- Helper: building the saturating matching `M` on `pts` and `D.erase tD` from Lemma 4.6 via
any matching oracle. -/
private lemma roundAndRemove_matching {I : WeightedInstance} {S : Algorithm.GLWState}
    {matchOracle : Algorithm.MatchingOracle} (hMatch : IsMatchingOracle matchOracle)
    (h : GLWInv I S) {D : List ℕ} (hD_nd : D.Nodup) (hD_ne : D ≠ [])
    (hD_sub : ∀ t ∈ D, t ∈ S.terminals)
    (hmin : IsMinimalHallDeficient (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D)) :
    let tD := D.headD 0
    let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    ∃ M, matchOracle S.adj pts (D.erase tD) = some M ∧
      Algorithm.IsTerminalMatching S.adj pts (D.erase tD) M ∧
      (∀ p, p ∈ pts ↔ p ∈ M.map Prod.fst) := by
  intro tD pts
  have htD_mem : tD ∈ D := by
    cases D with
    | nil => exact absurd rfl hD_ne
    | cons a xs => exact List.mem_cons_self
  have h46 := lemma_4_6 (liveGraph S.adj S.alive)
    (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D) hmin
  have hnormDe : IsNormalized S.adj (D.erase tD) :=
    h.isNormalized.of_subset fun t ht => hD_sub t (List.mem_of_mem_erase ht)
  have hpts_nd : pts.Nodup := (h.alive_nodup.filter _).filter _
  have hDe_nd : (D.erase tD).Nodup := hD_nd.erase tD
  have hdisj : List.Disjoint pts (D.erase tD) := fun x hx hmem =>
    (mem_nonterminals_iff.mp (List.mem_filter.mp hx).left).right
      (hD_sub x (List.mem_of_mem_erase hmem))
  have hpts_lt : ∀ p ∈ pts, p < S.adj.length := fun p hp =>
    h.adj_len.symm ▸ h.alive_lt p (mem_nonterminals_iff.mp (List.mem_filter.mp hp).left).left
  have hDe_lt : ∀ t ∈ D.erase tD, t < S.adj.length := fun t ht =>
    h.terminals_lt (hD_sub t (List.mem_of_mem_erase ht))
  obtain ⟨M, hM_eq⟩ := Option.isSome_iff_exists.mp
    (roundAndRemove_matching_isSome hMatch h hD_nd hD_sub htD_mem h46)
  have hM := hMatch.some_spec hnormDe hpts_nd hDe_nd hdisj hpts_lt hDe_lt hM_eq
  refine ⟨M, hM_eq, hM, fun p => ⟨?_, fun hp => ?_⟩⟩
  · intro hp_pts
    have hM_len : M.length = (D.erase tD).length := by
      simpa only [List.length_map] using congrArg List.length hM.map_snd
    have hlen_eq : (M.map Prod.fst).length = pts.length := by
      rw [List.length_map, hM_len, List.length_erase_of_mem htD_mem,
        ← card_liveTerminalSet h hD_nd hD_sub, ← h46.card_preTerminals,
        ncard_preTerminals_eq_pts_length h hD_sub]
    have hfin_eq : (M.map Prod.fst).toFinset = pts.toFinset :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by
          obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
          exact List.mem_toFinset.mpr (hM.fst_mem pt hpt))
        (by rw [List.toFinset_card_of_nodup hM.nodup_fst, List.toFinset_card_of_nodup hpts_nd,
          hlen_eq])
    exact List.mem_toFinset.mp (hfin_eq ▸ List.mem_toFinset.mpr hp_pts)
  · obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hp
    exact hM.fst_mem pt hpt

/-- Helper: substituting equal vertex sets inside `deleteSet` via the canonical isomorphism. -/
private lemma splitCond_deleteSet_congr {V : Type*} [DecidableEq V]
    {G : Digraph V} {T : Finset V} {c w : V → ℕ} {X₁ X₂ : Set V}
    {f₁ : Fintype {y // y ∉ X₁}} [Fintype {y // y ∉ X₂}]
    {inst₁ : DecidablePred (· ∉ X₁)} [inst₂ : DecidablePred (· ∉ X₂)] (hX : X₁ = X₂)
    (h : @SatisfiesSplitAssignmentCondition _ f₁ _ (deleteSet G X₁)
      (@Finset.subtype _ (· ∉ X₁) inst₁ T) (fun x => c x.1) (fun x => w x.1)) :
    SatisfiesSplitAssignmentCondition (deleteSet G X₂) (@Finset.subtype _ (· ∉ X₂) inst₂ T)
      (fun x => c x.1) (fun x => w x.1) := by
  let _ := f₁
  let e : (deleteSet G X₁).Iso (deleteSet G X₂) :=
    { toEquiv :=
        { toFun := fun x => ⟨x.1, hX ▸ x.2⟩
          invFun := fun x => ⟨x.1, hX.symm ▸ x.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
      map_rel_iff' := Iff.rfl }
  have hTmap : (@Finset.subtype _ (· ∉ X₁) inst₁ T).map e.toEquiv.toEmbedding =
      @Finset.subtype _ (· ∉ X₂) inst₂ T := by
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, e, Equiv.coe_fn_mk,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← congrArg Subtype.val hyx],
      fun hx => ⟨⟨x.1, hX.symm ▸ x.2⟩, hx, Subtype.ext rfl⟩⟩
  have hmap := (satisfiesSplitAssignmentCondition_map_iff e
    (@Finset.subtype _ (· ∉ X₁) inst₁ T) (fun x => c x.1) (fun x => w x.1)).mpr h
  rw [hTmap] at hmap
  exact satisfiesSplitAssignmentCondition_congr (fun _ _ => rfl) (fun _ _ => rfl) hmap

/-- Helper: positive capacities from `findIdx? (· = 0) = none`. -/
private lemma pos_cap_of_findIdx_none {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) (hcap_pos : S.capacities.findIdx? (· = 0) = none)
    {t : ℕ} (ht : t ∈ S.terminals) :
    0 < S.capacities.getD (S.terminals.idxOf t) 0 := by
  have hi : S.terminals.idxOf t < S.terminals.length := List.idxOf_lt_length_of_mem ht
  have hiC : S.terminals.idxOf t < S.capacities.length := h.capacities_len.symm ▸ hi
  have hnone := List.findIdx?_eq_none_iff.mp hcap_pos _ (List.getElem_mem hiC)
  have hne0 : S.capacities[S.terminals.idxOf t] ≠ 0 := by
    simpa only [decide_eq_false_iff_not] using hnone
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiC, Option.getD_some]
  omega

/-- Helper: identifying the removed vertex set `D ∪ PT(G, D)` with `{v | v ∈ D ++ pts}`. -/
private lemma roundAndRemove_removedSet_eq {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {D : List ℕ} (hD_sub : ∀ t ∈ D, t ∈ S.terminals) :
    let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    (liveTerminalSet S.adj S.alive D : Set (LiveV S)) ∪
      preTerminals (liveGraph S.adj S.alive)
        (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D) =
      {v : LiveV S | (v.val : ℕ) ∈ D ++ pts} := by
  intro pts
  ext v
  simp only [Set.mem_ofPred_eq, List.mem_append, Set.mem_union, Finset.mem_coe]
  rw [← mem_pts_iff_preTerminals h hD_sub v]
  simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Helper: transporting `SatisfiesSplitAssignmentCondition` after `deleteVertices S.adj (D ++ pts)`
from Lemma 5.8. -/
private lemma roundAndRemove_splitCond {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {D : List ℕ} (hD_sub : ∀ t ∈ D, t ∈ S.terminals)
    (hmin : IsMinimalHallDeficient (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D)) :
    let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    let kept := (S.terminals.zip S.capacities).filter (·.1 ∉ D)
    SatisfiesSplitAssignmentCondition
      (liveGraph (Algorithm.deleteVertices S.adj (D ++ pts)) (S.alive.filter (· ∉ D ++ pts)))
      (liveTerminalSet (Algorithm.deleteVertices S.adj (D ++ pts))
        (S.alive.filter (· ∉ D ++ pts)) (kept.map Prod.fst))
      (fun v => capacityOf (kept.map Prod.fst) (kept.map Prod.snd) v.val)
      (fun v => S.weights.getD v.val 0) := by
  intro pts kept
  classical
  have h58_res := lemma_5_8 (liveGraph S.adj S.alive)
    (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D)
    (fun v => capacityOf S.terminals S.capacities v.val) (fun v => S.weights.getD v.val 0)
    h.split_cond hmin
  have hsub_eq :
      ((liveTerminalSet S.adj S.alive S.terminals \ liveTerminalSet S.adj S.alive D).subtype
        (· ∉ ((liveTerminalSet S.adj S.alive D : Set (LiveV S)) ∪
          preTerminals (liveGraph S.adj S.alive)
            (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D)))) =
      (liveTerminalSet S.adj S.alive S.terminals).subtype
        (· ∉ ((liveTerminalSet S.adj S.alive D : Set (LiveV S)) ∪
          preTerminals (liveGraph S.adj S.alive)
            (liveTerminalSet S.adj S.alive S.terminals) (liveTerminalSet S.adj S.alive D))) := by
    ext x; simp only [Finset.mem_subtype, Finset.mem_sdiff]
    exact ⟨fun hx => hx.left, fun hx => ⟨hx, fun hD => x.property (Or.inl hD)⟩⟩
  rw [hsub_eq] at h58_res
  let iso := liveGraphDeleteVerticesIso S.adj S.alive (D ++ pts)
  have hkept_fst : kept.map Prod.fst = S.terminals.filter (· ∉ D) :=
    kept_map_fst_eq h.capacities_len
  have hT_iff : ∀ x, x ∈ kept.map Prod.fst ↔ x ∈ S.terminals ∧ x ∉ D ++ pts := by
    intro x; rw [hkept_fst, List.mem_filter]
    simp only [decide_eq_true_eq, List.mem_append, not_or]
    exact ⟨fun ⟨hxT, hxD⟩ => ⟨hxT, hxD, fun hxP =>
      (mem_nonterminals_iff.mp (List.mem_filter.mp hxP).left).right hxT⟩,
      fun ⟨hxT, hxD, _⟩ => ⟨hxT, hxD⟩⟩
  have hcast := splitCond_deleteSet_congr
    (c := fun v => capacityOf S.terminals S.capacities v.val)
    (w := fun v => S.weights.getD v.val 0) (roundAndRemove_removedSet_eq h hD_sub) h58_res
  refine (satisfiesSplitAssignmentCondition_map_iff iso _ _ _).mp ?_
  rw [liveTerminalSet_map_deleteVertices S.adj S.alive (D ++ pts) S.terminals
    (kept.map Prod.fst) hT_iff]
  refine satisfiesSplitAssignmentCondition_congr ?_ (fun _ _ => rfl) hcast
  intro t ht
  have htT : (t.val.val : ℕ) ∈ S.terminals :=
    (Finset.mem_filter.mp (Finset.mem_subtype.mp ht)).right
  have htD : (t.val.val : ℕ) ∉ D := fun hm => t.property (List.mem_append_left pts hm)
  exact (capacityOf_filter_zip h.terminals_nodup h.capacities_len htT htD).symm

/-- Helper: filtering out an element that fails `p` strictly decreases list length. -/
private lemma length_filter_lt_of_mem_false {l : List ℕ} {p : ℕ → Bool} {a : ℕ}
    (ha : a ∈ l) (hpa : p a = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hxs
    · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have hrec := ih hxs
      simp only [List.filter_cons, List.length_cons]
      split_ifs
      · simp only [List.length_cons]; omega
      · omega

end RoundAndRemoveHelpers

section RoundAndRemoveStep

/-- Helper: `part_connected` for the successor state of `roundAndRemove`. -/
private lemma roundAndRemove_part_connected {I : WeightedInstance} {S S' : Algorithm.GLWState}
    (h : GLWInv I S) {D pts : List ℕ} {M : List (ℕ × ℕ)}
    (hD_sub : ∀ t ∈ D, t ∈ S.terminals)
    (hM : Algorithm.IsTerminalMatching S.adj pts (D.erase (D.headD 0)) M)
    (hpts_iff : ∀ p, p ∈ pts ↔ p ∈ M.map Prod.fst)
    (hpts_nt : ∀ p ∈ pts, p ∈ S.nonterminals)
    (hX_sub_alive : ∀ x ∈ D ++ pts, x ∈ S.alive)
    (halive' : S'.alive = S.alive.filter (· ∉ D ++ pts))
    (hpart'_unchanged : ∀ x, x ∉ D ++ pts → S'.part.getD x 0 = S.part.getD x 0)
    (hpart'_D : ∀ t ∈ D, S'.part.getD t 0 = t)
    (hpart'_M : ∀ pt ∈ M, S'.part.getD pt.1 0 = pt.2) :
    ∀ u < I.n, u ∉ S'.alive →
      let t := S'.part.getD u 0
      ∃ p : List ℕ, p.Nodup ∧ p.head? = some u ∧ p.getLast? = some t ∧
        p.IsChain (fun a b => b ∈ I.adj.getD a []) ∧
        ∀ x ∈ p, x < I.n ∧ (x = t ∨ (x ∉ S'.alive ∧ S'.part.getD x 0 = t)) := by
  intro u hu hu_dead
  by_cases hu_alive : u ∈ S.alive
  · have huX : u ∈ D ++ pts := by
      by_contra hnot
      exact hu_dead (halive' ▸ List.mem_filter.mpr ⟨hu_alive, decide_eq_true hnot⟩)
    rcases List.mem_append.mp huX with huD | huP
    · rw [hpart'_D u huD]
      refine ⟨[u], List.nodup_singleton u, rfl, rfl, List.isChain_singleton u, fun x hx => ?_⟩
      rw [List.mem_singleton.mp hx]
      exact ⟨hu, Or.inl rfl⟩
    · obtain ⟨pt, hpt, hpt1⟩ := List.mem_map.mp ((hpts_iff u).mp huP)
      have hpart_u : S'.part.getD u 0 = pt.2 := hpt1 ▸ hpart'_M pt hpt
      rw [hpart_u]
      have htD' : pt.2 ∈ D := List.mem_of_mem_erase
        (hM.map_snd ▸ List.mem_map.mpr ⟨pt, hpt, rfl⟩)
      exact h.prependPath hu_alive (mem_nonterminals_iff.mp (hpts_nt u huP)).2 (hD_sub pt.2 htD')
        (hpt1 ▸ hM.is_edge pt hpt) (fun x hx => (List.mem_filter.mp (halive' ▸ hx)).1) hu_dead
        hpart_u (fun x _ hx_dead => hpart'_unchanged x (fun hm => hx_dead (hX_sub_alive x hm)))
  · have hpart_u : S'.part.getD u 0 = S.part.getD u 0 :=
      hpart'_unchanged u (fun hm => hu_alive (hX_sub_alive u hm))
    rw [hpart_u]
    obtain ⟨p, hnd, hhead, hlast, hchain, hpmem⟩ := h.part_connected u hu hu_alive
    refine ⟨p, hnd, hhead, hlast, hchain, fun x hx => ?_⟩
    obtain ⟨hx_lt, hx_case⟩ := hpmem x hx
    refine ⟨hx_lt, ?_⟩
    rcases hx_case with rfl | ⟨hx_dead, hx_part⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨fun hm => hx_dead (List.mem_filter.mp (halive' ▸ hm)).1, ?_⟩
      rw [hpart'_unchanged x (fun hm => hx_dead (hX_sub_alive x hm)), hx_part]

/-- Helper: `assignedWeight` is unchanged for any terminal `t` not receiving a matched pre-terminal
in `M`. -/
private lemma roundAndRemove_assignedWeight_eq {I : WeightedInstance} {S S' : Algorithm.GLWState}
    (h : GLWInv I S) {D pts : List ℕ} {M : List (ℕ × ℕ)}
    (hD_sub : ∀ t ∈ D, t ∈ S.terminals)
    (hpts_iff : ∀ p, p ∈ pts ↔ p ∈ M.map Prod.fst)
    (hX_sub_alive : ∀ x ∈ D ++ pts, x ∈ S.alive)
    (halive' : S'.alive = S.alive.filter (· ∉ D ++ pts))
    (hpart'_unchanged : ∀ x, x ∉ D ++ pts → S'.part.getD x 0 = S.part.getD x 0)
    (hpart'_M : ∀ pt ∈ M, S'.part.getD pt.1 0 = pt.2)
    {t : ℕ} (ht_not_snd : t ∉ M.map Prod.snd) :
    glwAssignedWeight I S' t = glwAssignedWeight I S t := by
  refine glwAssignedWeight_congr fun v _ hvorig => ?_
  by_cases hv_alive : v ∈ S.alive
  · refine ⟨fun ⟨hv_dead', hv_part'⟩ => ?_, fun hc => absurd hv_alive hc.left⟩
    exfalso
    have hvX : v ∈ D ++ pts := by
      by_contra hnot
      exact hv_dead' (halive' ▸ List.mem_filter.mpr ⟨hv_alive, decide_eq_true hnot⟩)
    rcases List.mem_append.mp hvX with hvD | hvP
    · exact hvorig (h.terminals_sub_orig (hD_sub v hvD))
    · obtain ⟨pt, hpt, hpt1⟩ := List.mem_map.mp ((hpts_iff v).mp hvP)
      have hpt_part : S'.part.getD v 0 = pt.2 := hpt1 ▸ hpart'_M pt hpt
      rw [hpt_part] at hv_part'
      exact ht_not_snd (hv_part' ▸ List.mem_map.mpr ⟨pt, hpt, rfl⟩)
  · have hv_dead' : v ∉ S'.alive := fun hm => hv_alive (List.mem_filter.mp (halive' ▸ hm)).1
    rw [hpart'_unchanged v (fun hm => hv_alive (hX_sub_alive v hm))]
    exact ⟨fun hc => ⟨hv_alive, hc.right⟩, fun hc => ⟨hv_dead', hc.right⟩⟩

/-- Helper: a matched terminal `pt.2` receives exactly the additional weight of its unique matched
pre-terminal `pt.1` during `roundAndRemove`. -/
private lemma roundAndRemove_assignedWeight_add_one {I : WeightedInstance}
    {S S' : Algorithm.GLWState} (h : GLWInv I S) {D pts : List ℕ} {M : List (ℕ × ℕ)}
    (hD_nd : D.Nodup) (hD_sub : ∀ t ∈ D, t ∈ S.terminals)
    (hM : Algorithm.IsTerminalMatching S.adj pts (D.erase (D.headD 0)) M)
    (hpts_iff : ∀ p, p ∈ pts ↔ p ∈ M.map Prod.fst)
    (hpts_nt : ∀ p ∈ pts, p ∈ S.nonterminals)
    (hX_sub_alive : ∀ x ∈ D ++ pts, x ∈ S.alive)
    (halive' : S'.alive = S.alive.filter (· ∉ D ++ pts))
    (hpart'_unchanged : ∀ x, x ∉ D ++ pts → S'.part.getD x 0 = S.part.getD x 0)
    (hpart'_M : ∀ pt ∈ M, S'.part.getD pt.1 0 = pt.2) {pt : ℕ × ℕ} (hpt : pt ∈ M) :
    glwAssignedWeight I S' pt.2 = glwAssignedWeight I S pt.2 + I.weights.getD pt.1 0 := by
  have hM_snd_nd : (M.map Prod.snd).Nodup := hM.map_snd ▸ hD_nd.erase (D.headD 0)
  have hp_pts : pt.1 ∈ pts := hM.fst_mem pt hpt
  have hp_nt := hpts_nt pt.1 hp_pts
  have hp_alive : pt.1 ∈ S.alive := (mem_nonterminals_iff.mp hp_nt).left
  have hp_lt : pt.1 < I.n := h.alive_lt pt.1 hp_alive
  have hp_notOrig : pt.1 ∉ I.terminals := fun hm =>
    (mem_nonterminals_iff.mp hp_nt).right ((h.terminals_iff_orig pt.1 hp_alive).mpr hm)
  have hp_dead' : pt.1 ∉ S'.alive := fun hm =>
    (decide_eq_true_iff.mp (List.mem_filter.mp (halive' ▸ hm)).right)
      (List.mem_append_right D hp_pts)
  refine glwAssignedWeight_add_one hp_lt hp_notOrig hp_alive hp_dead' (hpart'_M pt hpt) ?_
  intro v _ hvorig hv_ne
  by_cases hv_alive : v ∈ S.alive
  · refine ⟨fun ⟨hv_dead', hv_part'⟩ => ?_, fun hc => absurd hv_alive hc.left⟩
    exfalso
    have hvX : v ∈ D ++ pts := by
      by_contra hnot
      exact hv_dead' (halive' ▸ List.mem_filter.mpr ⟨hv_alive, decide_eq_true hnot⟩)
    rcases List.mem_append.mp hvX with hvD | hvP
    · exact hvorig (h.terminals_sub_orig (hD_sub v hvD))
    · obtain ⟨qt, hqt, hqt1⟩ := List.mem_map.mp ((hpts_iff v).mp hvP)
      have hqt_part : S'.part.getD v 0 = qt.2 := hqt1 ▸ hpart'_M qt hqt
      rw [hqt_part] at hv_part'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpt
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqt
      have hsnd_eq : (M.map Prod.snd)[i]'(by rw [List.length_map]; exact hi) =
          (M.map Prod.snd)[j]'(by rw [List.length_map]; exact hj) := by
        simp only [List.getElem_map]; exact hv_part'.symm
      have hij : i = j := (List.Nodup.getElem_inj_iff hM_snd_nd).mp hsnd_eq
      subst hij
      exact hv_ne hqt1.symm
  · have hv_dead' : v ∉ S'.alive := fun hm => hv_alive (List.mem_filter.mp (halive' ▸ hm)).left
    rw [hpart'_unchanged v (fun hm => hv_alive (hX_sub_alive v hm))]
    exact ⟨fun hc => ⟨hv_alive, hc.right⟩, fun hc => ⟨hv_dead', hc.right⟩⟩

/-- Helper: `dead_weight_le` for the successor state of `roundAndRemove` (Lemma 5.6). -/
private lemma roundAndRemove_dead_weight_le {I : WeightedInstance} {S S' : Algorithm.GLWState}
    (h : GLWInv I S) {D pts : List ℕ} {M : List (ℕ × ℕ)}
    (hD_nd : D.Nodup) (hD_sub : ∀ t ∈ D, t ∈ S.terminals)
    (hcap_pos : S.capacities.findIdx? (· = 0) = none)
    (hM : Algorithm.IsTerminalMatching S.adj pts (D.erase (D.headD 0)) M)
    (hpts_iff : ∀ p, p ∈ pts ↔ p ∈ M.map Prod.fst)
    (hpts_nt : ∀ p ∈ pts, p ∈ S.nonterminals)
    (hX_sub_alive : ∀ x ∈ D ++ pts, x ∈ S.alive)
    (halive' : S'.alive = S.alive.filter (· ∉ D ++ pts))
    (hterm' : S'.terminals = S.terminals.filter (· ∉ D))
    (hpart'_unchanged : ∀ x, x ∉ D ++ pts → S'.part.getD x 0 = S.part.getD x 0)
    (hpart'_M : ∀ pt ∈ M, S'.part.getD pt.1 0 = pt.2) :
    ∀ t ∈ I.terminals, t ∉ S'.terminals →
      glwAssignedWeight I S' t ≤
        I.capacities.getD (I.terminals.idxOf t) 0 +
          listMaxWeight I.n I.terminals I.weights - 1 := by
  intro t ht ht_notT'
  by_cases htT : t ∈ S.terminals
  · have htD : t ∈ D := by
      by_contra hnot
      exact ht_notT' (hterm' ▸ List.mem_filter.mpr ⟨htT, decide_eq_true hnot⟩)
    have hpos_t := pos_cap_of_findIdx_none h hcap_pos htT
    have hlive_t := h.live_weight_eq t htT
    by_cases httD : t = D.headD 0
    · have ht_not_snd : t ∉ M.map Prod.snd := by
        rw [httD, hM.map_snd]
        exact (hD_nd.mem_erase_iff).not.mpr (fun hc => hc.left rfl)
      rw [roundAndRemove_assignedWeight_eq h hD_sub hpts_iff hX_sub_alive halive'
        hpart'_unchanged hpart'_M ht_not_snd]
      omega
    · have ht_snd : t ∈ M.map Prod.snd := by
        rw [hM.map_snd]; exact hD_nd.mem_erase_iff.mpr ⟨httD, htD⟩
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp ht_snd
      have hp_nt := hpts_nt pt.1 (hM.fst_mem pt hpt)
      have hp_alive : pt.1 ∈ S.alive := (mem_nonterminals_iff.mp hp_nt).left
      have hp_lt : pt.1 < I.n := h.alive_lt pt.1 hp_alive
      have hp_notOrig : pt.1 ∉ I.terminals := fun hm =>
        (mem_nonterminals_iff.mp hp_nt).right ((h.terminals_iff_orig pt.1 hp_alive).mpr hm)
      have hwt_add := roundAndRemove_assignedWeight_add_one h hD_nd hD_sub hM hpts_iff hpts_nt
        hX_sub_alive halive' hpart'_unchanged hpart'_M hpt
      have hw_le := weight_le_listMaxWeight I hp_lt hp_notOrig
      omega
  · have ht_not_snd : t ∉ M.map Prod.snd := fun hm =>
      htT (hD_sub t (List.mem_of_mem_erase (hM.map_snd ▸ hm)))
    rw [roundAndRemove_assignedWeight_eq h hD_sub hpts_iff hX_sub_alive halive'
      hpart'_unchanged hpart'_M ht_not_snd]
    exact h.dead_weight_le t ht htT

/-- Helper: `edge_lift` preservation for `roundAndRemove`. -/
private lemma roundAndRemove_edge_lift {I : WeightedInstance} {S S' : Algorithm.GLWState}
    (h : GLWInv I S) {D pts : List ℕ}
    (hX_sub_alive : ∀ x ∈ D ++ pts, x ∈ S.alive)
    (hadj' : S'.adj = Algorithm.deleteVertices S.adj (D ++ pts))
    (halive' : S'.alive = S.alive.filter (· ∉ D ++ pts))
    (hterm' : S'.terminals = S.terminals.filter (· ∉ D))
    (hpart'_unchanged : ∀ x, x ∉ D ++ pts → S'.part.getD x 0 = S.part.getD x 0) :
    ∀ u v, u < I.n → v < I.n → v ∈ S'.adj.getD u [] →
      (v ∉ S'.terminals → v ∈ I.adj.getD u []) ∧
      (v ∈ S'.terminals →
        ∃ w < I.n, w ∈ I.adj.getD u [] ∧
          (w = v ∨ (w ∉ S'.alive ∧ S'.part.getD w 0 = v))) := by
  intro u v hu hv huv
  rw [hadj', deleteVertices_getD] at huv
  split_ifs at huv with huX
  · exact absurd huv List.not_mem_nil
  · obtain ⟨huv_S, hvX_b⟩ := List.mem_filter.mp huv
    have hvD : v ∉ D := fun hm => (decide_eq_true_iff.mp hvX_b) (List.mem_append_left pts hm)
    have hvT_iff : v ∈ S'.terminals ↔ v ∈ S.terminals := by
      rw [hterm', List.mem_filter]
      simp only [decide_eq_true_eq, hvD, not_false_eq_true, and_true]
    have hlift := h.edge_lift u v hu hv huv_S
    refine ⟨fun hvnot => hlift.left (fun hm => hvnot (hvT_iff.mpr hm)), fun hvT => ?_⟩
    obtain ⟨w, hw_lt, hw_adj, hw_case⟩ := hlift.right (hvT_iff.mp hvT)
    refine ⟨w, hw_lt, hw_adj, ?_⟩
    rcases hw_case with rfl | ⟨hw_dead, hw_part⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨fun hm => hw_dead (List.mem_filter.mp (halive' ▸ hm)).left, ?_⟩
      rw [hpart'_unchanged w (fun hm => hw_dead (hX_sub_alive w hm)), hw_part]

/-- Helper: `part_mem_orig`, `part_dead_term_self`, and `live_weight_eq` for `roundAndRemove`. -/
private lemma roundAndRemove_part_props {I : WeightedInstance} {S S' : Algorithm.GLWState}
    (h : GLWInv I S) {D pts : List ℕ} {M : List (ℕ × ℕ)}
    (hD_sub : ∀ t ∈ D, t ∈ S.terminals)
    (hM : Algorithm.IsTerminalMatching S.adj pts (D.erase (D.headD 0)) M)
    (hpts_iff : ∀ p, p ∈ pts ↔ p ∈ M.map Prod.fst)
    (hpts_nt : ∀ p ∈ pts, p ∈ S.nonterminals)
    (hX_sub_alive : ∀ x ∈ D ++ pts, x ∈ S.alive)
    (halive' : S'.alive = S.alive.filter (· ∉ D ++ pts))
    (hpart'_unchanged : ∀ x, x ∉ D ++ pts → S'.part.getD x 0 = S.part.getD x 0)
    (hpart'_D : ∀ t ∈ D, S'.part.getD t 0 = t)
    (hpart'_M : ∀ pt ∈ M, S'.part.getD pt.1 0 = pt.2) :
    (∀ u < I.n, u ∉ S'.alive → S'.part.getD u 0 ∈ I.terminals) ∧
    (∀ t ∈ I.terminals, t ∉ S'.alive → S'.part.getD t 0 = t) := by
  refine ⟨fun u hu hu_dead => ?_, fun t ht ht_dead => ?_⟩
  · by_cases hu_alive : u ∈ S.alive
    · have huX : u ∈ D ++ pts := by
        by_contra hnot
        exact hu_dead (halive' ▸ List.mem_filter.mpr ⟨hu_alive, decide_eq_true hnot⟩)
      rcases List.mem_append.mp huX with huD | huP
      · rw [hpart'_D u huD]; exact h.terminals_sub_orig (hD_sub u huD)
      · obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp ((hpts_iff u).mp huP)
        have htD' : pt.2 ∈ D := List.mem_of_mem_erase
          (hM.map_snd ▸ List.mem_map.mpr ⟨pt, hpt, rfl⟩)
        rw [hpart'_M pt hpt]; exact h.terminals_sub_orig (hD_sub pt.2 htD')
    · rw [hpart'_unchanged u (fun hm => hu_alive (hX_sub_alive u hm))]
      exact h.part_mem_orig u hu hu_alive
  · by_cases ht_alive : t ∈ S.alive
    · have htX : t ∈ D ++ pts := by
        by_contra hnot
        exact ht_dead (halive' ▸ List.mem_filter.mpr ⟨ht_alive, decide_eq_true hnot⟩)
      rcases List.mem_append.mp htX with htD | htP
      · exact hpart'_D t htD
      · exact absurd ((h.terminals_iff_orig t ht_alive).mpr ht)
          (mem_nonterminals_iff.mp (hpts_nt t htP)).right
    · rw [hpart'_unchanged t (fun hm => ht_alive (hX_sub_alive t hm))]
      exact h.part_dead_term_self t ht ht_alive

/-- Helper: updated partition array properties after folding `M` onto `S.part.set tD tD`. -/
private lemma roundAndRemove_foldl_part {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {D pts : List ℕ} {M : List (ℕ × ℕ)}
    (hD_nd : D.Nodup) (hD_sub : ∀ t ∈ D, t ∈ S.terminals) (htD_mem : D.headD 0 ∈ D)
    (hM : Algorithm.IsTerminalMatching S.adj pts (D.erase (D.headD 0)) M)
    (hpts_iff : ∀ p, p ∈ pts ↔ p ∈ M.map Prod.fst)
    (hpts_nt : ∀ p ∈ pts, p ∈ S.nonterminals) :
    let tD := D.headD 0
    let part' := M.foldl (fun part pt => (part.set pt.2 pt.2).set pt.1 pt.2) (S.part.set tD tD)
    part'.length = I.n ∧
    (∀ x, x ∉ D ++ pts → part'.getD x 0 = S.part.getD x 0) ∧
    (∀ t ∈ D, part'.getD t 0 = t) ∧
    (∀ pt ∈ M, part'.getD pt.1 0 = pt.2) := by
  intro tD part'
  have hpart_init_len : (S.part.set tD tD).length = I.n := by rw [List.length_set, h.part_len]
  have hM_snd_nd : (M.map Prod.snd).Nodup := hM.map_snd ▸ hD_nd.erase tD
  have hM_disj : List.Disjoint (M.map Prod.fst) (M.map Prod.snd) := fun x hx hy =>
    (mem_nonterminals_iff.mp (hpts_nt x ((hpts_iff x).mpr hx))).right
      (hD_sub x (List.mem_of_mem_erase (hM.map_snd ▸ hy)))
  have hM_lt : ∀ pt ∈ M, pt.1 < (S.part.set tD tD).length ∧ pt.2 < (S.part.set tD tD).length := by
    intro pt hpt; rw [hpart_init_len]
    have ht_D : pt.2 ∈ D := List.mem_of_mem_erase (hM.map_snd ▸ List.mem_map.mpr ⟨pt, hpt, rfl⟩)
    exact ⟨h.alive_lt _ (mem_nonterminals_iff.mp (hpts_nt _ (hM.fst_mem pt hpt))).left,
      h.alive_lt _ (h.terminals_sub_alive _ (hD_sub _ ht_D))⟩
  obtain ⟨hpart'_len, hpart'_M, hpart'_other⟩ :=
    foldl_part_spec M (S.part.set tD tD) hM.nodup_fst hM_snd_nd hM_disj hM_lt
  refine ⟨hpart'_len.trans hpart_init_len, fun x hx => ?_, fun t ht => ?_,
    fun pt hpt => (hpart'_M pt hpt).left⟩
  · rw [List.mem_append, not_or] at hx
    exact (hpart'_other x (fun hm => hx.right ((hpts_iff x).mpr hm))
      (fun hm => hx.left (List.mem_of_mem_erase (hM.map_snd ▸ hm)))).trans
      (getD_set_ne S.part (Ne.symm fun heq => hx.left (heq ▸ htD_mem)))
  · by_cases htd : t = tD
    · rw [htd]
      have htD_fst : tD ∉ M.map Prod.fst := fun hm =>
        (mem_nonterminals_iff.mp (hpts_nt tD ((hpts_iff tD).mpr hm))).right (hD_sub tD htD_mem)
      have htD_snd : tD ∉ M.map Prod.snd := by
        rw [hM.map_snd]; exact (hD_nd.mem_erase_iff).not.mpr (fun hc => hc.left rfl)
      have ht_lt : tD < S.part.length :=
        h.part_len.symm ▸ h.alive_lt tD (h.terminals_sub_alive tD (hD_sub tD htD_mem))
      exact (hpart'_other tD htD_fst htD_snd).trans (getD_set_self S.part ht_lt)
    · obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp
        (show t ∈ M.map Prod.snd by rw [hM.map_snd]; exact hD_nd.mem_erase_iff.mpr ⟨htd, ht⟩)
      exact (hpart'_M pt hpt).right

/-- Remaining live terminals preserve their weight-plus-capacity invariant after
`roundAndRemove`. -/
private lemma roundAndRemove_live_weight_eq {I : WeightedInstance} {S S' : Algorithm.GLWState}
    (h : GLWInv I S) {D pts : List ℕ} {M : List (ℕ × ℕ)}
    (hD_sub : ∀ x ∈ D, x ∈ S.terminals)
    (hM : Algorithm.IsTerminalMatching S.adj pts (D.erase (D.headD 0)) M)
    (hpts_iff : ∀ p, p ∈ pts ↔ p ∈ M.map Prod.fst)
    (hX_sub_alive : ∀ x ∈ D ++ pts, x ∈ S.alive)
    (hS'_alive : S'.alive = S.alive.filter (· ∉ D ++ pts))
    (hS'_terms : S'.terminals = ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).map Prod.fst)
    (hS'_caps : S'.capacities = ((S.terminals.zip S.capacities).filter (·.1 ∉ D)).map Prod.snd)
    (hkept_fst : S'.terminals = S.terminals.filter (· ∉ D))
    (hpart'_unchanged : ∀ x, x ∉ D ++ pts → S'.part.getD x 0 = S.part.getD x 0)
    (hpart'_M : ∀ pt ∈ M, S'.part.getD pt.1 0 = pt.2) :
    ∀ t ∈ S'.terminals, glwAssignedWeight I S' t +
      S'.capacities.getD (S'.terminals.idxOf t) 0 = I.capacities.getD (I.terminals.idxOf t) 0 := by
  intro t ht
  rw [hkept_fst, List.mem_filter] at ht
  have htD : t ∉ D := decide_eq_true_iff.mp ht.right
  have hcap_eq : S'.capacities.getD (S'.terminals.idxOf t) 0 =
      S.capacities.getD (S.terminals.idxOf t) 0 := by
    rw [hS'_caps, hS'_terms]
    exact capacityOf_filter_zip h.terminals_nodup h.capacities_len
      (v := ⟨t, h.terminals_lt ht.left⟩) ht.left htD
  rw [roundAndRemove_assignedWeight_eq h hD_sub hpts_iff hX_sub_alive hS'_alive hpart'_unchanged
    hpart'_M (fun hm => htD (List.mem_of_mem_erase (hM.map_snd ▸ hm))), hcap_eq]
  exact h.live_weight_eq t ht.left

/-- Assembling `GLWInv I S'` for the successor state of `roundAndRemoveWith`. -/
private lemma roundAndRemove_glwInv {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) (hcap_pos : S.capacities.findIdx? (· = 0) = none)
    {D pts : List ℕ} {M : List (ℕ × ℕ)} {part' : List ℕ}
    (hD_nd : D.Nodup) (hD_sub : ∀ x ∈ D, x ∈ S.terminals)
    (hM : Algorithm.IsTerminalMatching S.adj pts (D.erase (D.headD 0)) M)
    (hpts_iff : ∀ p, p ∈ pts ↔ p ∈ M.map Prod.fst)
    (hpts_nt : ∀ p ∈ pts, p ∈ S.nonterminals)
    (hX_sub_alive : ∀ x ∈ D ++ pts, x ∈ S.alive)
    (hsplit : let kept := (S.terminals.zip S.capacities).filter (·.1 ∉ D)
      SatisfiesSplitAssignmentCondition (liveGraph (Algorithm.deleteVertices S.adj (D ++ pts))
        (S.alive.filter (· ∉ D ++ pts)))
        (liveTerminalSet (Algorithm.deleteVertices S.adj (D ++ pts))
          (S.alive.filter (· ∉ D ++ pts)) (kept.map Prod.fst))
        (fun v => capacityOf (kept.map Prod.fst) (kept.map Prod.snd) v.1)
        (fun v => S.weights.getD v.1 0))
    (hpart'_len : part'.length = I.n)
    (hpart'_unchanged : ∀ x, x ∉ D ++ pts → part'.getD x 0 = S.part.getD x 0)
    (hpart'_D : ∀ t ∈ D, part'.getD t 0 = t)
    (hpart'_M : ∀ pt ∈ M, part'.getD pt.1 0 = pt.2) :
    let kept := (S.terminals.zip S.capacities).filter (·.1 ∉ D)
    GLWInv I { S with
      adj := Algorithm.deleteVertices S.adj (D ++ pts)
      alive := S.alive.filter (· ∉ D ++ pts)
      terminals := kept.map Prod.fst
      capacities := kept.map Prod.snd
      part := part' } := by
  intro kept
  have hkept_fst : kept.map Prod.fst = S.terminals.filter (· ∉ D) :=
    kept_map_fst_eq h.capacities_len
  let S' : Algorithm.GLWState :=
    { S with
      adj := Algorithm.deleteVertices S.adj (D ++ pts)
      alive := S.alive.filter (· ∉ D ++ pts)
      terminals := kept.map Prod.fst
      capacities := kept.map Prod.snd
      part := part' }
  obtain ⟨hpm, hpds⟩ := roundAndRemove_part_props (S' := S') h hD_sub hM hpts_iff hpts_nt
    hX_sub_alive rfl hpart'_unchanged hpart'_D hpart'_M
  exact
    { adj_len := by rw [deleteVertices_length, h.adj_len]
      weights_eq := h.weights_eq
      part_len := hpart'_len
      alive_nodup := h.alive_nodup.filter _
      alive_lt := fun v hv => h.alive_lt v (List.mem_filter.mp hv).left
      terminals_nodup := by dsimp only [S']; rw [hkept_fst]; exact h.terminals_nodup.filter _
      terminals_sub_alive := fun t ht => by
        dsimp only [S'] at ht ⊢; rw [hkept_fst, List.mem_filter] at ht
        refine List.mem_filter.mpr ⟨h.terminals_sub_alive t ht.left, decide_eq_true ?_⟩
        rw [List.mem_append, not_or]
        exact ⟨decide_eq_true_iff.mp ht.right, fun hp =>
          (mem_nonterminals_iff.mp (hpts_nt t hp)).right ht.left⟩
      terminals_iff_orig := fun v hv => by
        dsimp only [S'] at hv ⊢; rw [List.mem_filter] at hv
        have hvD : v ∉ D := fun hm => (decide_eq_true_iff.mp hv.right) (List.mem_append_left pts hm)
        rw [hkept_fst, List.mem_filter]
        simp only [decide_eq_true_eq, hvD, not_false_eq_true, and_true]
        exact h.terminals_iff_orig v hv.left
      capacities_len := by simp only [List.length_map]
      isLiveAdj := h.isLiveAdj.deleteVertices (D ++ pts)
      isNormalized := h.isNormalized.deleteVertices (D ++ pts) (fun x hx => by
        dsimp only [S'] at hx; rw [hkept_fst, List.mem_filter] at hx; exact hx.left)
      split_cond := hsplit
      edge_lift := roundAndRemove_edge_lift h hX_sub_alive rfl rfl hkept_fst hpart'_unchanged
      part_mem_orig := hpm
      part_dead_term_self := hpds
      part_connected := roundAndRemove_part_connected h hD_sub hM hpts_iff hpts_nt hX_sub_alive
        rfl hpart'_unchanged hpart'_D hpart'_M
      live_weight_eq := roundAndRemove_live_weight_eq (S' := S') h hD_sub hM hpts_iff
        hX_sub_alive rfl rfl rfl hkept_fst hpart'_unchanged hpart'_M
      dead_weight_le := roundAndRemove_dead_weight_le (S' := S') h hD_nd hD_sub hcap_pos hM
        hpts_iff hpts_nt hX_sub_alive rfl hkept_fst hpart'_unchanged hpart'_M }

/-- **RoundAndRemove step** (Algorithm 5, Lemmas 5.6–5.8), for any matching oracle:
On a state `S` satisfying `GLWInv I S` with positive capacities and no saturating matching from
`S.nonterminals` to `S.terminals`, `S.roundAndRemoveWith matchOracle` succeeds and returns
`some S'` preserving `GLWInv I` with `glwMeasure S' < glwMeasure S`. -/
theorem roundAndRemoveWith_step {I : WeightedInstance} {S : Algorithm.GLWState}
    {matchOracle : Algorithm.MatchingOracle} (hMatch : IsMatchingOracle matchOracle)
    (h : GLWInv I S) (hcap_pos : S.capacities.findIdx? (· = 0) = none)
    (hnoMatch : matchOracle S.adj S.nonterminals S.terminals = none) :
    ∃ S', S.roundAndRemoveWith matchOracle = some S' ∧
      GLWInv I S' ∧ glwMeasure S' < glwMeasure S := by
  obtain ⟨hD_nd, hD_ne, hD_sub, hmin⟩ := hallDeficientSetWith_spec hMatch h hnoMatch
  set D := S.hallDeficientSetWith matchOracle
  set tD := D.headD 0
  set pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
  set kept := (S.terminals.zip S.capacities).filter (·.1 ∉ D)
  obtain ⟨M, hM_eq, hM, hpts_iff⟩ := roundAndRemove_matching hMatch h hD_nd hD_ne hD_sub hmin
  have htD_mem : tD ∈ D := by
    cases hD : D with
    | nil => exact absurd hD hD_ne
    | cons a xs => simp only [tD, hD, List.headD_cons, List.mem_cons, true_or]
  have hpts_nt : ∀ p ∈ pts, p ∈ S.nonterminals := fun p hp => (List.mem_filter.mp hp).left
  have hX_sub_alive : ∀ x ∈ D ++ pts, x ∈ S.alive := fun x hx => by
    rcases List.mem_append.mp hx with hxD | hxP
    · exact h.terminals_sub_alive x (hD_sub x hxD)
    · exact (mem_nonterminals_iff.mp (hpts_nt x hxP)).left
  set part' := M.foldl (fun part pt => (part.set pt.2 pt.2).set pt.1 pt.2) (S.part.set tD tD)
  obtain ⟨hpart'_len, hpart'_unchanged, hpart'_D, hpart'_M⟩ :=
    roundAndRemove_foldl_part h hD_nd hD_sub htD_mem hM hpts_iff hpts_nt
  let S' : Algorithm.GLWState :=
    { S with
      adj := Algorithm.deleteVertices S.adj (D ++ pts)
      alive := S.alive.filter (· ∉ D ++ pts)
      terminals := kept.map Prod.fst
      capacities := kept.map Prod.snd
      part := part' }
  have hinv' : GLWInv I S' :=
    roundAndRemove_glwInv h hcap_pos hD_nd hD_sub hM hpts_iff hpts_nt hX_sub_alive
      (roundAndRemove_splitCond h hD_sub hmin) hpart'_len hpart'_unchanged hpart'_D hpart'_M
  refine ⟨S', ?_, hinv', ?_⟩
  · unfold Algorithm.GLWState.roundAndRemoveWith
    -- Expose the `Option.bind` in `do`-notation so `hM_eq` rewrites directly.
    change (matchOracle S.adj pts (D.erase tD)).bind _ = some S'
    rw [hM_eq]; rfl
  · unfold glwMeasure; dsimp only [S']
    have hlt_alive : (S.alive.filter (· ∉ D ++ pts)).length < S.alive.length :=
      length_filter_lt_of_mem_false (h.terminals_sub_alive tD (hD_sub tD htD_mem))
        (by simp only [decide_eq_false_iff_not, not_not]; exact List.mem_append_left pts htD_mem)
    have hle_edges := numEdges_deleteVertices_le S.adj (D ++ pts)
    omega

/-- **RoundAndRemove step** (Algorithm 5, Lemmas 5.6–5.8):
On a state `S` satisfying `GLWInv I S` with positive capacities and no saturating matching from
`S.nonterminals` to `S.terminals`, `S.roundAndRemove` succeeds and returns `some S'` preserving
`GLWInv I` with `glwMeasure S' < glwMeasure S`. -/
theorem roundAndRemove_step {I : WeightedInstance} {S : Algorithm.GLWState} (h : GLWInv I S)
    (hcap_pos : S.capacities.findIdx? (· = 0) = none)
    (hnoMatch : Algorithm.terminalMatching S.adj S.nonterminals S.terminals = none) :
    ∃ S', S.roundAndRemove = some S' ∧ GLWInv I S' ∧ glwMeasure S' < glwMeasure S :=
  roundAndRemoveWith_step terminalMatching_isMatchingOracle h hcap_pos hnoMatch

end RoundAndRemoveStep

end Papers.arxiv_2608_30945

end
