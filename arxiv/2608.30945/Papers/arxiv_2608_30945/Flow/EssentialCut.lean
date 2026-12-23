/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2608_30945.Algorithm.Essential
public import Papers.arxiv_2608_30945.Basic.Network
public import Papers.arxiv_2608_30945.Cuts.Tightest
public import Papers.arxiv_2608_30945.Flow.EssentialFlow
public import Papers.arxiv_2608_30945.Statement.Instance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Count
import Papers.arxiv_2608_30945.Flow.EssentialNetwork

/-!
# The tightest minimum cut from a maximum flow (Proposition 3.2)

Formalizes paragraphs 3–7 of the proof of Proposition 3.2 (Section 3) for
`Algorithm.essentialNetwork`:
for any maximum flow `f` in `essentialNetwork adj ts v` from `s_in = 2n` to `s_out = 2n + 1`, let
`Reach` (`residualReachSet f`) be the set of nodes from which `s_out` is reachable in the residual
graph of `f`, and define the cut `prop32Cut f = (L, S, R)` by:
* `L = {x | x_in ∈ Reach ∧ x_out ∈ Reach}`,
* `S = {x | x_in ∉ Reach ∧ x_out ∈ Reach}`,
* `R = {x | x_in ∉ Reach ∧ x_out ∉ Reach}`.

We prove:
* `proposition_3_2_in_reach_imp_out_reach`: `x_in ∈ Reach → x_out ∈ Reach` (paragraph 3).
* `proposition_3_2_cut_separates`: `prop32Cut f` separates `v` from `T` (paragraph 4).
* `proposition_3_2_cut_size_eq`: `(prop32Cut f).size = κ_G(v)` (paragraph 5).
* `proposition_3_2_cut_isMinCut`: `prop32Cut f` is a minimum cut separating `v` from `T`.
* `proposition_3_2_cut_subset`: for every minimum cut `C'`, `L(C) ⊆ L(C')` and `R(C') ⊆ R(C)`
  (paragraphs 6–7).
* `proposition_3_2_cut_eq_tightestMinCut`: `prop32Cut f = tightestMinCut G T v`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.Algorithm

open Cslib.Algorithms.Lean.MaxFlow MaxFlow

/-- The set `Reach` of nodes in `essentialNetwork adj ts v` from which `t` (`s_out`) can be
reached in the residual graph of `f` (Proposition 3.2, paragraph 3). -/
noncomputable def residualReachSet {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    {s t : Fin (essentialNetwork adj ts v).length}
    (f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow) :
    Finset (Fin (essentialNetwork adj ts v).length) :=
  letI := Classical.decPred fun z => Relation.ReflTransGen (fun a b => 0 < f.resCap a b) z t
  Finset.univ.filter fun z => Relation.ReflTransGen (fun a b => 0 < f.resCap a b) z t

/-- The cut `C = (L, S, R)` built from `Reach` in Proposition 3.2 (paragraph 4):
`L` has both copies of `x` in `Reach`, `S` has only `x_out` in `Reach`, and `R` has neither. -/
noncomputable def prop32Cut {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    {s t : Fin (essentialNetwork adj ts v).length}
    (f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow) :
    Cut (Fin adj.length) :=
  let R := residualReachSet f
  { L := Finset.univ.filter fun x => essInNode adj ts v x ∈ R ∧ essOutNode adj ts v x ∈ R
    S := Finset.univ.filter fun x => essInNode adj ts v x ∉ R ∧ essOutNode adj ts v x ∈ R
    R := Finset.univ.filter fun x => essInNode adj ts v x ∉ R ∧ essOutNode adj ts v x ∉ R }

/-- Membership in `residualReachSet f` is reachability to the sink in the residual graph of `f`. -/
theorem mem_residualReachSet {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    {s t : Fin (essentialNetwork adj ts v).length}
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    {z : Fin (essentialNetwork adj ts v).length} :
    z ∈ residualReachSet f ↔ Relation.ReflTransGen (fun a b => 0 < f.resCap a b) z t := by
  classical
  simp only [residualReachSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for the left side `L` of `prop32Cut f`. -/
theorem mem_prop32Cut_L {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    {s t : Fin (essentialNetwork adj ts v).length}
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow} {x : Fin adj.length} :
    x ∈ (prop32Cut f).L ↔
      essInNode adj ts v x ∈ residualReachSet f ∧ essOutNode adj ts v x ∈ residualReachSet f := by
  simp only [prop32Cut, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for the separator `S` of `prop32Cut f`. -/
theorem mem_prop32Cut_S {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    {s t : Fin (essentialNetwork adj ts v).length}
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow} {x : Fin adj.length} :
    x ∈ (prop32Cut f).S ↔
      essInNode adj ts v x ∉ residualReachSet f ∧ essOutNode adj ts v x ∈ residualReachSet f := by
  simp only [prop32Cut, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for the right side `R` of `prop32Cut f`. -/
theorem mem_prop32Cut_R {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    {s t : Fin (essentialNetwork adj ts v).length}
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow} {x : Fin adj.length} :
    x ∈ (prop32Cut f).R ↔
      essInNode adj ts v x ∉ residualReachSet f ∧ essOutNode adj ts v x ∉ residualReachSet f := by
  simp only [prop32Cut, Finset.mem_filter, Finset.mem_univ, true_and]

section CutProof

variable {adj : List (List ℕ)} {ts : List ℕ} {v : Fin adj.length}

private theorem mem_terminalSetOf_iff_cut {n : ℕ} {ts : List ℕ} {x : Fin n} :
    x ∈ terminalSetOf n ts ↔ (x : ℕ) ∈ ts := by
  simp only [terminalSetOf, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_terminalSetOf_le_ts_length (n : ℕ) (ts : List ℕ) :
    (terminalSetOf n ts).card ≤ ts.length := by
  have hsub : (terminalSetOf n ts).image Fin.val ⊆ ts.toFinset := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact List.mem_toFinset.mpr (mem_terminalSetOf_iff_cut.mp hx)
  calc (terminalSetOf n ts).card
      = ((terminalSetOf n ts).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ ts.toFinset.card := Finset.card_le_card hsub
    _ ≤ ts.length := List.toFinset_card_le ts

private theorem sink_mem_residualReachSet {s t : Fin (essentialNetwork adj ts v).length}
    (f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow) :
    t ∈ residualReachSet f :=
  mem_residualReachSet.mpr Relation.ReflTransGen.refl

private theorem src_not_mem_residualReachSet {s t : Fin (essentialNetwork adj ts v).length}
    (hst : s ≠ t) {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    (hf : f.IsMaxFlow) :
    s ∉ residualReachSet f := by
  intro hs_mem
  have hreach := mem_residualReachSet.mp hs_mem
  obtain ⟨p, hnd, hhead, hlast, harcs⟩ := exists_nodup_list_of_reflTransGen hreach
  have hno := (f.isMaxFlow_iff_not_exists_augmentingPath hst).mp hf
  exact hno ⟨p, hnd, hhead, hlast, harcs⟩

/-- Paragraph 3 of the proof of Proposition 3.2: if `x_in ∈ Reach`, then `x_out ∈ Reach`. -/
theorem proposition_3_2_in_reach_imp_out_reach
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    (f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow)
    {x : Fin adj.length} (hx : essInNode adj ts v x ∈ residualReachSet f) :
    essOutNode adj ts v x ∈ residualReachSet f := by
  have hs_eq : s = essSrcNode adj ts v := Fin.ext hs
  have ht_eq : t = essSinkNode adj ts v := Fin.ext ht
  by_cases hpos : 0 < f (essInNode adj ts v x) (essOutNode adj ts v x)
  · have hrev : 0 < f.resCap (essOutNode adj ts v x) (essInNode adj ts v x) := by
      unfold Network.Flow.resCap
      omega
    exact mem_residualReachSet.mpr (Relation.ReflTransGen.head hrev (mem_residualReachSet.mp hx))
  · have hzero : f (essInNode adj ts v x) (essOutNode adj ts v x) = 0 := Nat.eq_zero_of_not_pos hpos
    have hout : ∀ w, f (essInNode adj ts v x) w = 0 := by
      intro w
      by_cases hw : w = essOutNode adj ts v x
      · exact hw ▸ hzero
      · have hle := f.le_cap (essInNode adj ts v x) w
        dsimp only [MaxFlow.network, essInNode] at hle
        have hw_lt : w.val < 2 * adj.length + 2 := length_essentialNetwork adj ts v ▸ w.isLt
        rw [entry_essentialNetwork_in adj ts v x.isLt hw_lt] at hle
        have hne : w.val ≠ 2 * x.val + 1 := fun h => hw (Fin.ext h)
        rw [ite_eq_right hne] at hle
        exact Nat.eq_zero_of_le_zero hle
    have hcons : ∑ u, f u (essInNode adj ts v x) = ∑ w, f (essInNode adj ts v x) w :=
      f.conserve (essInNode adj ts v x)
        (hs_eq ▸ essInNode_ne_essSrcNode x) (ht_eq ▸ essInNode_ne_essSinkNode x)
    have hin_sum : ∑ u, f u (essInNode adj ts v x) = 0 := by
      rw [hcons]
      exact Finset.sum_eq_zero fun w _ => hout w
    have hin : ∀ u, f u (essInNode adj ts v x) = 0 := fun u =>
      Finset.sum_eq_zero_iff.mp hin_sum u (Finset.mem_univ u)
    rcases Relation.ReflTransGen.cases_head (mem_residualReachSet.mp hx) with heq | ⟨w, hstep, hw⟩
    · exact absurd (heq.trans ht_eq) (essInNode_ne_essSinkNode x)
    · have hcap_pos : 0 < entry (essentialNetwork adj ts v) (essInNode adj ts v x) w := by
        unfold Network.Flow.resCap at hstep
        dsimp only [MaxFlow.network] at hstep
        rw [hout w, hin w, Nat.sub_zero, Nat.add_zero] at hstep
        exact hstep
      have hw_lt : w.val < 2 * adj.length + 2 := length_essentialNetwork adj ts v ▸ w.isLt
      dsimp only [essInNode] at hcap_pos
      rw [entry_essentialNetwork_in adj ts v x.isLt hw_lt] at hcap_pos
      by_cases hwx : w.val = 2 * x.val + 1
      · have hweq : w = essOutNode adj ts v x := Fin.ext hwx
        exact mem_residualReachSet.mpr (hweq ▸ hw)
      · rw [ite_eq_right hwx] at hcap_pos
        exact absurd hcap_pos (Nat.lt_irrefl 0)

/-- The complement `V(H) \ Reach` is an `s_in`–`s_out` network cut of capacity `κ_G(v)`. -/
private theorem cutCapacity_compl_reach_eq
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts)
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    (hf : f.IsMaxFlow) :
    (MaxFlow.network (essentialNetwork adj ts v) s t).IsCut
        (Finset.univ \ residualReachSet f) ∧
      (MaxFlow.network (essentialNetwork adj ts v) s t).cutCapacity
        (Finset.univ \ residualReachSet f) =
        terminalConnectivity (graphOf adj) (terminalSetOf adj.length ts) v := by
  have hst : s ≠ t :=
    fun h => essSrcNode_ne_essSinkNode ((Fin.ext hs).symm.trans (h.trans (Fin.ext ht)))
  have hcut : (MaxFlow.network (essentialNetwork adj ts v) s t).IsCut
      (Finset.univ \ residualReachSet f) :=
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, src_not_mem_residualReachSet hst hf⟩,
      fun h => (Finset.mem_sdiff.mp h).2 (sink_mem_residualReachSet f)⟩
  have hzero : ∀ a ∈ Finset.univ \ residualReachSet f,
      ∀ b ∈ Finset.univ \ (Finset.univ \ residualReachSet f), f.resCap a b = 0 := by
    intro a ha b hb
    have ha_nr : a ∉ residualReachSet f := (Finset.mem_sdiff.mp ha).2
    have hb_r : b ∈ residualReachSet f := by
      have hnb := (Finset.mem_sdiff.mp hb).2
      by_contra h
      exact hnb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, h⟩)
    by_contra hpos
    have hlt : 0 < f.resCap a b := Nat.pos_of_ne_zero hpos
    exact ha_nr (mem_residualReachSet.mpr
      (Relation.ReflTransGen.head hlt (mem_residualReachSet.mp hb_r)))
  have hval_cap := f.value_eq_cutCapacity_of_resCap_eq_zero hcut hzero
  have hval_k := isMaxFlow_value_eq_terminalConnectivity hadj hterm hts_lt hv hs ht hf
  refine ⟨hcut, ?_⟩
  omega

/-- No arc of capacity at least `K = ts.length + 1` can enter `Reach` from outside `Reach`. -/
private theorem not_cross_reach_of_K_le_cap
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts)
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    (hf : f.IsMaxFlow)
    {a b : Fin (essentialNetwork adj ts v).length}
    (ha : a ∉ residualReachSet f) (hb : b ∈ residualReachSet f) :
    ¬(ts.length + 1 ≤ entry (essentialNetwork adj ts v) a b) := by
  intro hK
  have hcap_eq := (cutCapacity_compl_reach_eq hadj hterm hts_lt hv hs ht hf).2
  have hk_lt : terminalConnectivity (graphOf adj) (terminalSetOf adj.length ts) v < ts.length + 1 :=
    Nat.lt_succ_of_le ((terminalConnectivity_le_card_terminals _ _ _).trans
      (card_terminalSetOf_le_ts_length adj.length ts))
  have haU : a ∈ Finset.univ \ residualReachSet f := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
  have hbU : b ∈ Finset.univ \ (Finset.univ \ residualReachSet f) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun h => (Finset.mem_sdiff.mp h).2 hb⟩
  have hle_cut : entry (essentialNetwork adj ts v) a b ≤
      (MaxFlow.network (essentialNetwork adj ts v) s t).cutCapacity
        (Finset.univ \ residualReachSet f) := by
    unfold Network.cutCapacity
    dsimp only [MaxFlow.network]
    have hinner : entry (essentialNetwork adj ts v) a b ≤
        ∑ w ∈ Finset.univ \ (Finset.univ \ residualReachSet f),
          entry (essentialNetwork adj ts v) a w :=
      Finset.single_le_sum (f := fun w : Fin (essentialNetwork adj ts v).length =>
        entry (essentialNetwork adj ts v) a w) (fun _ _ => Nat.zero_le _) hbU
    have houter : (∑ w ∈ Finset.univ \ (Finset.univ \ residualReachSet f),
          entry (essentialNetwork adj ts v) a w) ≤
        ∑ u ∈ Finset.univ \ residualReachSet f,
          ∑ w ∈ Finset.univ \ (Finset.univ \ residualReachSet f),
            entry (essentialNetwork adj ts v) u w :=
      Finset.single_le_sum (f := fun u : Fin (essentialNetwork adj ts v).length =>
        ∑ w ∈ Finset.univ \ (Finset.univ \ residualReachSet f),
          entry (essentialNetwork adj ts v) u w) (fun _ _ => Nat.zero_le _) haU
    exact hinner.trans houter
  omega

/-- Neither `v_in` nor `v_out` belongs to `residualReachSet f` for a maximum flow `f`. -/
private theorem v_not_mem_residualReachSet
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts) {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow} (hf : f.IsMaxFlow) :
    essInNode adj ts v v ∉ residualReachSet f ∧ essOutNode adj ts v v ∉ residualReachSet f := by
  have hs_eq : s = essSrcNode adj ts v := Fin.ext hs
  have hst : s ≠ t := fun h => essSrcNode_ne_essSinkNode (hs_eq.symm.trans (h.trans (Fin.ext ht)))
  have hnot_cross := fun {a b} ha hb =>
    not_cross_reach_of_K_le_cap hadj hterm hts_lt hv hs ht hf (a := a) (b := b) ha hb
  have hv_in : essInNode adj ts v v ∉ residualReachSet f := fun hmem => by
    refine hnot_cross (src_not_mem_residualReachSet hst hf) hmem ?_
    rw [hs_eq]; dsimp only [essSrcNode, essInNode]
    rw [entry_essentialNetwork_src adj ts v (by omega)]; simp only [↓reduceIte, le_refl]
  refine ⟨hv_in, fun hmem => ?_⟩
  refine hnot_cross hv_in hmem ?_
  dsimp only [essInNode, essOutNode]
  rw [entry_essentialNetwork_in adj ts v v.isLt (by omega)]; simp only [↓reduceIte, le_refl]

/-- Paragraph 4 of the proof of Proposition 3.2: `prop32Cut f` separates `v` from `T` in `G`. -/
theorem proposition_3_2_cut_separates
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts)
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    (hf : f.IsMaxFlow) :
    (prop32Cut f).Separates (graphOf adj) (terminalSetOf adj.length ts) v := by
  have ht_eq : t = essSinkNode adj ts v := Fin.ext ht
  have hnot_cross := fun {a b} ha hb =>
    not_cross_reach_of_K_le_cap hadj hterm hts_lt hv hs ht hf (a := a) (b := b) ha hb
  have hv_R := mem_prop32Cut_R.mpr (v_not_mem_residualReachSet hadj hterm hts_lt hv hs ht hf)
  refine ⟨?_, ?_, ?_, ?_, hv_R, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun x hxL hxS =>
      (mem_prop32Cut_S.mp hxS).1 (mem_prop32Cut_L.mp hxL).1
  · exact Finset.disjoint_left.mpr fun x hxL hxR =>
      (mem_prop32Cut_R.mp hxR).1 (mem_prop32Cut_L.mp hxL).1
  · exact Finset.disjoint_left.mpr fun x hxS hxR =>
      (mem_prop32Cut_R.mp hxR).2 (mem_prop32Cut_S.mp hxS).2
  · intro x
    by_cases hin : essInNode adj ts v x ∈ residualReachSet f
    · exact .inl (mem_prop32Cut_L.mpr ⟨hin, proposition_3_2_in_reach_imp_out_reach hs ht f hin⟩)
    · by_cases hout : essOutNode adj ts v x ∈ residualReachSet f
      · exact .inr (.inl (mem_prop32Cut_S.mpr ⟨hin, hout⟩))
      · exact .inr (.inr (mem_prop32Cut_R.mpr ⟨hin, hout⟩))
  · refine Finset.disjoint_left.mpr fun x hxT hxR => ?_
    refine hnot_cross (mem_prop32Cut_R.mp hxR).2 (sink_mem_residualReachSet f) ?_
    rw [ht_eq]; dsimp only [essOutNode, essSinkNode]
    rw [entry_essentialNetwork_out_sink adj ts v x.isLt]
    exact Nat.le_mul_of_pos_left _ (List.count_pos_iff.mpr (mem_terminalSetOf_iff_cut.mp hxT))
  · intro x hxR y hyL hxy
    refine hnot_cross (mem_prop32Cut_R.mp hxR).2 (mem_prop32Cut_L.mp hyL).1 ?_
    dsimp only [essOutNode, essInNode]
    rw [entry_essentialNetwork_out_in adj ts v x.isLt y.isLt]
    exact Nat.le_mul_of_pos_left _ (List.count_pos_iff.mpr hxy)

/-- Every positive-capacity arc leaving `essOutNode adj ts v x` has capacity at least `K`. -/
private theorem K_le_entry_of_pos_from_out (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    {x : Fin adj.length} {b : Fin (essentialNetwork adj ts v).length}
    (hpos : 0 < entry (essentialNetwork adj ts v) (essOutNode adj ts v x) b) :
    ts.length + 1 ≤ entry (essentialNetwork adj ts v) (essOutNode adj ts v x) b := by
  rcases essNode_cases b with rfl | rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · dsimp only [essOutNode, essSrcNode] at hpos
    rw [entry_essentialNetwork_into_src hadj ts v.isLt] at hpos
    exact absurd hpos (Nat.lt_irrefl 0)
  · dsimp only [essOutNode, essSinkNode] at hpos ⊢
    rw [entry_essentialNetwork_out_sink adj ts v x.isLt] at hpos ⊢
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hpos)
  · dsimp only [essOutNode, essInNode] at hpos ⊢
    rw [entry_essentialNetwork_out_in adj ts v x.isLt y.isLt] at hpos ⊢
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hpos)
  · dsimp only [essOutNode] at hpos
    rw [entry_essentialNetwork_out_out adj ts v x.isLt y.isLt] at hpos
    exact absurd hpos (Nat.lt_irrefl 0)

/-- Every crossing arc of `(V(H) \ Reach, Reach)` with positive capacity is a unit split arc of
some vertex in `S(prop32Cut f)`. -/
private theorem crossing_arc_eq_split
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts)
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    (hf : f.IsMaxFlow)
    {a b : Fin (essentialNetwork adj ts v).length}
    (ha : a ∉ residualReachSet f) (hb : b ∈ residualReachSet f)
    (hpos : 0 < entry (essentialNetwork adj ts v) a b) :
    ∃ x ∈ (prop32Cut f).S, a = essInNode adj ts v x ∧ b = essOutNode adj ts v x ∧
      entry (essentialNetwork adj ts v) a b = 1 := by
  have hnotK := not_cross_reach_of_K_le_cap hadj hterm hts_lt hv hs ht hf ha hb
  have hb_lt : b.val < 2 * adj.length + 2 := length_essentialNetwork adj ts v ▸ b.isLt
  rcases essNode_cases a with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · dsimp only [essSrcNode] at hpos hnotK
    rw [entry_essentialNetwork_src adj ts v hb_lt] at hpos hnotK
    split_ifs at hpos hnotK
    · exact absurd le_rfl hnotK
    · exact absurd hpos (Nat.lt_irrefl 0)
  · dsimp only [essSinkNode] at hpos
    rw [entry_essentialNetwork_from_sink adj hts_lt] at hpos
    exact absurd hpos (Nat.lt_irrefl 0)
  · dsimp only [essInNode] at hpos hnotK
    rw [entry_essentialNetwork_in adj ts v x.isLt hb_lt] at hpos hnotK
    by_cases hbx : b.val = 2 * x.val + 1
    · have hbeq : b = essOutNode adj ts v x := Fin.ext hbx
      rw [ite_eq_left hbx] at hpos hnotK
      by_cases hxv : (x : ℕ) = (v : ℕ)
      · rw [ite_eq_left hxv] at hnotK; exact absurd le_rfl hnotK
      · refine ⟨x, mem_prop32Cut_S.mpr ⟨ha, hbeq ▸ hb⟩, rfl, hbeq, ?_⟩
        dsimp only [essInNode]
        rw [entry_essentialNetwork_in adj ts v x.isLt hb_lt, ite_eq_left hbx, ite_eq_right hxv]
    · rw [ite_eq_right hbx] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
  · exact absurd (K_le_entry_of_pos_from_out hadj hpos) hnotK

/-- Row-sum formula across `(V(H) \ Reach, Reach)`: each node `a ∉ Reach` contributes `1` if it is
`x_in` for `x ∈ (prop32Cut f).S` and `0` otherwise. -/
private theorem prop32Cut_row_sum
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts) {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow} (hf : f.IsMaxFlow)
    {a : Fin (essentialNetwork adj ts v).length} (ha : a ∉ residualReachSet f) :
    (∑ b ∈ residualReachSet f, entry (essentialNetwork adj ts v) a b) =
      if a ∈ (prop32Cut f).S.image (essInNode adj ts v) then 1 else 0 := by
  have hsep := proposition_3_2_cut_separates hadj hterm hts_lt hv hs ht hf
  by_cases himg : a ∈ (prop32Cut f).S.image (essInNode adj ts v)
  · rw [ite_eq_left himg]
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp himg
    have hxv : (x : ℕ) ≠ (v : ℕ) := fun h =>
      Finset.disjoint_left.mp hsep.disjoint_SR hxS (Fin.ext h ▸ hsep.mem_R)
    rw [Finset.sum_eq_single (essOutNode adj ts v x)]
    · dsimp only [essInNode, essOutNode]
      rw [entry_essentialNetwork_in adj ts v x.isLt (by omega), ite_eq_left rfl, ite_eq_right hxv]
    · intro b _ hne
      have hne' : b.val ≠ 2 * x.val + 1 := fun h => hne (Fin.ext h)
      dsimp only [essInNode]
      rw [entry_essentialNetwork_in adj ts v x.isLt (length_essentialNetwork adj ts v ▸ b.isLt),
        ite_eq_right hne']
    · intro hnm; exact absurd (mem_prop32Cut_S.mp hxS).2 hnm
  · rw [ite_eq_right himg]
    refine Finset.sum_eq_zero fun b hb => ?_
    by_contra hne
    obtain ⟨x, hxS, rfl, _, _⟩ :=
      crossing_arc_eq_split hadj hterm hts_lt hv hs ht hf ha hb (Nat.pos_of_ne_zero hne)
    exact himg (Finset.mem_image_of_mem _ hxS)

/-- Paragraph 5 of the proof of Proposition 3.2: `(prop32Cut f).size = κ_G(v)`. -/
theorem proposition_3_2_cut_size_eq
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts)
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    (hf : f.IsMaxFlow) :
    (prop32Cut f).size = terminalConnectivity (graphOf adj) (terminalSetOf adj.length ts) v := by
  have hcap_eq := (cutCapacity_compl_reach_eq hadj hterm hts_lt hv hs ht hf).2
  let U := Finset.univ \ residualReachSet f
  have hcompl : Finset.univ \ U = residualReachSet f := by
    ext z; simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  have hsub : (prop32Cut f).S.image (essInNode adj ts v) ⊆ U := by
    intro a ha
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (mem_prop32Cut_S.mp hxS).1⟩
  have hsum : (MaxFlow.network (essentialNetwork adj ts v) s t).cutCapacity U =
      (prop32Cut f).S.card := by
    unfold Network.cutCapacity; dsimp only [MaxFlow.network]
    rw [hcompl, Finset.sum_congr rfl fun a ha =>
        prop32Cut_row_sum hadj hterm hts_lt hv hs ht hf (Finset.mem_sdiff.mp ha).2,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, Nat.cast_id,
      Finset.card_image_of_injective _ essInNode_injective]
  rw [Cut.size, ← hsum, hcap_eq]

/-- `prop32Cut f` is a minimum cut separating `v` from `T`. -/
theorem proposition_3_2_cut_isMinCut
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts)
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    (hf : f.IsMaxFlow) :
    (prop32Cut f).IsMinCut (graphOf adj) (terminalSetOf adj.length ts) v :=
  ⟨proposition_3_2_cut_separates hadj hterm hts_lt hv hs ht hf,
    proposition_3_2_cut_size_eq hadj hterm hts_lt hv hs ht hf⟩

/-- The network cut `X` constructed from an arbitrary cut `C'` separating `v` from `T`
(Proposition 3.2, paragraph 6): `s_in ∈ X`, `x_in ∈ X` for `x ∉ C'.L`, `x_out ∈ X` for
`x ∈ C'.R`. -/
private noncomputable def networkCutOfCut (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ)
    (C' : Cut (Fin adj.length)) : Finset (Fin (essentialNetwork adj ts v).length) :=
  letI := Classical.decPred fun z : Fin (essentialNetwork adj ts v).length =>
    z = essSrcNode adj ts v ∨
      (∃ x, z = essInNode adj ts v x ∧ x ∉ C'.L) ∨
      (∃ x, z = essOutNode adj ts v x ∧ x ∈ C'.R)
  Finset.univ.filter fun z =>
    z = essSrcNode adj ts v ∨
      (∃ x, z = essInNode adj ts v x ∧ x ∉ C'.L) ∨
      (∃ x, z = essOutNode adj ts v x ∧ x ∈ C'.R)

private theorem mem_networkCutOfCut {C' : Cut (Fin adj.length)}
    {z : Fin (essentialNetwork adj ts v).length} :
    z ∈ networkCutOfCut adj ts v C' ↔
      z = essSrcNode adj ts v ∨
        (∃ x, z = essInNode adj ts v x ∧ x ∉ C'.L) ∨
        (∃ x, z = essOutNode adj ts v x ∧ x ∈ C'.R) := by
  classical
  simp only [networkCutOfCut, Finset.mem_filter, Finset.mem_univ, true_and]

/-- No arc leaves `essSrcNode` across `networkCutOfCut adj ts v C'`. -/
private theorem networkCutOfCut_row_src {C' : Cut (Fin adj.length)}
    (hC' : C'.Separates (graphOf adj) (terminalSetOf adj.length ts) v) :
    (∑ b ∈ Finset.univ \ networkCutOfCut adj ts v C',
      entry (essentialNetwork adj ts v) (essSrcNode adj ts v) b) = 0 := by
  refine Finset.sum_eq_zero fun b hb => ?_
  have hb_nX : b ∉ networkCutOfCut adj ts v C' := (Finset.mem_sdiff.mp hb).2
  dsimp only [essSrcNode]
  rw [entry_essentialNetwork_src adj ts v (length_essentialNetwork adj ts v ▸ b.isLt)]
  by_cases hbv : b.val = 2 * v.val
  · have hv_nL : v ∉ C'.L := Finset.disjoint_right.mp hC'.disjoint_LR hC'.mem_R
    exact absurd (mem_networkCutOfCut.mpr (.inr (.inl ⟨v, Fin.ext hbv, hv_nL⟩))) hb_nX
  · exact ite_eq_right hbv

/-- Crossing capacity leaving `essInNode adj ts v x` (for `x ∉ C'.L`) across
`networkCutOfCut adj ts v C'`: equals `1` if `x ∈ C'.S` and `0` otherwise. -/
private theorem networkCutOfCut_row_in {C' : Cut (Fin adj.length)}
    (hC' : C'.Separates (graphOf adj) (terminalSetOf adj.length ts) v)
    {x : Fin adj.length} (hx_nL : x ∉ C'.L) :
    (∑ b ∈ Finset.univ \ networkCutOfCut adj ts v C',
      entry (essentialNetwork adj ts v) (essInNode adj ts v x) b) =
      if essInNode adj ts v x ∈ C'.S.image (essInNode adj ts v) then 1 else 0 := by
  let X := networkCutOfCut adj ts v C'
  by_cases hxS : x ∈ C'.S
  · rw [ite_eq_left (Finset.mem_image_of_mem _ hxS)]
    have hx_nR : x ∉ C'.R := (hC'.mem_S_iff.mp hxS).2
    have hxv : (x : ℕ) ≠ (v : ℕ) := fun h => hx_nR (Fin.ext h ▸ hC'.mem_R)
    have hout_nX : essOutNode adj ts v x ∉ X := fun h => by
      rcases mem_networkCutOfCut.mp h with heq | ⟨y, heq, _⟩ | ⟨y, heq, hyR⟩
      · exact essOutNode_ne_essSrcNode x heq
      · exact essInNode_ne_essOutNode y x heq.symm
      · exact hx_nR (essOutNode_injective heq ▸ hyR)
    rw [Finset.sum_eq_single (essOutNode adj ts v x)]
    · dsimp only [essInNode, essOutNode]
      rw [entry_essentialNetwork_in adj ts v x.isLt (by omega), ite_eq_left rfl, ite_eq_right hxv]
    · intro b _ hne
      have hne' : b.val ≠ 2 * x.val + 1 := fun h => hne (Fin.ext h)
      dsimp only [essInNode]
      rw [entry_essentialNetwork_in adj ts v x.isLt (length_essentialNetwork adj ts v ▸ b.isLt),
        ite_eq_right hne']
    · intro hnm; exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hout_nX⟩) hnm
  · have hnm : essInNode adj ts v x ∉ C'.S.image (essInNode adj ts v) := fun h => by
      obtain ⟨y, hyS, heq⟩ := Finset.mem_image.mp h
      exact hxS (essInNode_injective heq ▸ hyS)
    rw [ite_eq_right hnm]
    have hxR : x ∈ C'.R := hC'.mem_R_iff.mpr ⟨hx_nL, hxS⟩
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb_nX : b ∉ X := (Finset.mem_sdiff.mp hb).2
    dsimp only [essInNode]
    rw [entry_essentialNetwork_in adj ts v x.isLt (length_essentialNetwork adj ts v ▸ b.isLt)]
    by_cases hbx : b.val = 2 * x.val + 1
    · exact absurd (mem_networkCutOfCut.mpr (.inr (.inr ⟨x, Fin.ext hbx, hxR⟩))) hb_nX
    · exact ite_eq_right hbx

/-- No arc leaves `essOutNode adj ts v x` (for `x ∈ C'.R`) across `networkCutOfCut adj ts v C'`. -/
private theorem networkCutOfCut_row_out (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    {C' : Cut (Fin adj.length)} (hC' : C'.Separates (graphOf adj) (terminalSetOf adj.length ts) v)
    {x : Fin adj.length} (hx_R : x ∈ C'.R) :
    (∑ b ∈ Finset.univ \ networkCutOfCut adj ts v C',
      entry (essentialNetwork adj ts v) (essOutNode adj ts v x) b) = 0 := by
  refine Finset.sum_eq_zero fun b hb => ?_
  have hb_nX : b ∉ networkCutOfCut adj ts v C' := (Finset.mem_sdiff.mp hb).2
  rcases essNode_cases b with rfl | rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · dsimp only [essOutNode, essSrcNode]
    exact entry_essentialNetwork_into_src hadj ts v.isLt _
  · dsimp only [essOutNode, essSinkNode]
    rw [entry_essentialNetwork_out_sink adj ts v x.isLt]
    have hx_nt : (x : ℕ) ∉ ts := fun hm =>
      Finset.disjoint_left.mp hC'.disjoint_T_R (mem_terminalSetOf_iff_cut.mpr hm) hx_R
    rw [List.count_eq_zero_of_not_mem hx_nt, Nat.zero_mul]
  · dsimp only [essOutNode, essInNode]
    rw [entry_essentialNetwork_out_in adj ts v x.isLt y.isLt]
    have hy_L : y ∈ C'.L := by
      by_contra hy_nL
      exact hb_nX (mem_networkCutOfCut.mpr (.inr (.inl ⟨y, rfl, hy_nL⟩)))
    rw [List.count_eq_zero_of_not_mem (hC'.no_edge x hx_R y hy_L), Nat.zero_mul]
  · dsimp only [essOutNode]
    exact entry_essentialNetwork_out_out adj ts v x.isLt y.isLt

/-- `networkCutOfCut adj ts v C'` is an `s_in`–`s_out` network cut of capacity `C'.size`. -/
private theorem networkCutOfCut_cap_eq
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    {C' : Cut (Fin adj.length)}
    (hC' : C'.Separates (graphOf adj) (terminalSetOf adj.length ts) v) :
    (MaxFlow.network (essentialNetwork adj ts v) s t).IsCut (networkCutOfCut adj ts v C') ∧
      (MaxFlow.network (essentialNetwork adj ts v) s t).cutCapacity
        (networkCutOfCut adj ts v C') = C'.size := by
  let X := networkCutOfCut adj ts v C'
  have hX_cut : (MaxFlow.network (essentialNetwork adj ts v) s t).IsCut X := by
    refine ⟨mem_networkCutOfCut.mpr (.inl (Fin.ext hs)), fun h => ?_⟩
    rcases mem_networkCutOfCut.mp h with heq | ⟨x, heq, _⟩ | ⟨x, heq, _⟩
    · exact essSrcNode_ne_essSinkNode (heq.symm.trans (Fin.ext ht))
    · exact essInNode_ne_essSinkNode x (heq.symm.trans (Fin.ext ht))
    · exact essOutNode_ne_essSinkNode x (heq.symm.trans (Fin.ext ht))
  have hrow : ∀ a ∈ X,
      (∑ b ∈ Finset.univ \ X, entry (essentialNetwork adj ts v) a b) =
        if a ∈ C'.S.image (essInNode adj ts v) then 1 else 0 := fun a ha => by
    rcases mem_networkCutOfCut.mp ha with rfl | ⟨x, rfl, hx_nL⟩ | ⟨x, rfl, hx_R⟩
    · have hnm : essSrcNode adj ts v ∉ C'.S.image (essInNode adj ts v) := fun h => by
        obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h; exact essInNode_ne_essSrcNode x heq
      rw [ite_eq_right hnm]; exact networkCutOfCut_row_src hC'
    · exact networkCutOfCut_row_in hC' hx_nL
    · have hnm : essOutNode adj ts v x ∉ C'.S.image (essInNode adj ts v) := fun h => by
        obtain ⟨y, _, heq⟩ := Finset.mem_image.mp h; exact essInNode_ne_essOutNode y x heq
      rw [ite_eq_right hnm]; exact networkCutOfCut_row_out hadj hC' hx_R
  have hsub : C'.S.image (essInNode adj ts v) ⊆ X := fun a ha => by
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ha
    exact mem_networkCutOfCut.mpr (.inr (.inl ⟨x, rfl, (hC'.mem_S_iff.mp hxS).1⟩))
  refine ⟨hX_cut, ?_⟩
  unfold Network.cutCapacity; dsimp only [MaxFlow.network]
  rw [Finset.sum_congr rfl hrow, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hsub, Nat.cast_id,
    Finset.card_image_of_injective _ essInNode_injective, Cut.size]

/-- If `f.value = cutCapacity X`, no residual arc leaves `X`. -/
private theorem resCap_eq_zero_of_value_eq_cutCapacity
    {s t : Fin (essentialNetwork adj ts v).length}
    (f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow)
    {X : Finset (Fin (essentialNetwork adj ts v).length)}
    (hX : (MaxFlow.network (essentialNetwork adj ts v) s t).IsCut X)
    (hval : f.value = ((MaxFlow.network (essentialNetwork adj ts v) s t).cutCapacity X : ℤ))
    {a b : Fin (essentialNetwork adj ts v).length} (ha : a ∈ X) (hb : b ∉ X) :
    f.resCap a b = 0 := by
  have hnet := f.value_eq_netFlow_across_cut hX
  have hsum_res :
      (∑ u ∈ X, ∑ w ∈ Finset.univ \ X, (f.resCap u w : ℤ)) = 0 := by
    have hpt : ∀ u w, (f.resCap u w : ℤ) =
        ((MaxFlow.network (essentialNetwork adj ts v) s t).cap u w : ℤ) -
          ((f u w : ℤ) - (f w u : ℤ)) := fun u w => f.resCap_coe u w
    simp only [hpt, Finset.sum_sub_distrib]
    have hcap : (∑ u ∈ X, ∑ w ∈ Finset.univ \ X,
        ((MaxFlow.network (essentialNetwork adj ts v) s t).cap u w : ℤ)) =
        ((MaxFlow.network (essentialNetwork adj ts v) s t).cutCapacity X : ℤ) := by
      unfold Network.cutCapacity
      simp only [Nat.cast_sum]
    rw [hcap]
    omega
  have hnonneg : ∀ u ∈ X, 0 ≤ ∑ w ∈ Finset.univ \ X, (f.resCap u w : ℤ) := fun u _ =>
    Finset.sum_nonneg fun w _ => Int.natCast_nonneg _
  have ha_sum : (∑ w ∈ Finset.univ \ X, (f.resCap a w : ℤ)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_res a ha
  have hb_mem : b ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
  have hab : (f.resCap a b : ℤ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun w _ => Int.natCast_nonneg _).mp ha_sum b hb_mem
  exact Int.ofNat.inj hab

/-- Paragraphs 6–7 of the proof of Proposition 3.2: for every minimum cut `C'` separating `v` from
`T`, `L(prop32Cut f) ⊆ L(C')` and `R(C') ⊆ R(prop32Cut f)`. -/
theorem proposition_3_2_cut_subset
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts)
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    (hf : f.IsMaxFlow)
    {C' : Cut (Fin adj.length)}
    (hC' : C'.IsMinCut (graphOf adj) (terminalSetOf adj.length ts) v) :
    (prop32Cut f).L ⊆ C'.L ∧ C'.R ⊆ (prop32Cut f).R := by
  obtain ⟨hX_cut, hX_cap⟩ := networkCutOfCut_cap_eq hadj hs ht hC'.left
  have hval : f.value =
      ((MaxFlow.network (essentialNetwork adj ts v) s t).cutCapacity
        (networkCutOfCut adj ts v C') : ℤ) := by
    rw [hX_cap, hC'.right]
    exact isMaxFlow_value_eq_terminalConnectivity hadj hterm hts_lt hv hs ht hf
  have hno_res : ∀ a ∈ networkCutOfCut adj ts v C', ∀ b ∉ networkCutOfCut adj ts v C',
      f.resCap a b = 0 := fun a ha b hb =>
    resCap_eq_zero_of_value_eq_cutCapacity f hX_cut hval ha hb
  have hreach_not_X : ∀ z, z ∈ residualReachSet f → z ∉ networkCutOfCut adj ts v C' := by
    intro z hz
    refine Relation.ReflTransGen.head_induction_on (mem_residualReachSet.mp hz) hX_cut.right ?_
    intro a b hstep _ hb_nX ha_X
    have h0 := hno_res a ha_X b hb_nX
    omega
  constructor
  · intro x hxL
    have hin_nX := hreach_not_X (essInNode adj ts v x) (mem_prop32Cut_L.mp hxL).1
    by_contra hx_nL
    exact hin_nX (mem_networkCutOfCut.mpr (.inr (.inl ⟨x, rfl, hx_nL⟩)))
  · intro x hxR
    have hx_nL : x ∉ C'.L := Finset.disjoint_right.mp hC'.left.disjoint_LR hxR
    have hin_nr : essInNode adj ts v x ∉ residualReachSet f := fun h =>
      hreach_not_X _ h (mem_networkCutOfCut.mpr (.inr (.inl ⟨x, rfl, hx_nL⟩)))
    have hout_nr : essOutNode adj ts v x ∉ residualReachSet f := fun h =>
      hreach_not_X _ h (mem_networkCutOfCut.mpr (.inr (.inr ⟨x, rfl, hxR⟩)))
    exact mem_prop32Cut_R.mpr ⟨hin_nr, hout_nr⟩

/-- Paragraph 8 of the proof of Proposition 3.2: `prop32Cut f` equals the tightest minimum cut
separating `v` from `T` (`tightestMinCut`). -/
theorem proposition_3_2_cut_eq_tightestMinCut
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts)
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    (hf : f.IsMaxFlow) :
    prop32Cut f = tightestMinCut (graphOf adj) (terminalSetOf adj.length ts) v :=
  eq_tightestMinCut_of_subset
    (proposition_3_2_cut_isMinCut hadj hterm hts_lt hv hs ht hf)
    (fun _ hC' => (proposition_3_2_cut_subset hadj hterm hts_lt hv hs ht hf hC').1)
    (fun _ hC' => (proposition_3_2_cut_subset hadj hterm hts_lt hv hs ht hf hC').2)

end CutProof

end Papers.arxiv_2608_30945.Algorithm

end
