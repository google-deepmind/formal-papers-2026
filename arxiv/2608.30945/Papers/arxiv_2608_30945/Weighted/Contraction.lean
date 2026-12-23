/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Unweighted.Contraction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Chain
import Papers.arxiv_2608_30945.Unweighted.PathFamily

/-!
# Contracting a pre-terminal of out-degree one in weighted instances (Lemma 5.2)

Formalization of Lemma 5.2 of Section 5.2 of arXiv:2608.30945v1:

* `IsWeightedGLPartition`: a connected partition of `(G, T, c, w)` whose parts satisfy the weighted
  capacity bound `∑_{v ∈ V_t \ T} w_v ≤ c_t + w_max - 1`.
* `weightedContractCap`: residual capacities after contracting a pre-terminal `p` into `t`,
  lowering `c_t` by `w_p`.
* `restrictSplitAssignment`: restriction of a split-assignment `α` to `{y // y ≠ p}`.
* `lemma_5_2_witness`: restricting a flow-essential split-assignment witness to `contract G p t`
  witnesses the Flow-Essential Split-Assignment Condition with capacities `weightedContractCap`.
* `lemma_5_2_partition`: extending a valid weighted partition of `contract G p t` via
  `extendPartition p t part'` yields a valid weighted partition of `(G, T, c, w)`.
* `lemma_5_2`: bundles nonnegativity `w p ≤ c t`, preservation of the Flow-Essential
  Split-Assignment Condition, and partition extension.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-- A valid weighted partition of `(G, T, c, w)` (Section 5, Theorems 3 and 4): `part` describes
a connected partition `⟨V_t⟩_{t ∈ T}` such that every terminal `t ∈ T` satisfies
`∑_{v ∈ V_t \ T} w_v ≤ c_t + w_max - 1`. -/
@[expose] def IsWeightedGLPartition [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c w : V → ℕ) (part : V → V) : Prop :=
  IsConnectedPartition G T part ∧
    ∀ t ∈ T, partWeight T w part t ≤ c t + maxWeight T w - 1

/-- The residual capacities after contracting a pre-terminal `p` of weight `w_p` into `t`
(Lemma 5.2): `c_t` is lowered by `w_p` and every other capacity is unchanged. -/
@[expose] def weightedContractCap [DecidableEq V] (c w : V → ℕ) (p t : V) :
    {y // y ≠ p} → ℕ :=
  fun x => if x.1 = t then c t - w p else c x.1

/-- The restriction of a split-assignment `α` to `{y // y ≠ p}` (Lemma 5.2). -/
@[expose] def restrictSplitAssignment (α : V → V → ℕ) (p : V) :
    {y // y ≠ p} → {y // y ≠ p} → ℕ :=
  fun v t => α v.1 t.1

/-- The conclusions of Lemma 5.2 for contracting a pre-terminal `p` of out-degree one into `t`. -/
structure WeightedContractSpec [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c w : V → ℕ) (p t : V) : Prop where
  /-- The residual capacity `c_t - w_p` is nonnegative (`w_p ≤ c_t`). -/
  weight_le_cap : w p ≤ c t
  /-- The contracted instance satisfies the Flow-Essential Split-Assignment Condition. -/
  satisfies_condition :
    SatisfiesSplitAssignmentCondition (contract G p t) (T.subtype (· ≠ p))
      (weightedContractCap c w p t) (fun x => w x.1)
  /-- Any valid weighted partition of the contracted instance extends to `(G, T, c, w)` by placing
  `p` in the part of `t`. -/
  extend_partition : ∀ part',
    IsWeightedGLPartition (contract G p t) (T.subtype (· ≠ p))
      (weightedContractCap c w p t) (fun x => w x.1) part' →
    IsWeightedGLPartition G T c w (extendPartition p t part')

/-! ### Split-assignment preservation under contraction -/

/-- A pre-terminal `p` of out-degree one with edge `(p, t)` assigns all of its weight `w p` to
`t` in any flow-essential split-assignment witness. -/
theorem splitAssignment_eq_weight_of_outDegree_one [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {c w : V → ℕ} {α : V → V → ℕ} {p t : V}
    (hα : IsSplitAssignmentWitness G T c w α)
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1) :
    α p t = w p := by
  have htT : t ∈ T := mem_terminals_of_preTerminal_outDegree_one hp hpt hd
  have hsum : ∑ u ∈ T, α p u = w p := hα.isSplitAssignment p hp.left
  rw [← hsum]
  symm
  refine Finset.sum_eq_single t ?_ (fun ht => absurd htT ht)
  intro u hu hne
  by_contra hnz
  have hpos : 0 < α p u := Nat.pos_of_ne_zero hnz
  have hess : IsEssential G T u p := hα.isEssential p hp.left u hu hpos
  exact hne ((isEssential_iff_eq_of_outDegree_one hp hpt hd).mp hess)

/-- In any flow-essential split-assignment witness, a pre-terminal `p` of out-degree one with
edge `(p, t)` satisfies `w p ≤ c t`. -/
theorem weight_le_cap_of_outDegree_one [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {c w : V → ℕ} {α : V → V → ℕ} {p t : V}
    (hα : IsSplitAssignmentWitness G T c w α)
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1) :
    w p ≤ c t := by
  have htT : t ∈ T := mem_terminals_of_preTerminal_outDegree_one hp hpt hd
  have hαp : α p t = w p := splitAssignment_eq_weight_of_outDegree_one hα hp hpt hd
  have hp_mem : p ∈ (Finset.univ : Finset V).filter (· ∉ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.left⟩
  calc
    w p = α p t := hαp.symm
    _ ≤ ∑ v ∈ Finset.univ.filter (· ∉ T), α v t :=
      Finset.single_le_sum (f := fun v => α v t) (fun _ _ => Nat.zero_le _) hp_mem
    _ ≤ c t := hα.sum_le t htT

/-- Summing a function over `T.subtype (· ≠ p)` equals summing over `T` when `p ∉ T`. -/
private theorem sum_subtype_terminals [DecidableEq V] {T : Finset V} {p : V} (hpT : p ∉ T)
    (f : V → ℕ) :
    ∑ u ∈ T.subtype (· ≠ p), f u.1 = ∑ u ∈ T, f u := by
  have hmap : (T.subtype (· ≠ p)).map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, hx, hEq⟩ => hEq ▸ hx, fun hx => ⟨x, fun h => hpT (h ▸ hx), hx, rfl⟩⟩
  calc
    ∑ u ∈ T.subtype (· ≠ p), f u.1
        = ∑ u ∈ (T.subtype (· ≠ p)).map ⟨Subtype.val, Subtype.val_injective⟩, f u := by
          rw [Finset.sum_map]; rfl
    _ = ∑ u ∈ T, f u := by rw [hmap]

/-- Splitting the sum of `α v u.1` over non-terminals into `{v ≠ p}` plus the `p`-term. -/
private theorem sum_nonterminals_subtype_add [Fintype V] [DecidableEq V] {T : Finset V} {p : V}
    (hpT : p ∉ T) (f : V → ℕ) :
    (∑ v ∈ (Finset.univ : Finset {y // y ≠ p}).filter (· ∉ T.subtype (· ≠ p)), f v.1) + f p =
      ∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), f v := by
  have hmap : ((Finset.univ : Finset {y // y ≠ p}).filter (· ∉ T.subtype (· ≠ p))).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      ((Finset.univ : Finset V).filter (· ∉ T)).erase p := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_subtype, Finset.mem_erase, Subtype.exists]
    exact ⟨fun ⟨_, hne, hxT, hEq⟩ => hEq ▸ ⟨hne, hxT⟩,
      fun ⟨hne, hxT⟩ => ⟨x, hne, hxT, rfl⟩⟩
  have hp_mem : p ∈ (Finset.univ : Finset V).filter (· ∉ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpT⟩
  have hsum_er :
      ∑ v ∈ (Finset.univ : Finset {y // y ≠ p}).filter (· ∉ T.subtype (· ≠ p)), f v.1 =
        ∑ v ∈ ((Finset.univ : Finset V).filter (· ∉ T)).erase p, f v := by
    rw [← hmap, Finset.sum_map]
    rfl
  rw [hsum_er, Finset.sum_erase_add _ _ hp_mem]

/-- **Lemma 5.2 (part 1, witness)**: Contracting a pre-terminal `p ∈ PT(G, T)` of out-degree one
into `t` preserves the Flow-Essential Split-Assignment Condition via `restrictSplitAssignment`. -/
theorem lemma_5_2_witness [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c w : V → ℕ) (α : V → V → ℕ) {p t : V}
    (hα : IsSplitAssignmentWitness G T c w α)
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1) :
    IsSplitAssignmentWitness (contract G p t) (T.subtype (· ≠ p))
      (weightedContractCap c w p t) (fun x => w x.1) (restrictSplitAssignment α p) := by
  have hpT : p ∉ T := hp.left
  have hαp : α p t = w p := splitAssignment_eq_weight_of_outDegree_one hα hp hpt hd
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hvT : v.1 ∉ T := fun h => hv (Finset.mem_subtype.mpr h)
    dsimp only [restrictSplitAssignment]
    rw [sum_subtype_terminals hpT (α v.1), hα.isSplitAssignment v.1 hvT]
  · intro v hv u hu hpos
    have hvT : v.1 ∉ T := fun h => hv (Finset.mem_subtype.mpr h)
    have huT : u.1 ∈ T := Finset.mem_subtype.mp hu
    exact lemma_4_3 G T hp hpt hd (hα.isEssential v.1 hvT u.1 huT hpos)
  · intro u hu
    have huT : u.1 ∈ T := Finset.mem_subtype.mp hu
    have hsplit := sum_nonterminals_subtype_add hpT (fun v => α v u.1)
    have hcap : ∑ v ∈ Finset.univ.filter (· ∉ T), α v u.1 ≤ c u.1 := hα.sum_le u.1 huT
    dsimp only [restrictSplitAssignment]
    rw [weightedContractCap]
    by_cases hut : u.1 = t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hut)]
      rw [hut] at hsplit hcap ⊢
      rw [hαp] at hsplit
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hut)]
      omega

/-! ### Extending a weighted partition across contraction -/

private theorem extendPartition_self [DecidableEq V] {p t : V}
    (part' : {y // y ≠ p} → {y // y ≠ p}) :
    extendPartition p t part' p = t := by
  rw [extendPartition, dite_eq_left_of_eq_true (eq_true rfl)]

private theorem extendPartition_ne [DecidableEq V] {p t v : V}
    (part' : {y // y ≠ p} → {y // y ≠ p}) (h : v ≠ p) :
    extendPartition p t part' v = (part' ⟨v, h⟩).1 := by
  simp only [extendPartition, dite_eq_right_of_eq_false (eq_false h)]

/-- A dipath inside part `u` of a connected partition of `contract G p t` avoids `t` in its
`dropLast`. -/
private theorem dropLast_avoids_t_of_part [DecidableEq V]
    {G : Digraph V} {T : Finset V} {p t : V} {part' : {y // y ≠ p} → {y // y ≠ p}}
    {v u : {y // y ≠ p}} {q : List {y // y ≠ p}}
    (htT : t ∈ T) (hconn : IsConnectedPartition (contract G p t) (T.subtype (· ≠ p)) part')
    (hq_dip : (contract G p t).IsDipath v u q) (hq_in : ∀ x ∈ q, part' x = u) :
    ∀ x ∈ q.dropLast, x.1 ≠ t := by
  intro x hx hxt
  have hx_eq : part' x = u := hq_in x (List.mem_of_mem_dropLast hx)
  by_cases hut : u.1 = t
  · have hxu : x = u := Subtype.ext (hxt.trans hut.symm)
    rw [hxu] at hx
    obtain ⟨hnd, _, hlast, _⟩ := hq_dip
    have hne_q : q ≠ [] := ne_nil_of_getLast?_eq_some hlast
    have hsplit : q.dropLast ++ [u] = q := by
      rw [← (List.getLast_eq_iff_getLast?_eq_some hne_q).mpr hlast]
      exact List.dropLast_append_getLast hne_q
    rw [← hsplit, List.nodup_append] at hnd
    obtain ⟨_, _, hdisj⟩ := hnd
    exact hdisj u hx u (List.mem_singleton_self u) rfl
  · have hxt_mem : x ∈ T.subtype (· ≠ p) := Finset.mem_subtype.mpr (hxt ▸ htT)
    exact hut ((congrArg Subtype.val (hx_eq.symm.trans (hconn.self x hxt_mem))).trans hxt)

/-- Each part of `extendPartition p t part'` is connected to its terminal in `G`. -/
private theorem isConnectedTo_extendPartition [DecidableEq V]
    {G : Digraph V} {T : Finset V} {p t u : V} {part' : {y // y ≠ p} → {y // y ≠ p}}
    (hpT : p ∉ T) (htT : t ∈ T) (hpt : G.Adj p t)
    (hconn : IsConnectedPartition (contract G p t) (T.subtype (· ≠ p)) part') (hu : u ∈ T) :
    IsConnectedTo G {v | extendPartition p t part' v = u} u := by
  have hne_pt : p ≠ t := fun h => hpT (h ▸ htT)
  have hu_ne : u ≠ p := fun h => hpT (h ▸ hu)
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv
  by_cases hvp : v = p
  · rw [hvp, extendPartition_self] at hv
    rw [hvp, ← hv]
    refine ⟨[p, t], ⟨?_, rfl, rfl, List.isChain_pair.mpr hpt⟩, ?_⟩
    · rw [List.nodup_cons, List.mem_singleton]
      exact ⟨hne_pt, List.nodup_singleton t⟩
    · intro x hx
      rw [List.mem_cons, List.mem_singleton] at hx
      rcases hx with hxp | hxt
      · rw [hxp, Set.mem_ofPred_eq, extendPartition_self]
      · rw [hxt, Set.mem_ofPred_eq, extendPartition_ne part' (Ne.symm hne_pt),
          hconn.self ⟨t, Ne.symm hne_pt⟩ (Finset.mem_subtype.mpr htT)]
  · rw [extendPartition_ne part' hvp] at hv
    obtain ⟨q, hq_dip, hq_in⟩ :=
      hconn.connected ⟨u, hu_ne⟩ (Finset.mem_subtype.mpr hu) ⟨v, hvp⟩ (Subtype.ext hv)
    have havoid_t := dropLast_avoids_t_of_part htT hconn hq_dip hq_in
    rcases expand_dipath_contract hpt hne_pt hq_dip havoid_t with hdir | ⟨hut, hexp⟩
    · refine ⟨q.map Subtype.val, hdir, ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [Set.mem_ofPred_eq, extendPartition_ne part' x.2]
      exact congrArg Subtype.val (hq_in x hx)
    · refine ⟨q.dropLast.map Subtype.val ++ [p, t], hut.symm ▸ hexp, ?_⟩
      intro y hy
      rw [List.mem_append, List.mem_map, List.mem_cons, List.mem_singleton] at hy
      rcases hy with ⟨x, hx, rfl⟩ | hyp | hyt
      · rw [Set.mem_ofPred_eq, extendPartition_ne part' x.2]
        exact congrArg Subtype.val (hq_in x (List.mem_of_mem_dropLast hx))
      · rw [hyp, Set.mem_ofPred_eq, extendPartition_self]; exact hut.symm
      · rw [hyt, Set.mem_ofPred_eq, extendPartition_ne part' (Ne.symm hne_pt),
          hconn.self ⟨t, Ne.symm hne_pt⟩ (Finset.mem_subtype.mpr htT)]
        exact hut.symm

/-- Extending a connected partition of `contract G p t` by placing `p` in the part of `t`
yields a connected partition of `G`. -/
theorem isConnectedPartition_extendPartition [DecidableEq V]
    {G : Digraph V} {T : Finset V} {p t : V} {part' : {y // y ≠ p} → {y // y ≠ p}}
    (hpT : p ∉ T) (htT : t ∈ T) (hpt : G.Adj p t)
    (hconn : IsConnectedPartition (contract G p t) (T.subtype (· ≠ p)) part') :
    IsConnectedPartition G T (extendPartition p t part') := by
  refine ⟨?_, ?_, fun _ hu => isConnectedTo_extendPartition hpT htT hpt hconn hu⟩
  · intro v
    by_cases hvp : v = p
    · rw [hvp, extendPartition_self]; exact htT
    · rw [extendPartition_ne part' hvp]
      exact Finset.mem_subtype.mp (hconn.mem ⟨v, hvp⟩)
  · intro u hu
    have hu_ne : u ≠ p := fun h => hpT (h ▸ hu)
    rw [extendPartition_ne part' hu_ne, hconn.self ⟨u, hu_ne⟩ (Finset.mem_subtype.mpr hu)]

/-- Deleting a non-terminal `p` cannot increase `maxWeight`. -/
private theorem maxWeight_subtype_le [Fintype V] [DecidableEq V]
    (T : Finset V) (w : V → ℕ) (p : V) :
    maxWeight (T.subtype (· ≠ p)) (fun x => w x.1) ≤ maxWeight T w := by
  unfold maxWeight
  refine Finset.sup_le fun x hx => ?_
  have hxT : x.1 ∉ T := fun h => (Finset.mem_filter.mp hx).right (Finset.mem_subtype.mpr h)
  exact Finset.le_sup (f := w) (Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, hxT⟩)

/-- Relating `partWeight` of `extendPartition p t part'` to `partWeight` of `part'`. -/
private theorem partWeight_extendPartition [Fintype V] [DecidableEq V]
    {T : Finset V} {w : V → ℕ} {p t u : V} {part' : {y // y ≠ p} → {y // y ≠ p}}
    (hpT : p ∉ T) (hu_ne : u ≠ p) :
    partWeight T w (extendPartition p t part') u =
      partWeight (T.subtype (· ≠ p)) (fun x => w x.1) part' ⟨u, hu_ne⟩ +
        if u = t then w p else 0 := by
  have hmap : ((partOf part' ⟨u, hu_ne⟩).filter (· ∉ T.subtype (· ≠ p))).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      ((partOf (extendPartition p t part') u).filter (· ∉ T)).erase p := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, partOf, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_subtype, Finset.mem_erase, Subtype.exists]
    constructor
    · rintro ⟨a, ha_ne, ⟨hpa, haT⟩, rfl⟩
      exact ⟨ha_ne, by rw [extendPartition_ne part' ha_ne]; exact congrArg Subtype.val hpa, haT⟩
    · rintro ⟨hxp, hpu, hxT⟩
      refine ⟨x, hxp, ⟨Subtype.ext ?_, hxT⟩, rfl⟩
      rw [extendPartition_ne part' hxp] at hpu
      exact hpu
  have hsum_er : partWeight (T.subtype (· ≠ p)) (fun x => w x.1) part' ⟨u, hu_ne⟩ =
      ∑ v ∈ ((partOf (extendPartition p t part') u).filter (· ∉ T)).erase p, w v := by
    unfold partWeight
    rw [← hmap, Finset.sum_map]
    rfl
  rw [hsum_er]
  by_cases hut : u = t
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hut)]
    have hp_mem : p ∈ (partOf (extendPartition p t part') u).filter (· ∉ T) := by
      simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [extendPartition_self, hut], hpT⟩
    unfold partWeight
    rw [Finset.sum_erase_add _ _ hp_mem]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hut), add_zero]
    have hp_not : p ∉ (partOf (extendPartition p t part') u).filter (· ∉ T) := by
      simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hpeq _
      rw [extendPartition_self] at hpeq
      exact hut hpeq.symm
    unfold partWeight
    rw [Finset.erase_eq_of_notMem hp_not]

/-- When `maxWeight` of a graph is zero, every part has `partWeight` zero. -/
private theorem partWeight_eq_zero_of_maxWeight_eq_zero [Fintype V] [DecidableEq V]
    {T : Finset V} {w : V → ℕ} {part : V → V} (hmax : maxWeight T w = 0) (u : V) :
    partWeight T w part u = 0 := by
  unfold partWeight
  refine Finset.sum_eq_zero fun v hv => ?_
  have hvT : v ∉ T := (Finset.mem_filter.mp hv).right
  have hle : w v ≤ maxWeight T w :=
    Finset.le_sup (f := w) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvT⟩)
  omega

/-- **Lemma 5.2 (part 2, partition extension)**: Any valid weighted partition of `contract G p t`
with capacities `weightedContractCap c w p t` extends to a valid weighted partition of
`(G, T, c, w)` via `extendPartition p t part'`. -/
theorem lemma_5_2_partition [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c w : V → ℕ) {p t : V}
    (hpT : p ∉ T) (htT : t ∈ T) (hpt : G.Adj p t) (hwp : w p ≤ c t)
    {part' : {y // y ≠ p} → {y // y ≠ p}}
    (hpart' : IsWeightedGLPartition (contract G p t) (T.subtype (· ≠ p))
      (weightedContractCap c w p t) (fun x => w x.1) part') :
    IsWeightedGLPartition G T c w (extendPartition p t part') := by
  refine ⟨isConnectedPartition_extendPartition hpT htT hpt hpart'.left, fun u hu => ?_⟩
  have hu_ne : u ≠ p := fun h => hpT (h ▸ hu)
  have hpw := partWeight_extendPartition (w := w) (t := t) (part' := part') hpT hu_ne
  have hbound := hpart'.right ⟨u, hu_ne⟩ (Finset.mem_subtype.mpr hu)
  have hmax_le : maxWeight (T.subtype (· ≠ p)) (fun x => w x.1) ≤ maxWeight T w :=
    maxWeight_subtype_le T w p
  have hwp_max : w p ≤ maxWeight T w :=
    Finset.le_sup (f := w) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpT⟩)
  rw [hpw]
  by_cases hmax0 : maxWeight (T.subtype (· ≠ p)) (fun x => w x.1) = 0
  · have hzero := partWeight_eq_zero_of_maxWeight_eq_zero (part := part') hmax0 ⟨u, hu_ne⟩
    rw [hzero, zero_add]
    by_cases hut : u = t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hut), hut]
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hut)]
      exact Nat.zero_le _
  · rw [weightedContractCap] at hbound
    dsimp only at hbound
    by_cases hut : u = t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hut)] at hbound ⊢
      have hcu : c u = c t := congrArg c hut
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hut)] at hbound ⊢
      omega

/-- **Lemma 5.2** (Section 5.2, Contracting a pre-terminal of out-degree one):
If `(G, T, c, w)` satisfies the Flow-Essential Split-Assignment Condition and `p ∈ PT(G, T)` has
out-degree one with edge `(p, t)`, then:
1. `w_p ≤ c_t` (so the residual capacity `c'_t = c_t - w_p` is nonnegative);
2. `(contract G p t, T.subtype (· ≠ p), weightedContractCap c w p t, w)` satisfies the
   Flow-Essential Split-Assignment Condition; and
3. any valid weighted partition of the contracted instance extends to `(G, T, c, w)` by placing
   `p` in the part of `t`. -/
theorem lemma_5_2 [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c w : V → ℕ) {p t : V}
    (hcond : SatisfiesSplitAssignmentCondition G T c w)
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1) :
    WeightedContractSpec G T c w p t := by
  obtain ⟨α, hα⟩ := hcond
  have htT : t ∈ T := mem_terminals_of_preTerminal_outDegree_one hp hpt hd
  have hwp : w p ≤ c t := weight_le_cap_of_outDegree_one hα hp hpt hd
  exact ⟨hwp,
    ⟨restrictSplitAssignment α p, lemma_5_2_witness G T c w α hα hp hpt hd⟩,
    fun _ hpart' => lemma_5_2_partition G T c w hp.left htT hpt hwp hpart'⟩

end Papers.arxiv_2608_30945

end
