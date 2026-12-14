/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Unweighted.Removal
public import Papers.arxiv_2608_30945.Weighted.Contraction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Chain

/-!
# Removing a terminal with zero capacity in weighted instances (Lemma 5.1)

Formalization of Lemma 5.1 of Section 5.2 of arXiv:2608.30945v1:

* `splitAssignment_eq_zero_of_cap_zero`: when `c t₀ = 0`, no non-terminal sends positive weight
  to `t₀`.
* `lemma_5_1_witness`: restricting a flow-essential split-assignment witness to `deleteVertex G t₀`
  when `c t₀ = 0` witnesses the Flow-Essential Split-Assignment Condition via Lemma 4.1
  (`lemma_4_1_deleteVertex`).
* `lemma_5_1_partition`: any valid weighted partition of `(deleteVertex G t₀, T \ {t₀}, c', w)`
  extends via `extendPartitionBySingleton t₀ part'` to a valid weighted partition of `(G, T, c, w)`.
* `lemma_5_1`: full statement of Lemma 5.1.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

private theorem extendPartitionBySingleton_self [DecidableEq V] {t₀ : V}
    (part' : {y // y ≠ t₀} → {y // y ≠ t₀}) :
    extendPartitionBySingleton t₀ part' t₀ = t₀ := by
  rw [extendPartitionBySingleton, dite_eq_left_of_eq_true (eq_true rfl)]

private theorem extendPartitionBySingleton_ne [DecidableEq V] {t₀ v : V}
    (part' : {y // y ≠ t₀} → {y // y ≠ t₀}) (h : v ≠ t₀) :
    extendPartitionBySingleton t₀ part' v = (part' ⟨v, h⟩).1 := by
  simp only [extendPartitionBySingleton, dite_eq_right_of_eq_false (eq_false h)]

/-! ### Split-assignment preservation under zero-capacity terminal removal -/

/-- When `c t₀ = 0`, no non-terminal assigns positive weight to `t₀` in any split-assignment
witness. -/
theorem splitAssignment_eq_zero_of_cap_zero [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {c w : V → ℕ} {α : V → V → ℕ} {t₀ v : V}
    (hα : IsSplitAssignmentWitness G T c w α) (ht₀ : t₀ ∈ T) (hc₀ : c t₀ = 0) (hv : v ∉ T) :
    α v t₀ = 0 := by
  have hv_mem : v ∈ (Finset.univ : Finset V).filter (· ∉ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hle : α v t₀ ≤ c t₀ :=
    le_trans (Finset.single_le_sum (f := fun x => α x t₀) (fun _ _ => Nat.zero_le _) hv_mem)
      (hα.sum_le t₀ ht₀)
  omega

/-- **Lemma 5.1 (part 1, witness)**: Deleting a terminal `t₀ ∈ T` with `c t₀ = 0` preserves the
Flow-Essential Split-Assignment Condition via `restrictSplitAssignment α t₀`. -/
theorem lemma_5_1_witness [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c w : V → ℕ) (α : V → V → ℕ) {t₀ : V}
    (hα : IsSplitAssignmentWitness G T c w α) (ht₀ : t₀ ∈ T) (hc₀ : c t₀ = 0) :
    IsSplitAssignmentWitness (deleteVertex G t₀) (T.subtype (· ≠ t₀))
      (fun x => c x.1) (fun x => w x.1) (restrictSplitAssignment α t₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hvT : v.1 ∉ T := fun h => hv (Finset.mem_subtype.mpr h)
    have hmap : (T.subtype (· ≠ t₀)).map ⟨Subtype.val, Subtype.val_injective⟩ = T.erase t₀ := by
      ext x
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype, Finset.mem_erase,
        Subtype.exists]
      exact ⟨fun ⟨_, hne, hxT, hEq⟩ => hEq ▸ ⟨hne, hxT⟩, fun ⟨hne, hxT⟩ => ⟨x, hne, hxT, rfl⟩⟩
    have hzero : α v.1 t₀ = 0 := splitAssignment_eq_zero_of_cap_zero hα ht₀ hc₀ hvT
    dsimp only [restrictSplitAssignment]
    calc
      ∑ u ∈ T.subtype (· ≠ t₀), α v.1 u.1
          = ∑ u ∈ (T.subtype (· ≠ t₀)).map ⟨Subtype.val, Subtype.val_injective⟩, α v.1 u := by
            rw [Finset.sum_map]; rfl
      _ = ∑ u ∈ T.erase t₀, α v.1 u := by rw [hmap]
      _ = (∑ u ∈ T.erase t₀, α v.1 u) + α v.1 t₀ := by rw [hzero, add_zero]
      _ = ∑ u ∈ T, α v.1 u := Finset.sum_erase_add T (α v.1) ht₀
      _ = w v.1 := hα.isSplitAssignment v.1 hvT
  · intro v hv u hu hpos
    have hvT : v.1 ∉ T := fun h => hv (Finset.mem_subtype.mpr h)
    have huT : u.1 ∈ T := Finset.mem_subtype.mp hu
    exact lemma_4_1_deleteVertex G T ht₀ (hα.isEssential v.1 hvT u.1 huT hpos)
  · intro u hu
    have huT : u.1 ∈ T := Finset.mem_subtype.mp hu
    have hmap : ((Finset.univ : Finset {y // y ≠ t₀}).filter (· ∉ T.subtype (· ≠ t₀))).map
        ⟨Subtype.val, Subtype.val_injective⟩ = (Finset.univ : Finset V).filter (· ∉ T) := by
      ext x
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, hxT, hEq⟩ => hEq ▸ hxT,
        fun hxT => ⟨x, fun h => hxT (h ▸ ht₀), hxT, rfl⟩⟩
    dsimp only [restrictSplitAssignment]
    calc
      ∑ v ∈ (Finset.univ : Finset {y // y ≠ t₀}).filter (· ∉ T.subtype (· ≠ t₀)), α v.1 u.1
          = ∑ v ∈ ((Finset.univ : Finset {y // y ≠ t₀}).filter (· ∉ T.subtype (· ≠ t₀))).map
              ⟨Subtype.val, Subtype.val_injective⟩, α v u.1 := by
            rw [Finset.sum_map]; rfl
      _ = ∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), α v u.1 := by rw [hmap]
      _ ≤ c u.1 := hα.sum_le u.1 huT

/-! ### Extending a weighted partition across zero-capacity terminal removal -/

/-- Extending a connected partition of `deleteVertex G t₀` by setting `V_{t₀} = {t₀}` gives a
connected partition of `G`. -/
theorem isConnectedPartition_extendPartitionBySingleton [DecidableEq V]
    {G : Digraph V} {T : Finset V} {t₀ : V} {part' : {y // y ≠ t₀} → {y // y ≠ t₀}}
    (ht₀ : t₀ ∈ T) (hconn' : IsConnectedPartition (deleteVertex G t₀) (T.subtype (· ≠ t₀)) part') :
    IsConnectedPartition G T (extendPartitionBySingleton t₀ part') := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    by_cases hv : v = t₀
    · rw [hv, extendPartitionBySingleton_self]; exact ht₀
    · rw [extendPartitionBySingleton_ne part' hv]
      exact Finset.mem_subtype.mp (hconn'.mem ⟨v, hv⟩)
  · intro u hu
    by_cases hu0 : u = t₀
    · rw [hu0, extendPartitionBySingleton_self]
    · rw [extendPartitionBySingleton_ne part' hu0,
        hconn'.self ⟨u, hu0⟩ (Finset.mem_subtype.mpr hu)]
  · intro u hu v hv
    simp only [Set.mem_ofPred_eq] at hv
    by_cases hu0 : u = t₀
    · have hv0 : v = t₀ := by
        by_contra hne
        rw [extendPartitionBySingleton_ne part' hne] at hv
        exact (part' ⟨v, hne⟩).2 (hv.trans hu0)
      rw [hv0, hu0]
      refine ⟨[t₀], ⟨List.nodup_singleton t₀, rfl, rfl, List.isChain_singleton t₀⟩, ?_⟩
      intro x hx
      rw [List.mem_singleton] at hx
      rw [hx, Set.mem_ofPred_eq, extendPartitionBySingleton_self]
    · have hv0 : v ≠ t₀ := fun h =>
        hu0 (hv.symm.trans (h ▸ extendPartitionBySingleton_self part'))
      rw [extendPartitionBySingleton_ne part' hv0] at hv
      obtain ⟨q, hq_dip, hq_in⟩ :=
        hconn'.connected ⟨u, hu0⟩ (Finset.mem_subtype.mpr hu) ⟨v, hv0⟩ (Subtype.ext hv)
      refine ⟨q.map Subtype.val, ⟨hq_dip.left.map Subtype.val_injective,
        by rw [List.head?_map, hq_dip.right.left]; rfl,
        by rw [List.getLast?_map, hq_dip.right.right.left]; rfl,
        by rw [List.isChain_map]; exact hq_dip.right.right.right⟩, ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [Set.mem_ofPred_eq, extendPartitionBySingleton_ne part' x.2]
      exact congrArg Subtype.val (hq_in x hx)

/-- Deleting a terminal `t₀ ∈ T` does not increase `maxWeight`. -/
private theorem maxWeight_deleteTerminal_le [Fintype V] [DecidableEq V]
    (T : Finset V) (w : V → ℕ) (t₀ : V) :
    maxWeight (T.subtype (· ≠ t₀)) (fun x => w x.1) ≤ maxWeight T w := by
  unfold maxWeight
  refine Finset.sup_le fun x hx => ?_
  have hxT : x.1 ∉ T := fun h => (Finset.mem_filter.mp hx).right (Finset.mem_subtype.mpr h)
  exact Finset.le_sup (f := w) (Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, hxT⟩)

/-- **Lemma 5.1 (part 2, partition extension)**: Any valid weighted partition of
`(deleteVertex G t₀, T \ {t₀}, c', w)` extends via `extendPartitionBySingleton t₀ part'` to a
valid weighted partition of `(G, T, c, w)`. -/
theorem lemma_5_1_partition [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c w : V → ℕ) {t₀ : V} (ht₀ : t₀ ∈ T)
    {part' : {y // y ≠ t₀} → {y // y ≠ t₀}}
    (hpart' : IsWeightedGLPartition (deleteVertex G t₀) (T.subtype (· ≠ t₀))
      (fun x => c x.1) (fun x => w x.1) part') :
    IsWeightedGLPartition G T c w (extendPartitionBySingleton t₀ part') := by
  refine ⟨isConnectedPartition_extendPartitionBySingleton ht₀ hpart'.left, fun u hu => ?_⟩
  by_cases hu0 : u = t₀
  · have hfilt : (partOf (extendPartitionBySingleton t₀ part') u).filter (· ∉ T) = ∅ := by
      ext v
      simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, not_not]
      intro hpv
      by_cases hv0 : v = t₀
      · exact hv0 ▸ ht₀
      · rw [extendPartitionBySingleton_ne part' hv0] at hpv
        exact absurd (hpv.trans hu0) (part' ⟨v, hv0⟩).2
    unfold partWeight
    rw [hfilt, Finset.sum_empty]
    exact Nat.zero_le _
  · have hmap : ((partOf part' ⟨u, hu0⟩).filter (· ∉ T.subtype (· ≠ t₀))).map
        ⟨Subtype.val, Subtype.val_injective⟩ =
        (partOf (extendPartitionBySingleton t₀ part') u).filter (· ∉ T) := by
      ext v
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, partOf, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_subtype, Subtype.exists]
      constructor
      · rintro ⟨a, ha0, ⟨hpa, haT⟩, rfl⟩
        exact ⟨by rw [extendPartitionBySingleton_ne part' ha0]; exact congrArg Subtype.val hpa, haT⟩
      · rintro ⟨hpv, hvT⟩
        have hv0 : v ≠ t₀ := fun h => hvT (h ▸ ht₀)
        rw [extendPartitionBySingleton_ne part' hv0] at hpv
        exact ⟨v, hv0, ⟨Subtype.ext hpv, hvT⟩, rfl⟩
    have hpw : partWeight T w (extendPartitionBySingleton t₀ part') u =
        partWeight (T.subtype (· ≠ t₀)) (fun x => w x.1) part' ⟨u, hu0⟩ := by
      unfold partWeight; rw [← hmap, Finset.sum_map]; rfl
    have hbound := hpart'.right ⟨u, hu0⟩ (Finset.mem_subtype.mpr hu)
    have hmax_le := maxWeight_deleteTerminal_le T w t₀
    rw [hpw]
    exact le_trans hbound (Nat.sub_le_sub_right (Nat.add_le_add_left hmax_le (c u)) 1)

/-- **Lemma 5.1** (Section 5.2, Removing a terminal with zero capacity):
If `(G, T, c, w)` satisfies the Flow-Essential Split-Assignment Condition and `t₀ ∈ T` satisfies
`c t₀ = 0`, then:
1. `(deleteVertex G t₀, T.subtype (· ≠ t₀), c', w)` satisfies the Flow-Essential Split-Assignment
   Condition; and
2. any valid weighted partition of this instance extends to `(G, T, c, w)` by setting
   `V_{t₀} = {t₀}`. -/
theorem lemma_5_1 [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c w : V → ℕ) {t₀ : V}
    (hcond : SatisfiesSplitAssignmentCondition G T c w) (ht₀ : t₀ ∈ T) (hc₀ : c t₀ = 0) :
    SatisfiesSplitAssignmentCondition (deleteVertex G t₀) (T.subtype (· ≠ t₀))
      (fun x => c x.1) (fun x => w x.1) ∧
    ∀ part', IsWeightedGLPartition (deleteVertex G t₀) (T.subtype (· ≠ t₀))
      (fun x => c x.1) (fun x => w x.1) part' →
      IsWeightedGLPartition G T c w (extendPartitionBySingleton t₀ part') := by
  obtain ⟨α, hα⟩ := hcond
  exact ⟨⟨restrictSplitAssignment α t₀, lemma_5_1_witness G T c w α hα ht₀ hc₀⟩,
    fun _ hpart' => lemma_5_1_partition G T c w ht₀ hpart'⟩

end Papers.arxiv_2608_30945

end
