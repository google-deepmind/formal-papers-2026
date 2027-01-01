/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.TreeFrontier

/-!
# Shared setup of the counting products

The product of the domain sizes is computed once. The insertion list starts from the empty
family and emits each prefix together with its new root.
-/

public section

namespace Papers.arxiv_2608_08616

/-- Multiply the domain sizes, with one step per variable. -/
@[expose] noncomputable def domainProduct {V : Type*} [Fintype V] (Q : V → Type*)
    [∀ v, Fintype (Q v)] : ℕ × ℕ :=
  stepScan (fun v n => n * Fintype.card (Q v)) Finset.univ.toList 1

lemma domainProduct_val {V : Type*} [Fintype V] [DecidableEq V] (Q : V → Type*)
    [∀ v, Fintype (Q v)] : (domainProduct Q).1 = Fintype.card (Assignment V Q) := by
  let f := fun v => Fintype.card (Q v)
  have h (L : List V) (n : ℕ) :
      (stepScan (fun v m => m * f v) L n).1 = n * (L.map f).prod := by
    induction L generalizing n with
    | nil => simp [stepScan]
    | cons x L ih => rw [stepScan, ih, List.map_cons, List.prod_cons, Nat.mul_assoc]
  rw [domainProduct, h, one_mul, ← List.prod_toFinset f (Finset.nodup_toList _),
    Finset.toList_toFinset, Fintype.card_pi]

lemma domainProduct_steps {V : Type*} [Fintype V] (Q : V → Type*) [∀ v, Fintype (Q v)] :
    (domainProduct Q).2 = Fintype.card V := by
  rw [domainProduct, stepScan_steps, Finset.length_toList, Finset.card_univ]

variable {C : Type*} [DecidableEq C] [LinearOrder C]

/-- The root of each nonempty prefix is a member, and the prefix is a subfamily. -/
lemma countPrefix_mem (𝒞 : Finset C) (i : Fin (𝒞.sort (· ≤ ·)).length) :
    let L := 𝒞.sort (· ≤ ·)
    (L.take (i.1 + 1)).toFinset ⊆ 𝒞 ∧ L[i.1]'i.2 ∈ (L.take (i.1 + 1)).toFinset := by
  intro L
  refine ⟨fun x hx =>
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx)), ?_⟩
  have hlt : i.1 < (L.take (i.1 + 1)).length := by
    rw [List.length_take]
    exact Nat.lt_min.mpr ⟨Nat.lt_succ_self _, i.2⟩
  have hget : (L.take (i.1 + 1))[i.1]'hlt = L[i.1]'i.2 := List.getElem_take
  rw [← hget]
  exact List.mem_toFinset.mpr (List.getElem_mem hlt)

lemma childScan_root_mem (𝒞 : Finset C) {e : Finset C × C}
    (he : e ∈ (childScan (𝒞.sort (· ≤ ·)) ∅).1) : e.1 ⊆ 𝒞 ∧ e.2 ∈ e.1 := by
  rw [childScan_val] at he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  simpa only [Finset.empty_union] using countPrefix_mem 𝒞 i

end Papers.arxiv_2608_08616
