/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-! # Counting zeros of finitely many branches near a center -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Finset

/-- Count roots in a closed window by branches small at its center. A repeated root
uses one branch per unit of multiplicity, and distinct roots use disjoint sets of branches. -/
theorem branchZeroCount_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ) (b : κ → ℝ → ℝ) (e R C : ℝ)
    (hfiber : ∀ t : ℝ, |t-e| ≤ R →
      (univ.filter (fun i ↦ f i = t)).card = (univ.filter (fun j ↦ b j t = 0)).card)
    (hunique : ∀ (j : κ) (u v : ℝ), |u-e| ≤ R → |v-e| ≤ R →
      b j u = 0 → b j v = 0 → u = v)
    (hcenter : ∀ (j : κ) (t : ℝ), |t-e| ≤ R → b j t = 0 → |b j e| ≤ C*R) :
    (univ.filter (fun i ↦ |f i-e| ≤ R)).card ≤
      (univ.filter (fun j ↦ |b j e| ≤ C*R)).card := by
  classical
  let roots := univ.filter (fun i ↦ |f i-e| ≤ R)
  let zeros := fun t : ℝ ↦ univ.filter (fun j ↦ b j t = 0)
  have inWindow {t : ℝ} (ht : t ∈ roots.image f) : |t-e| ≤ R := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hi).2
  have disjointZeros : (↑(roots.image f) : Set ℝ).PairwiseDisjoint zeros := by
    intro u hu v hv huv
    apply Finset.disjoint_left.mpr
    intro j hju hjv
    exact huv (hunique j u v (inWindow hu) (inWindow hv) (mem_filter.mp hju).2 (mem_filter.mp hjv).2)
  calc
    roots.card = ∑ t ∈ roots.image f, (roots.filter (fun i ↦ f i = t)).card :=
      card_eq_sum_card_image f roots
    _ = ∑ t ∈ roots.image f, (zeros t).card := by
      apply sum_congr rfl
      intro t ht
      rw [← show (univ.filter (fun i ↦ f i = t)).card = (zeros t).card from hfiber t (inWindow ht)]
      congr 1
      ext i
      simp only [roots, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun hi ↦ ⟨hi.symm ▸ inWindow ht, hi⟩⟩
    _ = ((roots.image f).biUnion zeros).card := (card_biUnion disjointZeros).symm
    _ ≤ _ := by
      apply card_le_card
      intro j hj
      obtain ⟨t, ht, hjt⟩ := mem_biUnion.mp hj
      exact mem_filter.mpr ⟨mem_univ _, hcenter j t (inWindow ht) (mem_filter.mp hjt).2⟩

end Papers.arxiv_2612_50207
