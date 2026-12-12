module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.Concentration
public import Papers.arxiv_2607_10119.PathStatisticHistory
import Papers.arxiv_2607_10119.PathStatisticStep
import Papers.arxiv_2607_10119.PathVariance
import Papers.arxiv_2607_10119.PathVarianceAlgebra
import Mathlib.Tactic

/-!
# Variance after a fixed WSK history on a path
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability.PMF
open scoped BigOperators

variable {C : Type*} [DecidableEq C] {n : ℕ}

private theorem swapColorPair_involutive (a b : C) : Function.Involutive (swapColorPair a b) := by
  intro S
  apply Subtype.ext
  simp only [swapColorPair, Finset.map_map]
  have h : (Equiv.swap a b).toEmbedding.trans (Equiv.swap a b).toEmbedding =
      Function.Embedding.refl C := by
    exact congrArg Equiv.toEmbedding (Equiv.swap_swap a b)
  rw [h, Finset.map_refl]

private theorem pathEdgeColorFrequency_recolor_swap (a b : C)
    (ρ : (pathGraph (n + 2)).Coloring C) (T : WSKColorPair C) :
    pathEdgeColorFrequency T ((pathGraph (n + 2)).recolorOfEquiv (Equiv.swap a b) ρ) =
      pathEdgeColorFrequency (swapColorPair a b T) ρ := by
  rw [pathEdgeColorFrequency, pathEdgeColorFrequency]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let h : (pathGraph (n + 2)).Adj i.castSucc i.succ := pathGraph_adj.mpr (Or.inl rfl)
  have hp :
      edgeColorPair ((pathGraph (n + 2)).recolorOfEquiv (Equiv.swap a b) ρ) h =
        swapColorPair a b (edgeColorPair ρ h) := by
    apply Subtype.ext
    simp only [edgeColorPair_val, swapColorPair, Finset.map_insert, Finset.map_singleton]
    rfl
  have he : swapColorPair a b (edgeColorPair ρ h) = T ↔ edgeColorPair ρ h = swapColorPair a b T :=
    (swapColorPair_involutive a b).eq_iff
  simp only [hp, he]

variable [Fintype C]

private theorem expectation_pathEdgeFrequency_sum (μ : PMF ((pathGraph (n + 2)).Coloring C))
    (T : WSKColorPair C) :
    expectation μ (pathEdgeColorFrequency T) =
      (∑ i : Fin (n + 1), expectation μ (fun ρ ↦
        if edgeColorPair ρ (v := i.castSucc) (w := i.succ) (pathGraph_adj.mpr (Or.inl rfl)) = T
        then 1 else 0)) / (n + 1) := by
  simp only [expectation, pathEdgeColorFrequency, ← mul_div_assoc, ← Finset.sum_div,
    Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The one-step conditional mean of the path frequency averages the original and
relabeled frequencies. -/
theorem expectation_wskColorPairKernel_pathEdgeColorFrequency (σ : (pathGraph (n + 2)).Coloring C)
    (a b : C) (hab : a ≠ b) (T : WSKColorPair C) :
    expectation (wskColorPairKernel σ ⟨{a, b}, Finset.card_pair hab⟩)
      (pathEdgeColorFrequency T) =
      (pathEdgeColorFrequency T σ + pathEdgeColorFrequency (swapColorPair a b T) σ) / 2 := by
  let τ := (pathGraph (n + 2)).recolorOfEquiv (Equiv.swap a b) σ
  let edge (i : Fin (n + 1)) : (pathGraph (n + 2)).Adj i.castSucc i.succ :=
    pathGraph_adj.mpr (Or.inl rfl)
  let z (ρ : (pathGraph (n + 2)).Coloring C) (i : Fin (n + 1)) : ℝ :=
    if edgeColorPair ρ (edge i) = T then 1 else 0
  have hz (i : Fin (n + 1)) :
      expectation (wskColorPairKernel σ ⟨{a, b}, Finset.card_pair hab⟩) (fun ρ ↦ z ρ i) =
        (z σ i + z τ i) / 2 :=
    expectation_wskColorPairKernel_edgeColorPair σ a b hab (edge i) (fun S ↦ if S = T then 1 else 0)
  rw [expectation_pathEdgeFrequency_sum]
  change (∑ i, expectation _ (fun ρ ↦ z ρ i)) / (n + 1) = _
  simp only [hz, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [← pathEdgeColorFrequency_recolor_swap a b σ T]
  change (∑ i, z σ i + ∑ i, z τ i) / 2 / (n + 1) =
    ((∑ i, z σ i) / (n + 1) + (∑ i, z τ i) / (n + 1)) / 2
  ring

/-- Lemma 5.2, for any starting path coloring and any observed color pair. -/
theorem variance_wskColorPairHistory_pathEdgeColorFrequency
    (σ : (pathGraph (n + 2)).Coloring C) (history : List (WSKColorPair C)) (T : WSKColorPair C) :
    variance (wskColorPairHistory σ history) (pathEdgeColorFrequency T) ≤
      (history.length : ℝ) / (n + 1) := by
  classical
  induction history using List.reverseRecOn generalizing T with
  | nil =>
    simp [wskColorPairHistory, variance, expectation, PMF.pure_apply,
      apply_ite ENNReal.toReal, ite_mul]
  | append_singleton history S ih =>
    obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp S.property
    have he : S = (⟨{a, b}, Finset.card_pair hab⟩ : WSKColorPair C) := Subtype.ext hS
    subst S
    let μ := wskColorPairHistory σ history
    let κ (ρ : (pathGraph (n + 2)).Coloring C) :=
      wskColorPairKernel ρ ⟨{a, b}, Finset.card_pair hab⟩
    let Y := pathEdgeColorFrequency T (n := n)
    let Y' := pathEdgeColorFrequency (swapColorPair a b T) (n := n)
    have hstep : wskColorPairHistory σ (history ++ [⟨{a, b}, Finset.card_pair hab⟩]) =
        μ.bind κ := by
      simp only [wskColorPairHistory, List.foldl_append, List.foldl_cons, List.foldl_nil, μ, κ]
    rw [hstep, variance_bind]
    have h₁ : expectation μ (fun ρ ↦ variance (κ ρ) Y) ≤ 1 / (n + 1 : ℝ) := by
      rw [← expectation_const μ (1 / (n + 1 : ℝ))]
      exact expectation_mono μ (fun ρ ↦
        variance_wskColorPairKernel_pathEdgeColorFrequency ρ a b hab T)
    have h₂ : variance μ (fun ρ ↦ expectation (κ ρ) Y) ≤ (history.length : ℝ) / (n + 1) := by
      have hkernel (ρ : (pathGraph (n + 2)).Coloring C) :
          expectation (κ ρ) Y = (Y ρ + Y' ρ) / 2 :=
        expectation_wskColorPairKernel_pathEdgeColorFrequency ρ a b hab T
      simp only [hkernel]
      exact (variance_average_le_max μ Y Y').trans (max_le (ih T) (ih (swapColorPair a b T)))
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add, Nat.cast_add,
      Nat.cast_one, add_div]
    linarith

end

end Papers.arxiv_2607_10119
