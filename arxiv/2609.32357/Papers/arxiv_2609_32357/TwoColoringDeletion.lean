/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.TwoColoringStability
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sensitivity under edge deletion for two-coloring

Couple both executions through the same shifts and count the deletions that can affect each root's
shortest path, as in Proposition 4.6 of arXiv:2609.32357v1.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph Set Filter TauCeti
open scoped BigOperators

namespace ShiftColoring

variable {V : Type} [Fintype V] (G : SimpleGraph V) (ord : V ≃ Fin (Fintype.card V))

private def deleteCost (e : Sym2 V) (δ : V → ℝ) : ℝ :=
  hammingDist (color G ord δ) (color (G.deleteEdges {e}) ord δ)

private def jointDeletionSample (e : Sym2 V) (δ : V → ℝ) :
    HammingAssignment V × HammingAssignment V :=
  (sampleColor G ord δ, sampleColor (G.deleteEdges {e}) ord δ)

private theorem measurable_jointDeletionSample (e : Sym2 V) :
    Measurable (jointDeletionSample G ord e) :=
  (measurable_sampleColor G ord).prodMk (measurable_sampleColor (G.deleteEdges {e}) ord)

private def assignmentPairCost (z : HammingAssignment V × HammingAssignment V) : ℝ :=
  hammingDist (Hamming.ofHamming z.1) (Hamming.ofHamming z.2)

private theorem measurable_assignmentPairCost : Measurable (assignmentPairCost (V := V)) := by
  classical
  exact measurable_of_countable _

private theorem deleteCost_eq_pairCost (e : Sym2 V) :
    deleteCost G ord e = assignmentPairCost ∘ jointDeletionSample G ord e := by
  funext δ
  simp only [deleteCost, Function.comp_apply, assignmentPairCost, jointDeletionSample,
    sampleColor, Hamming.ofHamming_toHamming]

private theorem integrable_deleteCost {β : ℝ} (hβ : 0 < β) (e : Sym2 V) :
    Integrable (deleteCost G ord e) (expShiftLaw V β) := by
  let : IsProbabilityMeasure (expShiftLaw V β) := expShiftLaw_isProbabilityMeasure _ hβ
  rw [deleteCost_eq_pairCost G ord e]
  have hmeas : Measurable (assignmentPairCost ∘ jointDeletionSample G ord e) :=
    measurable_assignmentPairCost.comp (measurable_jointDeletionSample G ord e)
  refine (integrable_const (Fintype.card V : ℝ)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun δ ↦ ?_)
  change ‖(hammingDist (Hamming.ofHamming (jointDeletionSample G ord e δ).1)
    (Hamming.ofHamming (jointDeletionSample G ord e δ).2) : ℝ)‖ ≤ _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hammingDist_le_card_fintype

private theorem wasserstein_color_delete_le {β : ℝ} (hβ : 0 < β) (e : Sym2 V) :
    wasserstein (coloringLaw G ord hβ) (coloringLaw (G.deleteEdges {e}) ord hβ) ≤
      ∫ δ, deleteCost G ord e δ ∂expShiftLaw V β := by
  let P := expShiftLaw V β
  let π := P.map (jointDeletionSample G ord e)
  have hπ : IsCoupling π (coloringLaw G ord hβ).measure
      (coloringLaw (G.deleteEdges {e}) ord hβ).measure := by
    rw [measure_coloringLaw, measure_coloringLaw]
    exact isCoupling_map_prodMk_of_aemeasurable (measurable_sampleColor G ord).aemeasurable
      (measurable_sampleColor (G.deleteEdges {e}) ord).aemeasurable rfl rfl
  have hbound := wasserstein_le_couplingCost _ _ _ hπ
  change _ ≤ ∫ z, assignmentPairCost z ∂π at hbound
  rw [show π = P.map (jointDeletionSample G ord e) from rfl,
    integral_map (measurable_jointDeletionSample G ord e).aemeasurable
      measurable_assignmentPairCost.aestronglyMeasurable] at hbound
  rw [deleteCost_eq_pairCost G ord e]
  exact hbound

variable [DecidableRel G.Adj]

private theorem card_changedEdges_le_dist (δ : V → ℝ) (v : V) :
    (G.edgeFinset.filter
      (fun e ↦ color (G.deleteEdges {e}) ord δ v ≠ color G ord δ v)).card ≤
        G.dist (root G ord δ v) v := by
  classical
  obtain ⟨p, hp⟩ := (root_reachable G ord δ v).exists_walk_length_eq_dist
  calc
    _ ≤ p.edges.toFinset.card := by
      apply Finset.card_le_card
      intro e he
      exact List.mem_toFinset.mpr (mem_shortest_edges_of_color_ne G ord δ v p hp e
        (Finset.mem_filter.mp he).2)
    _ ≤ _ := by
      rw [← hp, ← p.length_edges]
      exact List.toFinset_card_le _

omit [DecidableRel G.Adj] in
private theorem root_dist_eq_zero_of_not_mem_support (δ : V → ℝ) (v : V)
    (hv : v ∉ G.support) : G.dist (root G ord δ v) v = 0 := by
  obtain ⟨p, hp⟩ := (root_reachable G ord δ v).exists_walk_length_eq_dist
  have hnil : p.Nil :=
    Walk.nil_of_isIsolated_of_mem_support ((G.notMem_support_iff_isIsolated).mp hv)
      p.end_mem_support
  rw [← hp, hnil.length_eq_zero]

omit [DecidableRel G.Adj] in
private theorem root_dist_le_expShiftMaximum [Nonempty V] (δ : V → ℝ) (v : V)
    (hδ : 0 ≤ δ v) : (G.dist (root G ord δ v) v : ℝ) ≤ expShiftMaximum δ := by
  have hscore := score_le_bestScore G δ (Reachable.refl v)
  rw [← score_root G ord δ v] at hscore
  simp only [score, dist_self, Nat.cast_zero, sub_zero] at hscore
  linarith [le_expShiftMaximum δ (root G ord δ v)]

private theorem support_card_le : (Finset.univ.filter fun v ↦ v ∈ G.support).card ≤
    2 * G.edgeFinset.card := by
  classical
  have heq : (∑ v : V, if v ∈ G.support then (1 : ℕ) else 0) =
      (Finset.univ.filter fun v ↦ v ∈ G.support).card :=
    Finset.sum_boole _ _
  rw [← G.sum_degrees_eq_twice_card_edges, ← heq]
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : v ∈ G.support
  · simpa [hv] using Nat.succ_le_iff.mpr ((G.degree_pos_iff_mem_support v).mpr hv)
  · simp [hv]

private theorem sum_deleteCost_le [Nonempty V] (δ : V → ℝ) (hδ : ∀ v, 0 ≤ δ v) :
    ∑ e ∈ G.edgeFinset, deleteCost G ord e δ ≤
      (2 * G.edgeFinset.card : ℝ) * expShiftMaximum δ := by
  classical
  let s := Finset.univ.filter fun v ↦ v ∈ G.support
  have hswap :
      (∑ e ∈ G.edgeFinset, deleteCost G ord e δ) =
        ∑ v : V, ((G.edgeFinset.filter
          (fun e ↦ color (G.deleteEdges {e}) ord δ v ≠ color G ord δ v)).card : ℝ) := by
    simp only [deleteCost, hammingDist]
    simp_rw [← Finset.sum_boole (R := ℝ)]
    rw [Finset.sum_comm]
    simp only [ne_comm]
  rw [hswap]
  calc
    _ ≤ ∑ v : V, if v ∈ G.support then expShiftMaximum δ else 0 := by
      apply Finset.sum_le_sum
      intro v _
      have hbound := Nat.cast_le (α := ℝ).mpr (card_changedEdges_le_dist G ord δ v)
      by_cases hv : v ∈ G.support
      · exact (ite_eq_left hv) ▸ hbound.trans
          (root_dist_le_expShiftMaximum G ord δ v (hδ v))
      · simpa only [ite_eq_right hv, root_dist_eq_zero_of_not_mem_support G ord δ v hv,
          Nat.cast_zero] using hbound
    _ = (s.card : ℝ) * expShiftMaximum δ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hc : (s.card : ℝ) ≤ 2 * G.edgeFinset.card := by exact_mod_cast support_card_le G
      exact mul_le_mul_of_nonneg_right hc ((hδ (Classical.arbitrary V)).trans
        (le_expShiftMaximum δ (Classical.arbitrary V)))

/-- The average Wasserstein distance to the coloring laws after a uniform edge deletion. -/
def graphAverageSensitivity {β : ℝ} (hβ : 0 < β) : ℝ := by
  classical
  exact if G.edgeFinset = ∅ then 0 else
    (∑ e ∈ G.edgeFinset,
      wasserstein (coloringLaw G ord hβ) (coloringLaw (G.deleteEdges {e}) ord hβ)) /
        G.edgeFinset.card

/-- Exponential-shift two-coloring has logarithmic average sensitivity. -/
theorem graphAverageSensitivity_le [Nonempty V] {β : ℝ} (hβ : 0 < β) :
    graphAverageSensitivity G ord hβ ≤ 2 * ((1 + Real.log (Fintype.card V)) / β) := by
  classical
  have hlog : 0 ≤ Real.log (Fintype.card V) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Fintype.card_pos)
  by_cases hE : G.edgeFinset = ∅
  · simpa only [graphAverageSensitivity, ite_eq_left hE] using
      mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
        (div_nonneg (add_nonneg zero_le_one hlog) hβ.le)
  have hpos : (0 : ℝ) < G.edgeFinset.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE)
  rw [graphAverageSensitivity, ite_eq_right hE, div_le_iff₀ hpos]
  let P := expShiftLaw V β
  calc
    _ ≤ ∑ e ∈ G.edgeFinset, ∫ δ, deleteCost G ord e δ ∂P :=
      Finset.sum_le_sum fun e _ ↦ wasserstein_color_delete_le G ord hβ e
    _ = ∫ δ, ∑ e ∈ G.edgeFinset, deleteCost G ord e δ ∂P :=
      (integral_finsetSum G.edgeFinset fun e _ ↦ integrable_deleteCost G ord hβ e).symm
    _ ≤ ∫ δ, (2 * G.edgeFinset.card : ℝ) * expShiftMaximum δ ∂P := by
      refine integral_mono_ae (integrable_finsetSum _ fun e _ ↦
        integrable_deleteCost G ord hβ e) ((expShiftMaximum_integrable hβ).const_mul _)
        ((expShiftLaw_ae_pos hβ).mono fun δ hδ ↦ sum_deleteCost_le G ord δ fun v ↦ (hδ v).le)
    _ ≤ _ := by
      rw [integral_const_mul]
      calc
        _ ≤ (2 * G.edgeFinset.card : ℝ) * ((1 + Real.log (Fintype.card V)) / β) :=
          mul_le_mul_of_nonneg_left (expShiftMaximum_expectation_le hβ) (by positivity)
        _ = _ := by ring

/-- Proposition 4.6 with explicit constants. -/
theorem stable_twoColoring (hn : 2 ≤ Fintype.card V)
    {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1)
    (f : V → Bool) (hf : ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v) :
    ((∫ δ, ((G.edgeFinset.filter (fun e ↦ violates (color G ord δ) e)).card : ℝ)
      ∂expShiftLaw V ε) ≤ ε * G.edgeFinset.card) ∧
      graphAverageSensitivity G ord hε ≤ 2 * ((1 + Real.log (Fintype.card V)) / ε) := by
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact ⟨expected_violations_le G ord hε f hf, graphAverageSensitivity_le G ord hε⟩

/-- The hypotheses admit a two-vertex graph with an edge. -/
example :
    ∃ (G : SimpleGraph Bool) (_ : DecidableRel G.Adj) (f : Bool → Bool),
      2 ≤ Fintype.card Bool ∧ G.edgeFinset.Nonempty ∧
      ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v := by
  classical
  let G : SimpleGraph Bool := ⊤
  refine ⟨G, inferInstance, id, by decide, ⟨s(false, true), ?_⟩, ?_⟩
  · exact G.mem_edgeFinset.mpr (by decide)
  · exact fun _ _ h ↦ h

end ShiftColoring

end

end

end Papers.arxiv_2609_32357
