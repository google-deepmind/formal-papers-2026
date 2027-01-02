/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PencilPenaltyBounds
public import Papers.arxiv_2612_50207.TraceEstimator
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! # Measurability of a uniform sample gap on a penalty set -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "Rows" => Fin n → EuclideanSpace ℝ I
local notation "Z[" r "]" => viewData (observationColumns r) id

/-- Measurability of a gap required at every penalty in K. The restriction of the
sample gap to K is continuous, so a fixed countable dense subset suffices. -/
theorem measurableSet_uniform_sampleRidgeGap (dim : 2 ≤ N) (K : Set (ℝ × ℝ))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hk : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2) (g : ℝ) :
    MeasurableSet {r : Rows | ∀ z ∈ K,
      g ≤ leadingRidgeGap dim z.1 z.2 (empiricalGram Z[r])} := by
  classical
  let gap (r : Rows) (z : K) := leadingRidgeGap dim z.val.1 z.val.2 (empiricalGram Z[r])
  have hcont (r : Rows) : Continuous (gap r) := by
    let S := empiricalGram Z[r]
    have hroot (k : Fin N) : Continuous (fun z : K ↦ selectedRidgeRoot z.val.1 z.val.2 k S) := by
      let c := ‖ridgeCrossMatrix S‖ / ℓ^2
      suffices LipschitzWith (Real.toNNReal c) (fun z : K ↦ selectedRidgeRoot z.val.1 z.val.2 k S)
        from this.continuous
      apply LipschitzWith.of_dist_le_mul
      intro z w
      have hc : 0 ≤ c := by dsimp [c]; positivity
      rw [Real.dist_eq, Real.coe_toNNReal _ hc]
      change _ ≤ c * dist z.val w.val
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact selectedRidgeRoot_sub_le_penalty S (empiricalGram_posSemidef _) hℓ (hk _ z.prop).1
        (hk _ z.prop).2 (hk _ w.prop).1 (hk _ w.prop).2 k
    exact (hroot ((0 : Fin 2).castLE dim)).sub (hroot ((1 : Fin 2).castLE dim))
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense K
  have : Countable s := hs.to_subtype
  have heq : {r : Rows | ∀ z ∈ K, g ≤ leadingRidgeGap dim z.1 z.2 (empiricalGram Z[r])} =
      ⋂ t : s, {r : Rows | g ≤ gap r t.val} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h t
      exact h _ t.val.prop
    · intro h z hz
      have hc : IsClosed {v : K | g ≤ gap r v} := isClosed_le continuous_const (hcont r)
      have hin : s ⊆ {v : K | g ≤ gap r v} := fun v hv ↦ h ⟨v, hv⟩
      exact (hc.closure_subset_iff.mpr hin) (hd ⟨z, hz⟩)
  rw [heq]
  exact MeasurableSet.iInter fun t ↦
    measurableSet_le measurable_const (measurable_sampleRidgeGap dim t.val.val.1 t.val.val.2)

end Papers.arxiv_2612_50207
