/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.SpectralFlowMeasureUnique
public import Papers.pisot.Pisot.SpectralRoof
public import Papers.pisot.Pisot.SpectralUniqueMeasure

public section

/-! # Existence and uniqueness of the invariant probability for native Perron roofs -/

open MeasureTheory
open scoped Matrix

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

theorem existsUnique_flowInvariantProbability_of_conjugacy (σ : Substitution) (ℓ ℓ' : Letter → ℝ)
    (e : Suspension σ ℓ ≃ₜ Suspension σ ℓ')
    (he : ∀ t z, e (translate σ ℓ t z) = translate σ ℓ' t (e z))
    (h : ∃! μ, FlowInvariantProbability σ ℓ' μ) :
    ∃! ν, FlowInvariantProbability σ ℓ ν := by
  have he' (t : ℝ) (z : Suspension σ ℓ') :
      e.symm (translate σ ℓ' t z) = translate σ ℓ t (e.symm z) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  obtain ⟨μ, hμ, huniq⟩ := h
  refine ⟨μ.map e.symm, flowInvariantProbability_map_conjugacy σ ℓ' ℓ e.symm he' μ hμ,
    fun ν hν ↦ ?_⟩
  have heq := huniq (ν.map e) (flowInvariantProbability_map_conjugacy σ ℓ ℓ' e he ν hν)
  rw [← heq, Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show e.symm ∘ e = id from funext e.symm_apply_apply, Measure.map_id]

/-- Under the native primitive irreducible Pisot assumptions, every Perron
tiling suspension has exactly one probability invariant under all real times. -/
theorem existsUnique_native_flowInvariantProbability
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (σ : Substitution) (β : ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (ℓ : Letter → ℝ)
    (hℓ : IsPerronLength σ β ℓ) :
    ∃! ν, FlowInvariantProbability σ ℓ ν := by
  have hshift := existsUnique_native_shiftInvariantProbability σ β hprim hP
  obtain ⟨f, _, _, _, hc, _, _, _, e, _, he⟩ := native_perron_suspension_conjugacy σ β ℓ hprim hP hℓ
  exact existsUnique_flowInvariantProbability_of_conjugacy σ ℓ (fun _ ↦ ℓ ⬝ᵥ f) e he
    (existsUnique_flowInvariantProbability_constantRoof σ (ℓ ⬝ᵥ f) hc hshift)


end Papers.pisot.Pisot.Native
