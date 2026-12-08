/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Geometry
public import Mathlib.MeasureTheory.Measure.Haar.Unique

public section

/-! # Invariant phase probabilities for dense group rotations -/

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace Papers.pisot.Pisot.Geometry

variable {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]

/-- An invariant probability for translations by a dense family is Haar.
Continuity of translated bounded test integrals extends invariance to all
translations. -/
theorem isAddHaarMeasure_of_dense_translations {ι : Type*} {ρ : ι → G} (hd : DenseRange ρ)
    (μ : ProbabilityMeasure G)
    (hinv : ∀ t, MeasurePreserving (fun x ↦ ρ t + x) (μ : Measure G) μ) :
    (μ : Measure G).IsAddHaarMeasure := by
  have hshift (g : G) : Measurable (fun x : G ↦ g + x) :=
    (continuous_const.add continuous_id).measurable
  have htest (f : G →ᵇ ℝ) : Continuous (fun g : G ↦ ∫ x, f (g + x) ∂(μ : Measure G)) := by
    apply continuous_of_dominated (bound := fun _ : G ↦ ‖f‖)
    · exact fun g ↦ (f.continuous.measurable.comp (hshift g)).aestronglyMeasurable
    · exact fun g ↦ Filter.Eventually.of_forall (fun x ↦ f.norm_coe_le_norm (g + x))
    · exact integrable_const _
    · exact Filter.Eventually.of_forall
        (fun x ↦ f.continuous.comp (continuous_id.add continuous_const))
  let : (μ : Measure G).IsAddLeftInvariant := ⟨fun g ↦ by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map (hshift g).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    refine hd.induction_on (p := fun a ↦ (∫ x, f (a + x) ∂(μ : Measure G)) =
      ∫ x, f x ∂(μ : Measure G)) g (isClosed_eq (htest f) continuous_const) ?_
    intro t
    rw [← integral_map (hshift (ρ t)).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      (hinv t).map_eq]⟩
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ
    (by simp) (by simp) (by simp)

/-- For a dense phase rotation the reference Haar probability is the only
flow-invariant probability. -/
theorem invariant_eq_haar_of_dense_translation_flow (ψ : Flow ℝ G) {ρ : ℝ → G}
    (hd : DenseRange ρ) (hrot : ∀ t x, ψ t x = ρ t + x)
    (m : ProbabilityMeasure G) [Measure.IsAddHaarMeasure (m : Measure G)]
    (ν : ProbabilityMeasure G)
    (hinv : ∀ t : ℝ, MeasurePreserving (ψ t) (ν : Measure G) ν) : ν = m := by
  let : (ν : Measure G).IsAddHaarMeasure :=
    isAddHaarMeasure_of_dense_translations hd ν (fun t ↦ by
      simpa only [show ψ t = (fun x ↦ ρ t + x) from funext (hrot t)] using hinv t)
  exact ProbabilityMeasure.toMeasure_injective (Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure
    (ν : Measure G) (m : Measure G))


end Papers.pisot.Pisot.Geometry
