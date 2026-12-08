/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Target

import Papers.pisot.Pisot.General.UnaryCircle
import Papers.pisot.Pisot.General.UnarySuspension

public section

noncomputable section
open MeasureTheory Function Set

namespace Papers.pisot.Pisot.Native
open Papers.pisot.Pisot.SpectralTransport Papers.pisot.Pisot.General.Unary

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard] {σ : Substitution}

theorem unary_tiling_spectrum (o : Subshift σ) [Subsingleton (Subshift σ)] (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) : TilingPurePoint σ ℓ := by
  let c := roof ℓ o
  let : Fact (0 < c) := ⟨hℓ _⟩
  let e := unaryCircleEquiv o ℓ
  let H : Measure (AddCircle c) := AddCircle.haarAddCircle
  let ν := H.map e.symm
  have hM : MeasurePreserving e.symm H ν := e.symm.measurable.measurePreserving H
  have ht (t : ℝ) : Semiconj e (translate σ ℓ t) (circleMotion c t) := unaryCircleEquiv_motion o ℓ t
  have ht' (t : ℝ) : Semiconj e.symm (circleMotion c t) (translate σ ℓ t) := by
    intro z
    apply e.injective
    simp [ht t (e.symm z)]
  have hinv (t : ℝ) := hM.of_semiconj (circleMotion_preserves c t) (ht' t)
      (measurable_translate σ ℓ t)
  refine ⟨ν, ⟨inferInstanceAs (IsProbabilityMeasure (H.map e.symm)), hinv⟩, ?_, ?_⟩
  · rintro ζ ⟨hp, hz⟩
    let : IsProbabilityMeasure ζ := hp
    have hmζ : MeasurePreserving e ζ (ζ.map e) := e.measurable.measurePreserving ζ
    have hζ : ζ.map e = H := unique_circle_probability c _ fun t =>
      hmζ.of_semiconj (hz t) (ht t) (circleMotion_preserves c t).measurable
    dsimp [ν]
    rw [← hζ, Measure.map_map e.symm.measurable e.measurable, show e.symm ∘ e = id from
      funext e.symm_apply_apply, Measure.map_id]
  · exact dense_eigenfunctions_factor phase hM (circleMotion_preserves c) hinv
      (fun t => pull_surjective_of_inverse (hinv t) (hinv (-t))
        (fun z => by rw [← translate_add, neg_add_cancel, translate_zero]))
      (fun t => ae_of_all _ (ht' t)) (dense_circle_eigenfunctions c)

end Papers.pisot.Pisot.Native
