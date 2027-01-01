/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Forcing.RoundLaw

/-!
# The average cost over any full turn of the rounding parameter
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open MeasureTheory Filter _root_.Set
open scoped ENNReal Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {l : ℝ}

/-- Uniform averaging over the half-open unit interval. -/
def unitInterval : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitInterval where
  measure_univ := by simp [unitInterval, Real.volume_Ioc]

theorem local_mean (l r : ℝ) (x : ℝ × ℝ) :
    ∫ t, roundedCost l (r + t) x ∂unitInterval = pairCost l x := by
  let h := (rounded_tent (x.1 + r) (x.2 + r)).add
    ((rounded_dist (x.1 + r) (x.2 + r)).scale l)
  have he := h.value
  rw [intervalIntegral.integral_of_le zero_le_one, add_sub_add_right_eq_sub] at he
  simpa only [unitInterval, roundedCost, pairCost, rounded, add_assoc] using he

theorem jointly_integrable (hμ : Integrable (fun x => x) μ) (l r : ℝ) :
    Integrable (fun z : ℝ × (ℝ × ℝ) => roundedCost l (r + z.1) z.2)
      (unitInterval.prod (μ.prod μ)) := by
  let f := fun z : ℝ × (ℝ × ℝ) => (r + z.1, z.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hm : Measurable (fun z : ℝ × (ℝ × ℝ) => roundedCost l (r + z.1) z.2) := by
    change Measurable ((fun z : ℝ × (ℝ × ℝ) => roundedCost l z.1 z.2) ∘ f)
    exact (shifted_measurable l).comp hf
  apply ((majorant_integrable hμ l).comp_snd unitInterval).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun z => roundedCost_bound _ _ _

theorem global_mean (hμ : Integrable (fun x => x) μ) (l r : ℝ) :
    ∫ t, roundedValue μ l (r + t) ∂unitInterval = lawCost l μ := by
  unfold roundedValue
  rw [integral_integral_swap (f := fun t x => roundedCost l (r + t) x)
    (jointly_integrable hμ l r)]
  simp_rw [local_mean]
  rfl

end Papers.HeineShephard.Arithmetic.Forcing
