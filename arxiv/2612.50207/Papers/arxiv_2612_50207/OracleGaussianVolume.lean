/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleNullSections
public import Papers.arxiv_2612_50207.SphericalSampleLikelihood
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic

/-! # Absolute continuity of the Gaussian oracle experiment -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory WithLp

private theorem pi_copies_ac_volume {ι D : Type*} [Fintype ι] [MeasureSpace D]
    [SigmaFinite (volume : Measure D)] (μ : Measure D) [IsProbabilityMeasure μ]
    (h : μ ≪ volume) : Measure.pi (fun _ : ι ↦ μ) ≪ volume := by
  let f := μ.rnDeriv volume
  have he : volume.withDensity f = μ := Measure.withDensity_rnDeriv_eq _ _ h
  have hs : SigmaFinite (volume.withDensity f) := by rw [he]; infer_instance
  have heq : Measure.pi (fun _ : ι ↦ μ) =
      (volume : Measure (ι → D)).withDensity (fun z ↦ ∏ i, f (z i)) := by
    calc
      _ = Measure.pi (fun _ : ι ↦ volume.withDensity f) := by rw [he]
      _ = _ := pi_withDensity_product (fun _ : ι ↦ volume) (fun _ ↦ f)
        (fun _ ↦ Measure.measurable_rnDeriv _ _)
  rw [heq]
  exact withDensity_absolutelyContinuous _ _

/-- For every fixed pair of true directions the full Gaussian data law is absolutely
continuous with respect to volume on the space of all raw observations. -/
theorem sphericalSamplingKernel_ac_volume (n p q : ℕ) (ρ : ℝ) (hρ : |ρ| < 1)
    (θ : SphericalParameters p q) :
    sphericalSamplingKernel n p q ρ θ ≪ (volume : Measure (SphericalSample n p q)) := by
  let I := Fin (p+1) ⊕ Fin (q+1)
  have hreal : gaussianReal 0 1 ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hstd : stdGaussian (EuclideanSpace ℝ I) ≪ volume := by
    rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp I).map_eq]
    exact (MeasurableEquiv.toLp 2 (I → ℝ)).measurableEmbedding.absolutelyContinuous_map
      (pi_copies_ac_volume _ hreal)
  rw [sphericalSamplingKernel_withDensity n p q ρ hρ θ]
  exact (withDensity_absolutelyContinuous _ _).trans (pi_copies_ac_volume _ hstd)

end Papers.arxiv_2612_50207
