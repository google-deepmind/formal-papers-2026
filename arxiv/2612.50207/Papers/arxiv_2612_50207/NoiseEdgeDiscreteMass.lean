/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.NoiseEdgeMassTests
public import Papers.arxiv_2612_50207.StieltjesSupportEdge
import Mathlib.Tactic

/-! # Detecting positive spectral mass above the candidate edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

private abbrev Interval := Icc (-1 : ℝ) 1

/-- Finitely many exterior trace comparisons control the weighted sum of the
positive parts of the root excesses. The weights are nonnegative and their
total is bounded independently of the number of roots. -/
theorem finite_noise_edge_mass_tests {e M ε : ℝ} {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioi e)) (hε : 0 < ε) :
    ∃ U : Finset ({s : ℝ // 1 < s} × {a : ℝ // 0 < a}),
      ∀ {J : Type} [Fintype J] (d w : J → ℝ),
        (∀ j, d j ∈ Icc (-1) 1) → (∀ j, 0 ≤ w j) → (∑ j, w j) ≤ M →
        (∀ z ∈ U, dist (∑ j, w j / (z.1.val-d j)) (f z.1.val) < z.2.val) →
        (∑ j, w j * max (d j-e) 0) < ε := by
  classical
  obtain ⟨U, hU⟩ := finite_noise_measure_tests (Real.toNNReal M) (e := e) f hε
    (fun μ _ h ↦ stieltjes_cutoff_integral_eq_zero (μ : Measure Interval) hf h)
  refine ⟨U, ?_⟩
  intro J _ d w hd hw hM htests
  let a (j : J) : Interval := ⟨d j, hd j⟩
  let v (j : J) := (Real.toNNReal (w j)) • Measure.dirac (a j)
  let μ : FiniteMeasure Interval := ⟨∑ j, v j, by dsimp [v]; infer_instance⟩
  have hweight (j : J) : ((Real.toNNReal (w j) : ℝ≥0) : ℝ) = w j :=
    Real.coe_toNNReal _ (hw j)
  have hint (F : Interval → ℝ) :
      (∫ z, F z ∂(μ : Measure Interval)) = ∑ j, w j * F (a j) := by
    change (∫ z, F z ∂(∑ j, v j)) = _
    rw [integral_finsetSum_measure]
    · simp only [v, integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
        hweight]
    · intro j _
      exact (integrable_dirac (by simp)).smul_measure_nnreal
  have hm : μ.mass ≤ Real.toNNReal M := by
    have hone := hint (fun _ ↦ 1)
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, ← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal] at hone
    exact_mod_cast (show (μ.mass : ℝ) ≤ (Real.toNNReal M : ℝ) from
      hone.le.trans (hM.trans (Real.le_coe_toNNReal M)))
  have h := hU μ hm (fun z hz ↦ by
    rw [hint]
    simpa only [a, div_eq_mul_inv] using htests z hz)
  rwa [hint] at h

end Papers.arxiv_2612_50207.SphericalDesign
