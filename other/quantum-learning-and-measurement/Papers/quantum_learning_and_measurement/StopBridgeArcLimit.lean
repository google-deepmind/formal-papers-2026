/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeArcKernel

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

theorem band_eventual : ∀ᶠ r in 𝓝[<] (1:ℝ), band r := by
  exact (eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))).and self_mem_nhdsWithin

theorem radial_limit (ht : gap t ≠ 0) :
    Tendsto (fun r => radial r t) (𝓝[<] 1) (𝓝 (density t)) := by
  have hh : ContinuousAt (fun r => radial r t) 1 := by
    unfold radial
    fun_prop (disch := simp [ht])
  have he : radial 1 t = density t := by
    rw [radial,density]
    field_simp
    ring
  rw [← he]
  exact hh.continuousWithinAt

theorem radial_measurable (r : ℝ) : Measurable (radial r) := by
  unfold radial gap
  fun_prop

theorem density_measurable : Measurable density := by
  unfold density gap
  fun_prop

theorem radial_lower (hr : band r) (ht : 0 < gap t) :
    (2*r / (1+r)) * radial r t ≤ density t := by
  have hp := hr.1
  rw [radial,density,mul_left_comm,← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) ht]
  linarith only [mul_nonneg (by positivity : 0 ≤ (2*π)⁻¹) (sq_nonneg (1-r))]

/-- `weighted` is given by `∫⁻ t, ENNReal.ofReal (density t) * L t ∂angles`. -/
def weighted (L : ℝ → ℝ≥0∞) :=
  ∫⁻ t, ENNReal.ofReal (density t) * L t ∂angles

/-- `approached` is given by `∫⁻ t, ENNReal.ofReal (radial r t) * L t ∂angles`. -/
def approached (L : ℝ → ℝ≥0∞) (r : ℝ) :=
  ∫⁻ t, ENNReal.ofReal (radial r t) * L t ∂angles

theorem weighted_fatou {L : ℝ → ℝ≥0∞} (hl : AEMeasurable L angles) :
    weighted L ≤ liminf (approached L) (𝓝[<] 1) := by
  have ha (r : ℝ) := (radial_measurable r).ennreal_ofReal.aemeasurable.mul hl
  refine le_trans ?_ (lintegral_liminf_le' (u := 𝓝[<] (1:ℝ)) ha)
  refine lintegral_mono fun t => ?_
  by_cases ht : gap t = 0
  · simp [density,ht]
  have hp : 0 < density t := div_pos (by positivity) (lt_of_le_of_ne (gap_nonneg t) (Ne.symm ht))
  have hh := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (radial_limit ht)) (b := L t)
    (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hp))
  exact hh.liminf_eq.ge

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
