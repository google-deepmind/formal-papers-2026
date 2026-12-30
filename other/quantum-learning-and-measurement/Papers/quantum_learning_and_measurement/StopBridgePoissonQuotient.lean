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

public import Papers.quantum_learning_and_measurement.StopBridgePoissonMass

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset InnerProductSpace
namespace Average
open Local

/-- `supporting` is given by `(2 * conj a * v - (‖a‖^2:ℂ)).re`. -/
def supporting (a v : ℂ) := (2 * conj a * v - (‖a‖^2:ℂ)).re

/-- `slopeEnergy` is given by `ENNReal.ofReal (‖f z - a‖^2 / ‖z-1‖^2)`. -/
def slopeEnergy (a : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  ENNReal.ofReal (‖f z - a‖^2 / ‖z-1‖^2)

theorem support_self (a : ℂ) : supporting a a = ‖a‖^2 := by
  rw [supporting,mul_assoc,Complex.conj_mul',← Complex.ofReal_pow,two_mul,add_sub_cancel_right,
      Complex.ofReal_re]

theorem support_lower (a v : ℂ) : supporting a v ≤ ‖v‖^2 := by
  have h := sq_nonneg ‖v-a‖
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,mul_comm v] at h
  rw [supporting,mul_assoc,← Complex.ofReal_pow,Complex.sub_re,Complex.ofReal_re,
    two_mul,Complex.add_re]
  linarith

theorem support_harmonic (hf : inside f) (a : ℂ) :
    HarmonicOnNhd (fun z => supporting a (f z)) (closedBall 0 1) := by
  intro z hz
  have hh : AnalyticAt ℂ (fun v => 2 * conj a * f v - (‖a‖^2:ℂ)) z :=
    (analyticAt_const.mul (hf z hz)).sub analyticAt_const
  exact hh.harmonicAt_re

theorem circle_majorant (hf : inside f) (hw : w ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal (‖f w‖^2) ≤ mean w (fun z => ENNReal.ofReal (‖f z‖^2)) := by
  have hc := AnalyticOnNhd.continuousOn hf
  have hh := support_harmonic hf (f w)
  have he : ContinuousOn (fun z => ‖f z‖^2) (closedBall 0 1) := hc.norm.pow 2
  rw [mean_integral hw he (fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← support_self (f w),← support_identity hw hh]
  refine integral_mono (kernel_integrable hw hh.continuousOn) (kernel_integrable hw he) ?_
  exact fun t => mul_le_mul_of_nonneg_left (support_lower _ _) (kernel_positive hw _)

theorem off_anchor {u : ℂ} (he : f 1 = u) (hz : z ≠ 1) :
    slopeEnergy u f z = ENNReal.ofReal (‖dslope f 1 z‖^2) := by
  rw [slopeEnergy,dslope_of_ne _ hz,slope_def_field,norm_div,div_pow,he]

theorem slope_mean {u : ℂ} (hf : inside f) (he : f 1 = u) (hw : w ∈ ball (0 : ℂ) 1) :
    slopeEnergy u f w ≤ mean w (slopeEnergy u f) := by
  have hn : w ≠ 1 := fun hh => by simp [hh] at hw
  rw [off_anchor he hn]
  refine (circle_majorant (AnalyticOnNhd.dslope hf 1) hw).trans_eq ?_
  apply lintegral_congr_ae
  have h : ∀ᵐ t ∂angles, circle t - 1 ≠ 0 := boundary_nonzero
    (f:=fun z => z-1) (fun _ _ => analyticAt_id.sub analyticAt_const)
    (w:=0) (by simp) (by simp)
  filter_upwards [h] with t ht
  rw [off_anchor he (sub_ne_zero.mp ht)]

end Average
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
