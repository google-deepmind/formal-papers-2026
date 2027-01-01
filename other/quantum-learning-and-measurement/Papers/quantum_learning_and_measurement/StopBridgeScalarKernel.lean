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

public import Papers.quantum_learning_and_measurement.StopBridgeScalarEntropy

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

/-- `errorIntegral` is given by `∫ t, radial r t * residual (f (circle t)) ∂angles`. -/
def errorIntegral (f : ℂ → ℂ) (r : ℝ) :=
  ∫ t, radial r t * residual (f (circle t)) ∂angles

/-- `correction` is given by `2 * offset (f r) / (1-r)`. -/
def correction (f : ℂ → ℂ) (r : ℝ) := 2 * offset (f r) / (1-r)

/-- `loss` is given by `entropy (f (circle t))`. -/
def loss (f : ℂ → ℂ) (t : ℝ) := entropy (f (circle t))
/-- `dev` is given by `ENNReal.ofReal (residual (f (circle t)))`. -/
def dev (f : ℂ → ℂ) (t : ℝ) := ENNReal.ofReal (residual (f (circle t)))

theorem residual_continuous : Continuous residual := by unfold residual;fun_prop

theorem boundary_continuous (hf : ContinuousOn f (closedBall 0 1)) :
    Continuous (fun t => f (circle t)) :=
  hf.comp_continuous circle_continuous fun t => sphere_subset_closedBall (circle_sphere t)

theorem boundary_nonzero (hf : inside f) (hw : w ∈ closedBall (0 : ℂ) 1) (hn : f w ≠ 0) :
    ∀ᵐ t ∂angles, f (circle t) ≠ 0 := by
  have h : (closedBall (0:ℂ) 1 \ {z | f z ≠ 0}).Finite := by
    apply (isCompact_closedBall _ _).finite_sdiff_of_mem_codiscreteWithin
    rcases AnalyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected
        hf isPreconnected_closedBall with hf | hf
    · exact (hn (hf hw)).elim
    exact hf
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  refine measure_mono_null ?_
    ((h.countable.preimage_circleMap 0 (show (1:ℝ) ≠ 0 from one_ne_zero)).measure_zero volume)
  exact fun t ht => ⟨sphere_subset_closedBall (circle_sphere t),ht⟩

theorem real_mean (hf : inside f) (hr : band r) :
    (∫ t, radial r t * (f (circle t) - 1).re ∂angles) = (f r - 1).re / (1-r) := by
  have hh : HarmonicOnNhd (fun z => (f z - 1).re) (closedBall 0 1) :=
    fun z hz => ((hf z hz).sub analyticAt_const).harmonicAt_re
  rw [radial_average hr (fun z => (f z - 1).re),hh.circleAverage_poissonKernel_smul hr.ball]

theorem error_integrable (hf : ContinuousOn f (closedBall 0 1)) (hr : band r) :
    Integrable (fun t => radial r t * residual (f (circle t))) angles := by
  refine radial_integrable (u:=fun z => residual (f z)) hr ?_
  exact ContinuousOn.circleIntegrable zero_le_one
    ((residual_continuous.comp_continuousOn hf).mono sphere_subset_closedBall)

theorem offset_integrable (hf : inside f) (hr : band r) :
    Integrable (fun t => radial r t * (f (circle t)-1).re) angles := by
  refine radial_integrable (u:=fun z => (f z - 1).re) hr ?_
  have hh := (AnalyticOnNhd.continuousOn hf).sub (continuousOn_const (c:=(1:ℂ)))
  exact ContinuousOn.circleIntegrable zero_le_one
    ((Complex.continuous_re.comp_continuousOn hh).mono sphere_subset_closedBall)

theorem error_approach (hf : ContinuousOn f (closedBall 0 1)) (hr : band r) :
    approached (dev f) r = ENNReal.ofReal (errorIntegral f r) :=
  approached_integral (g':=fun t => residual (f (circle t))) hr
    (.of_forall fun _ => sq_nonneg _) (error_integrable hf hr)

end Local
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
