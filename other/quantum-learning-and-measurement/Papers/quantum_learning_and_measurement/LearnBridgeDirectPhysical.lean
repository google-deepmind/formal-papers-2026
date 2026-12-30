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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectGaussian
public import Papers.quantum_learning_and_measurement.LearnBridgeDirectAdaptive
public import Papers.quantum_learning_and_measurement.LearnBridgeRevealRelative
public import Papers.quantum_learning_and_measurement.LearnBridgeLineMenus
public import Papers.quantum_learning_and_measurement.LearnBridgeLineDerivative

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every constant-line experiment factors through a direct field observation
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct

open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

open Lines QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {G : ℝ}
  [Fintype X] (D : Setting H G) (A : Readout H F X)

open scoped Classical in
/-- `scalar` is given by `√(v:ℝ) * g.1`. -/
def scalar (v : ℝ≥0) (g : Seed) : ℝ := √(v:ℝ) * g.1

open scoped Classical in
theorem scalar_map (v : ℝ≥0) : seeds.map (scalar v) = field v := by
  change seeds.map ((fun x => √(v:ℝ) * x) ∘ Prod.fst) = _
  rw [← Measure.map_map (by fun_prop) measurable_fst,seeds,Measure.map_fst_prod,
    measure_univ,one_smul,normal,gaussianReal_map_const_mul,mul_zero,mul_one]
  have he : (⟨(√(v:ℝ))^2,sq_nonneg _⟩ : ℝ≥0) = v :=
    NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  exact congrArg (gaussianReal 0) he

open scoped Classical in
/-- `prepared` is given by `D.out (1,0) 0 x 1`. -/
def prepared (x : ℝ) := D.out (1,0) 0 x 1

open scoped Classical in
theorem realized (v : ℝ≥0) (g : Seed) :
    D.out g 0 (√(v:ℝ)) 1 = prepared D (scalar v g) := by
  have he : pulse (D.drive g 0) (√(v:ℝ)) = pulse (D.drive (1,0) 0) (scalar v g) := by
    funext t
    simp [pulse,Setting.drive,waveAt_eq,scalar,smul_smul]
  rw [prepared,Setting.out,Setting.out,sol,sol,he]

open scoped Classical in
/-- `conditional` in every constant-line experiment factors through a direct field observation. -/
def conditional (x : ℝ) : Law X where
  p y := ‖A.test y (prepared D x)‖^2
  pos _ := sq_nonneg _
  total := by rw [A.total,prepared,D.out_unit _ _ _ zero_le_one,one_pow]

open scoped Classical in
theorem conditional_meas (y : X) :
    Measurable (fun x => (conditional D A x).p y) := by
  have h : Continuous (prepared D) := continuous_iff_continuousAt.mpr
    (fun x => (D.has_velocity (1,0) 0 x).continuousAt)
  exact (((A.test y).continuous.comp h).norm.pow 2).measurable

variable [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- `response` in every constant-line experiment factors through a direct field observation. -/
def response : Kernel ℝ X where
  toFun x := record (conditional D A x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [record_apply _ hs,Law.avg]
    refine Measurable.ennreal_ofReal (Finset.measurable_fun_sum _ fun y _ => ?_)
    exact (conditional_meas D A y).mul_const _

open scoped Classical in
instance : IsMarkovKernel (response D A) where
  isProbabilityMeasure _ := show IsProbabilityMeasure (record _) from inferInstance

open scoped Classical in
theorem factor (v : ℝ≥0) : record (records D A (0,v)) = (field v).bind (response D A) := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.bind_apply (measurableSet_singleton _) (response D A).measurable.aemeasurable,
    ← scalar_map v,lintegral_map (f := fun x => response D A x {y})
      ((Measure.measurable_coe (measurableSet_singleton y)).comp (response D A).measurable)
      (show Measurable (scalar v) by unfold scalar;fun_prop),point]
  change ENNReal.ofReal (∫ g, ‖A.test y (D.out g 0 (√(v:ℝ)) 1)‖^2 ∂seeds) =
    ∫⁻ g, record (conditional D A (scalar v g)) {y} ∂seeds
  rw [ofReal_integral_eq_lintegral_ofReal (A.branch_sq (D.prepared 0 _) y)
    (Eventually.of_forall fun _ => sq_nonneg _)]
  exact lintegral_congr fun g => by rw [point,realized];rfl


end Direct
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
