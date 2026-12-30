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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpectralTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recovering every spectral matrix entry from the square-root vectors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

open Control.Readout Control.Feedback
open Control.Probe (Op)
variable {B : Op (Fiber ι)} {A : Set ℝ}

/-- `matrixCoefficient` is given by `(innerSL ℂ (EuclideanSpace.basisFun ι ℂ i)).comp
(ContinuousLinearMap.apply ℂ (Fiber ι) (EuclideanSpace.basisFun ι ℂ j))`. -/
def matrixCoefficient (i j : ι) : Op (Fiber ι) →L[ℂ] ℂ :=
  (innerSL ℂ (EuclideanSpace.basisFun ι ℂ i)).comp
    (ContinuousLinearMap.apply ℂ (Fiber ι) (EuclideanSpace.basisFun ι ℂ j))

namespace MatrixLaw

variable (P : MatrixLaw ι M)

theorem density_exists :
    ∃ D : ℝ → Op (Fiber ι), Integrable D P.ν ∧ StronglyMeasurable D ∧
      (∀ w, 0 ≤ D w) ∧ ∀ A, MeasurableSet A → (∫ w in A, D w ∂P.ν) = P.μ A :=
  measurable_positive P.μ P.absolutely P.positive

/-- `density` is given by `P.density_exists.choose`. -/
def density := P.density_exists.choose

theorem density_int : Integrable P.density P.ν := P.density_exists.choose_spec.1

theorem density_strong : StronglyMeasurable P.density := P.density_exists.choose_spec.2.1

theorem density_pos (w : ℝ) : 0 ≤ P.density w := P.density_exists.choose_spec.2.2.1 w

theorem density_integral (hA : MeasurableSet A) :
    (∫ w in A, P.density w ∂P.ν) = P.μ A := P.density_exists.choose_spec.2.2.2 _ hA

theorem density_trace : ∀ᵐ w ∂P.ν, trace ι (P.density w) = 1 := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ (fun _ => (1:ℝ))
    ((trace ι).integrable_comp P.density_int) (integrable_const _) ?_
  intro A hA _
  rw [(trace ι).integral_comp_comm P.density_int.integrableOn,
    P.density_integral hA,setIntegral_const,smul_eq_mul,mul_one,P.ν_real hA]

/-- `spectrum` in recovering every spectral matrix entry from the square-root vectors. -/
def spectrum : Spectrum ι M where
  ν := P.ν
  finite := P.finite
  mass := (P.ν_real MeasurableSet.univ).trans_le P.budget
  vector i w := CFC.sqrt (P.density w) (EuclideanSpace.basisFun ι ℂ i)
  strong i := (ContinuousLinearMap.apply ℂ (Fiber ι)
    (EuclideanSpace.basisFun ι ℂ i)).continuous.comp_stronglyMeasurable
      (sqrt_strong P.density_strong P.density_pos)
  normalized := P.density_trace.mono fun w hw => (trace_sqrt (P.density_pos w)).symm.trans hw

theorem spectrum_coeff (i j : ι) (w : ℝ) :
    P.spectrum.entry i j w = matrixCoefficient i j (P.density w) := by
  let e := EuclideanSpace.basisFun ι ℂ
  change inner ℂ (CFC.sqrt (P.density w) (e i)) (CFC.sqrt (P.density w) (e j)) = _
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change matrixCoefficient i j (effect (CFC.sqrt (P.density w))) = _
  rw [sqrt_effect (P.density_pos w)]

theorem spectrum_recovers (i j : ι) (hA : MeasurableSet A) :
    (∫ w in A, P.spectrum.entry i j w ∂P.spectrum.ν) = matrixCoefficient i j (P.μ A) := by
  simp_rw [P.spectrum_coeff]
  change (∫ w in A, matrixCoefficient i j (P.density w) ∂P.ν) = _
  rw [(matrixCoefficient i j).integral_comp_comm P.density_int.integrableOn,
    P.density_integral hA]


end MatrixLaw
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
