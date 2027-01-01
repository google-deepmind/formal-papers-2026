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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredFinite
public import Papers.quantum_learning_and_measurement.StopBridgeNuisance

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
open WordFamily StopHull StopTail
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq α] {T : Layout E}
/-- `experiments` is given by `fun _ _ P => Measured T P`. -/
def experiments (T : Layout E) : Procedures E := fun _ _ P => Measured T P

theorem experiments_eq (T : Layout E) : experiments T = T.all :=
  funext fun _ => funext fun _ => funext fun _ => propext measured_iff

theorem upper (h : Measured T P) (v : E) :
    Smooth (observe v P) ∧ (∀ t, ∑ i, observe v P i t = 1) ∧
      StopFilter.information (observe v P) ≤ T.value v :=
  (measured_iff.mp h).upper v

variable [FiniteDimensional ℝ E]

theorem optimal (T : Layout E) (v : E) :
    IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Measured T P ∧ StopFilter.information (observe v P) = z} (T.value v) := by
  simpa only [measured_iff] using T.optimal v

theorem precision (T : Layout E) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → T.value v ≤ T.value w) ∧
      ((T.value v = 0 ∧ risks (experiments T) g = ∅) ∨
       (0 < T.value v ∧ IsLeast (risks (experiments T) g) (1 / T.value v) ∧
         1 / T.value v ∈ risks (Draw T.simple) g)) := by
  rw [experiments_eq]
  exact T.precision g hg

end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
