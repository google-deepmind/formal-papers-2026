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

public import Papers.quantum_learning_and_measurement.PaperAuditJointResponse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every directional choice supports a whole vector of responses
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision
variable {ι E : Type} {n : ι → Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {S : Stream.Spaces n} {f : E → ∀ i, Mat (n i)} {D : ∀ i, E →L[ℝ] Mat (n i)}

variable [Fintype ι] [DecidableEq ι] {Y : Type} [Fintype Y]
  {H : Y → Mat (∀ i, n i)}

theorem response_bound {B : Procedures E} (R : StopBridge.Reference E Y)
    (hb : B Y R.Q) (v : E) :
    ∃ z ∈ attainable B, √(StopFilter.information (observe v R.Q)) ≤ z v := by
  refine ⟨R.gradient (R.normalized v), ⟨Y,_,R.Q,R.normalized v,hb,R.law,
    R.moments (R.normalized_mem v)⟩,?_⟩
  rw [R.info_eq,R.supported]

variable [FiniteDimensional ℝ E]

theorem supports_law {B : Procedures E}
    (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    (hh : ∀ y, (H y).PosSemidef) (ht : Stream.normalized S (∑ y, H y))
    (hb : B Y (fixedLaw H f)) (v : E) :
    ∃ z ∈ attainable B, √(Stream.lawInformation H (fun t : ℝ => f (t • v)) 0) ≤ z v :=
  response_bound (sample hp hf hh ht) hb v

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
