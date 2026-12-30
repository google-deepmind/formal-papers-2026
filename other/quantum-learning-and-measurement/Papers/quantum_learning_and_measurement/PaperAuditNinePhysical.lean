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

public import Papers.quantum_learning_and_measurement.PaperAuditNineChoice
public import Papers.quantum_learning_and_measurement.PaperAuditQChoice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The one-ninth bound with the actual between-call memory interface
-/

noncomputable section
open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

namespace QuantumLearning.RepeatedReadout
open CombFactor WordBinary WordFamily WordSelection

variable {ι Ω : Type} [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    {P : ι → List Port} {D : ∀ i, Sq (P i) ℂ} {f : ℝ → ∀ i, Sq (P i) ℂ} {l t u : ℝ}
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (portSpace (P i)) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)

include ha ho ht hp hf

theorem fixed_ninth (slots : Ω → Finset ι) :
    let S := spaces P
    ∃ (w : Ω) (J : ℝ),
      benchmark slots S (f t) D = WordFamily.score S (f t) D (slots w) ∧
      Frozen (fun i : slots w => P i) (fun x => onWord (slots w) (f x)) l t u J ∧
      J ∈ values slots S f t ∧ benchmark slots S (f t) D ≤ J ∧
      J ≤ optimum slots S f t ∧ optimum slots S f t / 9 ≤ J := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨w,d,hw,hj⟩ := Nine.fixed_choice_nine (S := spaces P) (f := f) (fun i =>
      portSpace_traceless _)
    ht hp hf slots
  exact ⟨w,d.earned,hw,design_frozen ha ho ht hp d,hj⟩

end QuantumLearning.RepeatedReadout
end

end Papers.quantum_learning_and_measurement
