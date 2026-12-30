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

public import Papers.quantum_learning_and_measurement.PaperAuditProcessCompletion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A process dominating every permitted payoff
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Papers.quantum_learning_and_measurement.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

/-- Any upper bound on guessing probability has a deterministic witness. -/
theorem dual [Nonempty D] [Nonempty L] (hv : traceless V) {A : L → Mat D} {c : ℝ}
    (ha : ∀ i, (A i).PosSemidef) (hc : c ∈ upperBounds (values V A)) (hc' : 0 < c) :
    ∃ Y, proc V Y ∧ ∀ i, (c • Y - A i).PosSemidef := by
  classical
  obtain ⟨B,hb,he,ht⟩ := completion hv ha hc
  refine ⟨c⁻¹ • B, GateTetra.deterministic_of_tests hv
    (hb.smul (inv_pos.mpr hc').le) ?_, ?_⟩
  · intro T hT
    rw [rp_comm, rp_smul, rp_comm, ht T hT, inv_mul_cancel₀ hc'.ne']
  · intro i
    rw [smul_smul, mul_inv_cancel₀ hc'.ne', one_smul]
    exact he i

/-- With traceless perturbations the uniformly mixed effect is a tester. -/
theorem reference [Nonempty D] (hv : traceless V) :
    tester V ((Fintype.card D : ℝ)⁻¹ • 1) := by
  have h : 0 < (Fintype.card D : ℝ) := by positivity
  apply (tester_iff (PosSemidef.one.smul (inv_pos.mpr h).le)).mpr
  intro P hp
  rw [rp_smul, rp_one, proc.trace_re hv hp, inv_mul_cancel₀ h.ne']

end QuantumLearning.ProcessReading
end

end Papers.quantum_learning_and_measurement
