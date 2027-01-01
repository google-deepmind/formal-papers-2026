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

public import Papers.quantum_learning_and_measurement.ReceiverSkyClassical
public import Papers.quantum_learning_and_measurement.ReceiverSkyReduction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fisher information and the ambiguity of any finite observed string
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

lemma both_positive {x : ℝ} (hx : |x| ≤ 1 / 10 ^ 32) (i : Bool) : 0 < prob balanced x i := by
  have he : |Real.sin (2*x)| < 1 := by
    apply lt_of_le_of_lt Real.abs_sin_le_abs
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  cases i
  · rw [(balanced_mass x).2]; linarith [(abs_lt.mp he).2]
  rw [(balanced_mass x).1]; linarith [(abs_lt.mp he).1]

theorem full_support (φ : ℝ) (i : Bool × Bool) : 0 < observed φ i := by
  rcases i with ⟨i,j⟩
  cases i
  · exact mul_pos (by norm_num [fraction] : 0 < 1-fraction) (both_positive (axis_small φ).2 j)
  exact mul_pos (by norm_num [fraction] : 0 < fraction) (both_positive (axis_small φ).1 j)

theorem ordinary_fisher (φ : ℝ) : fisher observed φ = phaseInfo φ := by
  refine tendsto_nhds_unique (ordinary (p:=observed) ?_ (full_support φ)) (record_rate φ)
  rintro ⟨i,j⟩
  cases i <;> cases j <;> simp only [observed,tagged,ite_true,ite_false,Bool.false_eq_true,
    (balanced_mass _).1,(balanced_mass _).2,first,second] <;> fun_prop

theorem finite_support {n : ℕ} (φ : ℝ) (v : Fin n → Bool × Bool) :
    0 < ∏ j, observed φ (v j) := Finset.prod_pos (fun _ _ => full_support _ _)

theorem finite_ambiguity {n : ℕ} (φ : ℝ) (v : Fin n → Bool × Bool) :
    (0 < ∏ j, observed φ (v j)) ∧ (0 < ∏ j, observed (φ+π) (v j)) ∧
    record (φ+π) ≠ record φ :=
  ⟨finite_support _ _,finite_support _ _,signed_distinct _⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
