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

public import Papers.quantum_learning_and_measurement.GateTetraOptimal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Four rotations, perfect general discrimination and the sequential optimum
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

lemma gate_real (g : Label) (i j : D) : (gate g i j).im = 0 := by
  rw [gate,of_apply,Complex.div_im]; simp

lemma rotation (g : Label) : (gate g).det = 1 := by
  have he : ∀ g : Label,
    raw g 0 0 * raw g 1 1 * raw g 2 2 +
    raw g 0 1 * raw g 1 2 * raw g 2 0 +
    raw g 0 2 * raw g 1 0 * raw g 2 1 -
    raw g 0 2 * raw g 1 1 * raw g 2 0 -
    raw g 0 1 * raw g 1 0 * raw g 2 2 -
    raw g 0 0 * raw g 1 2 * raw g 2 1 = 489^3 := by decide +kernel
  have hd := congrArg (fun z : ℤ => (z:ℂ)) (he g)
  push_cast at hd
  rw [det_fin_three]
  simp only [gate,of_apply]
  linear_combination hd / 489^3

/-- `outcomes` is given by `(∑ g, (H g * (choiOp (gate g) ⊗ₖ choiOp (gate g))).trace.re) / 4`. -/
def outcomes (H : Label → Mat Space) : ℝ :=
  (∑ g, (H g * (choiOp (gate g) ⊗ₖ choiOp (gate g))).trace.re) / 4

lemma outcomes_eq (H : Label → Mat Space) : outcomes H = success H := by
  simp only [success,test_form,← gate_prob,outcomes]

/-- `allowed` is given by `{p | ∃ H : Label → Mat Space, (∀ i, (H i).PosSemidef) ∧ Ordered (∑ i, H
i) ∧ p = outcomes H}`. -/
def allowed : Set ℝ := {p | ∃ H : Label → Mat Space, (∀ i, (H i).PosSemidef) ∧
    Ordered (∑ i, H i) ∧ p = outcomes H}

theorem sharp : IsGreatest allowed optimum := by
  refine ⟨⟨strategy wire measure,fun g => (valid_measure g).conjTranspose_mul_mul_same _,?_,?_⟩,?_⟩
  · rw [strategy_total _ _ sum_measure]
    have hw := chain_normal wire 1 zero_le_one _ bell_norm (by
      rw [one_smul,wire,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc stepᴴ,
        step_unitary,Matrix.one_mul,prepare_gram])
    rwa [one_smul] at hw
  · rw [outcomes_eq,attained]
  rintro _ ⟨H,hp,ho,rfl⟩
  rw [outcomes_eq]
  exact success_bound hp ho

theorem separation :
    (∀ g, (gate g)ᴴ * gate g = 1 ∧ (gate g).det = 1 ∧ ∀ i j, (gate g i j).im = 0) ∧
    (∃ H : Label → Mat (Slots 2 D), JointTester H ∧
      ∀ g k, (H g * copies 2 (choiOp (gate k))).trace = if g = k then 1 else 0) ∧
    IsGreatest allowed optimum ∧ 15494/100000000 < 1-optimum ∧ 1-optimum < 15496/100000000 :=
  ⟨fun g => ⟨gate_valid g,rotation g,gate_real g⟩,
    ⟨_,admissible,perfect⟩,sharp,error_bounds⟩

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
