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

public import Papers.quantum_learning_and_measurement.GateTetraReaderPanel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Absorbing smaller substitution probabilities into the replacement channels
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
open QuantumLearning.Reset.Ports

variable {n : ℕ}

/-- If the fault probability is f, retain a fraction 1-f/f₀ of the ideal
gate inside the substitute channel for fault probability f₀. -/
def diluted (E : Label → Mat Port) (f : Label → ℝ) :=
  fun j => mixed j (E j) (1 - f j / 0.000005)

/-- `atRate` is given by `fun j => mixed j (E j) (1-f j)`. -/
def atRate (E : Label → Mat Port) (f : Label → ℝ) :=
  fun j => mixed j (E j) (1-f j)

theorem diluted_valid (E : Label → Mat Port) (hE : ∀ j, Channel (E j))
    (f : Label → ℝ) (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 0.000005) :
    (∀ j, Channel (diluted E f j)) ∧
      atRate E f = damaged (diluted E f) 0.999995 := by
  constructor
  · intro j
    obtain ⟨hl,hu⟩ := hf j
    exact mixed_valid j (hE j)
      (sub_nonneg.mpr ((div_le_one (by norm_num : (0:ℝ) < 0.000005)).mpr hu))
      (sub_le_self _ (div_nonneg hl (by norm_num)))
  funext j
  simp only [atRate,damaged,diluted,mixed,smul_add,smul_smul,← add_assoc,← add_smul]
  congr 2 <;> ring

/-- Both call numbers and all four labels may have different fault rates. -/
theorem smaller_faults (A B : Label → Mat Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 0.000005) :
    channelFault (fun j => atRate A f j ⊗ₖ atRate B g j) (0.999995*0.999995) := by
  obtain ⟨ha,ea⟩ := diluted_valid A hA f hf
  obtain ⟨hb,eb⟩ := diluted_valid B hB g hg
  rw [ea,eb]
  exact independent_faults _ _ ha hb (by norm_num) (by norm_num)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
