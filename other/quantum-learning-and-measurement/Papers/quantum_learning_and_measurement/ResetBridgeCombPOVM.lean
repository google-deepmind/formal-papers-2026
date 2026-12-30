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

public import Papers.quantum_learning_and_measurement.ResetBridgeCombConverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A POVM on the final private register realizes exactly the one-copy testers
-/

open Matrix Phase Phase.Metrology QuantumLearning.CombFactor
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker ComplexConjugate

noncomputable section
namespace QuantumLearning.Reset.Ports

variable {P : List Port} {p : Port} {X : Sq P ℂ}

open QuantumLearning.Block.Last

variable {n k Ω : Type} [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k] [Fintype Ω]
  {K W : Ω → k × n → Matrix k n ℂ} {L : Mat n}
  {φ : Ω → Mat n →ₗ[ℂ] Mat k}


variable {G : Register} {E : Ω → Mat G}

/-- `readout` is given by `(normalizedWires T)ᴴ * E * normalizedWires T`. -/
def readout (T : Tester P G) (E : Mat G) :=
  (normalizedWires T)ᴴ * E * normalizedWires T

theorem distribution (T : Tester P G) (E : Mat G)
    (ho : outputDim P ≠ 0) (c : Circuit P) (z : ℂ) :
    rp (readout T E) (c.scaled z) = rp E (T.run c z * (T.run c z)ᴴ) := by
  rw [← output_eq T ho,readout,rp,rp,← Matrix.mul_assoc E,trace_mul_cycle E]
  simp only [Matrix.mul_assoc]

theorem tester_output (T : Tester P G) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (he : ∀ y, (E y).PosSemidef) (ht : ∑ y, E y = 1) :
    (∀ y, (readout T (E y)).PosSemidef) ∧
      tester (portSpace P) (∑ y, readout T (E y)) := by
  refine ⟨fun y => (he y).conjTranspose_mul_mul_same _,?_⟩
  unfold readout
  rw [← Matrix.sum_mul,← Matrix.mul_sum,ht,Matrix.mul_one,normalization]
  exact T.portTester ha ho

theorem tester_iff {F : Ω → Sq P ℂ} (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) :
    ((∀ y, (F y).PosSemidef) ∧ tester (portSpace P) (∑ y, F y)) ↔
    ∃ (T : Tester P (history P)) (E : Ω → Sq P ℂ),
      (∀ y, (E y).PosSemidef) ∧ (∑ y, E y = 1) ∧ F = fun y => readout T (E y) := by
  constructor
  · rintro ⟨hf,ht⟩
    have : Nonempty Ω := by
      by_contra! h
      have he := ht.trace
      simp at he
    obtain ⟨T,hT⟩ := filters ha ho ht
    obtain ⟨E,he,hE,heq⟩ := receiver hf hT
    exact ⟨T,E,he,hE,funext fun y => (heq y).symm⟩
  · rintro ⟨T,E,he,hE,rfl⟩
    exact tester_output T ha ho he hE

end QuantumLearning.Reset.Ports

end

end Papers.quantum_learning_and_measurement
