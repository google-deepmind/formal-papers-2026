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

public import Papers.quantum_learning_and_measurement.CombFactorGram
public import Papers.quantum_learning_and_measurement.CombFactorSquare

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Semidefinite constraints for arbitrary adaptive tester normalizations

Every feasible positive matrix at a tester turn can be realized with
a pure tester whose register has the history dimension. An equal-Gram
extension implements the chosen matrix without a full-rank assumption.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

/-- `Feasible` in semidefinite constraints for arbitrary adaptive tester normalizations. -/
def Feasible : (P : List Port) → Sq P ℂ → Prop
  | [], F => F = 1
  | p :: P, F =>
      ∃ K : Matrix (p.input × history P) (p.input × history P) ℂ,
        K.PosSemidef ∧ F = carry p.output K ∧ Feasible P (traceOut K)

theorem Tester.feasible (t : Tester P G) : Feasible P t.F := by
  induction t with
  | start => simp [Feasible, F, wires]
  | add p E old T ht ih =>
    let Y := regroup (T * old.wires)
    refine ⟨Yᴴ * Y,Matrix.posSemidef_conjTranspose_mul_self _,?_,?_⟩
    · rw [Tester.F, wires, carry_adjoint, carry_mul]
    · rw [← ungroup_gram, show ungroup Y = _ from ungroup_regroup (T * old.wires),
        conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, ht, Matrix.one_mul]
      exact ih

theorem feasible_tester {F : Sq P ℂ} (ha : inputDim P ≠ 0) (h : Feasible P F) :
    ∃ t : Tester P (history P), t.F = F := by
  induction P with
  | nil =>
    rw [Feasible] at h
    exact ⟨Tester.start, by simp [Tester.F,Tester.wires,h]⟩
  | cons p P ih =>
    obtain ⟨K,hk,rfl,hp⟩ := h
    have hd : inputDim (p :: P) = Fintype.card p.input * inputDim P := rfl
    rw [hd] at ha
    obtain ⟨hi,hP⟩ := mul_ne_zero_iff.mp ha
    obtain ⟨old,ho⟩ := ih hP hp
    obtain ⟨C,hC⟩ := constant_square hk
    let B := bell p.input (history P)
    have hb : Isometric B := bell_isometric _ _ hi
    have he : (B * old.wires)ᴴ * (B * old.wires) = (ungroup Cᴴ)ᴴ * ungroup Cᴴ := by
      rw [ungroup_gram, conjTranspose_conjTranspose, hC, conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Bᴴ, hb, Matrix.one_mul]
      exact ho
    obtain ⟨U,hu,he'⟩ := equal_gram_extension _ _ he
    refine ⟨Tester.add p (pairReg p.input (history P)) old (U * B) (hu.compose hb),?_⟩
    rw [Tester.F, Tester.wires, Matrix.mul_assoc, he', regroup_ungroup,
      carry_adjoint, carry_mul, conjTranspose_conjTranspose, hC]

theorem tester_iff_feasible (ha : inputDim P ≠ 0) {F : Sq P ℂ} :
    F ∈ testers P ↔ Feasible P F := by
  constructor
  · rintro ⟨G,t,rfl⟩
    exact t.feasible
  · intro h
    obtain ⟨t,rfl⟩ := feasible_tester ha h
    exact t.mem

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
