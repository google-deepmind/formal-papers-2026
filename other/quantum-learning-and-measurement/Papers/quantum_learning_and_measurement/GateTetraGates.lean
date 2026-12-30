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

public import Papers.quantum_learning_and_measurement.WordSpectralFamilyRoot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Four rotations and their common scalar mean
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
/-- Abbreviation for `Fin 3`. -/
abbrev D := Fin 3
/-- Abbreviation for `Fin 4`. -/
abbrev Label := Fin 4
/-- Abbreviation for `D × D`. -/
abbrev Port := D × D
/-- Abbreviation for `Port × D`. -/
abbrev Core := Port × D
/-- Abbreviation for `Port × Port`. -/
abbrev Space := Port × Port

/-- `signs` is given by `!![1,1,1; 1,-1,-1; -1,1,-1; -1,-1,1]`. -/
def signs : Matrix Label D ℤ :=
  !![1,1,1; 1,-1,-1; -1,1,-1; -1,-1,1]

/-- `base` is given by `!![425,-136,200;200,425,-136;-136,200,425]`. -/
def base : Matrix D D ℤ :=
  !![425,-136,200;200,425,-136;-136,200,425]

/-- `raw` is given by `signs g i * signs g j * base i j`. -/
def raw (g : Label) (i j : D) : ℤ := signs g i * signs g j * base i j

/-- `gate` is given by `Matrix.of fun i j => (raw g i j : ℂ)/489`. -/
def gate (g : Label) : Mat D := Matrix.of fun i j => (raw g i j : ℂ)/489

/-- `a` is given by `425/489`. -/
def a : ℝ := 425/489
/-- `b` is given by `2*a^2-1`. -/
def b : ℝ := 2*a^2-1

lemma gate_valid (g : Label) : (gate g)ᴴ * gate g = 1 := by
  have hh : ∀ g : Label, ∀ i j : D, raw g 0 i * raw g 0 j + raw g 1 i * raw g 1 j +
      raw g 2 i * raw g 2 j = if i = j then 489^2 else 0 := by decide +kernel
  ext i j
  have hk := congrArg (fun z : ℤ => (z:ℂ)) (hh g i j)
  simp only [Matrix.mul_apply,Fin.sum_univ_three,gate,Matrix.of_apply,conjTranspose_apply,
    Complex.star_def,map_div₀,map_intCast,map_ofNat,Matrix.one_apply]
  split at hk <;> rename_i h
  · rw [ite_eq_left h]
    push_cast at hk
    linear_combination hk / 489^2
  rw [ite_eq_right h]
  push_cast at hk
  linear_combination hk / 489^2

lemma gate_mean : ∑ g, gate g = ((4*a:ℝ):ℂ) • (1 : Mat D) := by
  have hh : ∀ i j : D, raw 0 i j + raw 1 i j + raw 2 i j + raw 3 i j =
      if i = j then 4*425 else 0 := by decide +kernel
  ext i j
  simp only [Matrix.sum_apply,Fin.sum_univ_four,gate,Matrix.of_apply,← add_div,
    ← Int.cast_add,hh,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  split <;> norm_num [a]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
