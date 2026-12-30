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

public import Papers.quantum_learning_and_measurement.CertFiniteDesign
public import Papers.quantum_learning_and_measurement.CertFiniteConfidence
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Flat orthogonal columns in every dimension
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

open ZMod (stdAddChar)
theorem characters {n : ℕ} [NeZero n] (a b : ZMod n) :
    ∑ i : ZMod n, conj (stdAddChar (a*i)) * stdAddChar (b*i) =
      if a=b then (n:ℂ) else 0 := by
  simp only [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,← neg_mul,← add_mul]
  split_ifs with h
  · subst b
    simp [AddChar.map_zero_eq_one,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n
      (show -a+b ≠ 0 from fun g => h (neg_add_eq_zero.mp g)))

omit [DecidableEq D] in
theorem flat_columns [Nonempty D] (h : Fintype.card T ≤ Fintype.card D) :
    ∃ F : Matrix D T ℂ, (∀ i j, ‖F i j‖ = 1) ∧ Fᴴ * F = (dim D : ℂ) • 1 := by
  let : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩
  let e : D ≃ ZMod (Fintype.card D) := Fintype.equivOfCardEq (ZMod.card _).symm
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨Matrix.of (fun i k => stdAddChar (e (j k) * e i)),fun i k => Circle.norm_coe _,?_⟩
  ext a b : 1
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  refine (Fintype.sum_equiv e _ (fun i => conj (stdAddChar (e (j a)*i)) *
    stdAddChar (e (j b)*i)) fun _ => rfl).trans ?_
  simp only [characters,e.injective.eq_iff,j.injective.eq_iff]
  split_ifs <;> simp [dim]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
