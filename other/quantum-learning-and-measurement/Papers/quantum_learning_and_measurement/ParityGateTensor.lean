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

public import Papers.quantum_learning_and_measurement.ParityGateSandwich
public import Papers.quantum_learning_and_measurement.ParityGateSelection
public import Papers.quantum_learning_and_measurement.ParityGatePrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Tensoring the signed inequality through its positive components
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

variable {n : ℕ}

/-- `bitSign` is given by `if k then -1 else 1`. -/
def bitSign (k : Bool) : ℝ := if k then -1 else 1
lemma abs_bit (k : Bool) : |bitSign k| = 1 := by cases k <;> norm_num [bitSign]

/-- `part` is given by `(1/2:ℂ) • (if k then upper-contrast else upper+contrast)`. -/
def part (k : Bool) : Mat Space :=
  (1/2:ℂ) • (if k then upper-contrast else upper+contrast)

lemma part_pos (k : Bool) : (part k).PosSemidef := by
  cases k
  · exact upper_plus.smul (by simp : (0:ℂ) ≤ 1/2)
  exact upper_minus.smul (by simp : (0:ℂ) ≤ 1/2)

lemma parts : ∑ k, part k = upper := by
  simp only [Fintype.sum_bool,part,ite_true,ite_false,Bool.false_eq_true]
  module

lemma contrast_parts : ∑ k, bitSign k • part k = contrast := by
  simp only [Fintype.sum_bool,part,bitSign,ite_true,ite_false,Bool.false_eq_true,
    neg_smul,one_smul]
  module

lemma sum_rp {J R : Type} [Fintype J] [Fintype R] (T : Mat J) (A : R → Mat J) :
    rp T (∑ r, A r) = ∑ r, rp T (A r) := by
  simp only [rp,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]

lemma tensor_sum {R : Type} [Fintype R] (A : Fin n → R → Mat Space) :
    Stream.tensor (fun i => ∑ j, A i j) =
      ∑ k : Fin n → R, Stream.tensor (fun i => A i (k i)) := by
  ext x y
  simp only [Matrix.sum_apply,Stream.tensor_apply]
  exact Fintype.prod_sum (κ:=fun _ : Fin n => R) (fun i j => A i j (x i) (y i))

lemma tensor_score {R : Type} [Fintype R] (A : Fin n → R → Mat Space)
    (w : Fin n → R → ℝ) (T : Mat (ListSpace n)) :
    rp T (Stream.tensor fun i => ∑ j, w i j • A i j) =
      ∑ k : Fin n → R, (∏ i, w i (k i))*rp T (Stream.tensor fun i => A i (k i)) := by
  rw [tensor_sum (fun i j => w i j • A i j),sum_rp]
  apply Finset.sum_congr rfl
  intro k _
  rw [Stream.tensor_smul (fun i => w i (k i)) (fun i => A i (k i)),rp_smul]

theorem tensor_sandwich {T : Mat (ListSpace n)} (h : T.PosSemidef) :
    |rp T (Stream.tensor (fun _ : Fin n => contrast))| ≤
      rp T (Stream.tensor (fun _ : Fin n => upper)) := by
  have e := tensor_score (n:=n) (fun _ => part) (fun _ => bitSign) T
  simp only [contrast_parts] at e
  rw [e,← parts,tensor_sum (fun _ : Fin n => part),sum_rp]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  have hp : (Stream.tensor (fun i => part (k i))).PosSemidef :=
    Stream.tensor_psd (fun i => part_pos (k i))
  simp only [abs_mul,Finset.abs_prod,abs_bit,Finset.prod_const_one,one_mul,
    abs_of_nonneg (rp_nonneg h hp),le_refl]

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
