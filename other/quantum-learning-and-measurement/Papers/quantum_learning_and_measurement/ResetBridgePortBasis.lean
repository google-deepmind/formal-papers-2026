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

public import Papers.quantum_learning_and_measurement.ResetBridgePortOpposite

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

/-- `atom` is given by `Matrix.single i j 1`. -/
def atom (i j : O) : Mat O := Matrix.single i j 1

omit [Fintype O] in
lemma atom_star (i j : O) : (atom i j)ᴴ = atom j i := by
  rw [atom,atom,conjTranspose_single,star_one]

lemma atom_mul (i j k : O) : atom i j * atom j k = atom i k := by
  rw [atom,atom,atom,single_mul_single_same,mul_one]

lemma atom_zero (i j k l : O) (h : j ≠ k) : atom i j * atom k l = 0 :=
  single_mul_single_of_ne _ _ _ _ h _

lemma atom_trace (i : O) : (atom i i).trace = 1 := by
  simp [atom,Matrix.trace]

lemma atom_trace_zero (h : i ≠ j) : (atom i j).trace = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  simp only [diag_apply,atom,single_apply]
  exact ite_eq_right fun hx => h (hx.1.trans hx.2.symm)

omit [Fintype O] in
lemma atom_psd [Finite O] (i : O) : (atom i i).PosSemidef := by
  let _ := Fintype.ofFinite O
  simpa only [atom_star,atom_mul] using posSemidef_self_mul_conjTranspose (atom i i)

omit [Fintype O] in
lemma atom_complement [Finite O] (i : O) : (1-atom i i).PosSemidef := by
  let _ := Fintype.ofFinite O
  have h := posSemidef_self_mul_conjTranspose (1-atom i i)
  rwa [conjTranspose_sub,conjTranspose_one,atom_star,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.one_mul,atom_mul,sub_self,sub_zero] at h

omit [Fintype O] in
lemma atom_le_one [Finite O] (i : O) : atom i i ≤ 1 := by
  let _ := Fintype.ofFinite O
  exact Matrix.le_iff.mpr (atom_complement i)

omit [Fintype n] [Nonempty n] [DecidableEq n] [DecidableEq O] in
lemma fold_kronecker (E : Mat O) (H : Mat n) : traceOut (E ⊗ₖ H) = E.trace • H := by
  ext x y
  simp [traceOut,trace,Finset.sum_mul]

omit [Fintype n] [Nonempty n] [DecidableEq n] [Fintype O] in
lemma carry_zero (O : Type) [DecidableEq O] : carry O (0 : Mat n) = 0 :=
  Matrix.kronecker_zero _

omit [Fintype n] [Nonempty n] [DecidableEq n] in
lemma atom_input (x : O) (H : Mat n) : traceOut (atom x x ⊗ₖ H) = H := by
  rw [fold_kronecker,atom_trace,one_smul]

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
