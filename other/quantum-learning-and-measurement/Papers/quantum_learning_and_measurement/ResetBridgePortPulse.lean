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

public import Papers.quantum_learning_and_measurement.ResetBridgePortTracksBlock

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

/-- `pulse` is given by `(atom i i ⊗ₖ (1-B)) + conj u • chord i j U + (u • (chord i j U)ᴴ + (atom
j j ⊗ₖ B))`. -/
def pulse (i j : O) (B U : Mat n) (u : ℂ) :=
  (atom i i ⊗ₖ (1-B)) + conj u • chord i j U +
    (u • (chord i j U)ᴴ + (atom j j ⊗ₖ B))

omit [Nonempty n] in
omit [Fintype O] in
theorem Tracks.pulse_psd [Finite O] (h : Tracks A B U) (i j : O) (hu : u * conj u = 1) :
    (pulse i j B U u).PosSemidef := by
  let _ := Fintype.ofFinite O
  have hh := posSemidef_self_mul_conjTranspose ((atom i i ⊗ₖ (1-B)) + u • (atom j i ⊗ₖ U))
  rw [conjTranspose_add,conjTranspose_kronecker,atom_star,conjTranspose_sub,
    conjTranspose_one,h.right.isHermitian.eq,conjTranspose_smul, Complex.star_def,
    conjTranspose_kronecker,atom_star,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hu,one_smul,
    ← mul_kronecker_mul,atom_mul,h.complement,
    ← mul_kronecker_mul,atom_mul,h.spare_star,
    ← mul_kronecker_mul,atom_mul,h.spare,
    ← mul_kronecker_mul,atom_mul,h.target] at hh
  rw [pulse,chord_star]
  exact hh

omit [Nonempty n] [DecidableEq n] [Fintype n] [DecidableEq O] in
lemma fold_add (A B : Mat (O × n)) : traceOut (A+B) = traceOut A + traceOut B := by
  ext
  simp [traceOut,Finset.sum_add_distrib]

omit [Nonempty n] [Fintype n] in
theorem pulse_fold (h : i ≠ j) (B U : Mat n) (u : ℂ) :
    traceOut (pulse i j B U u) = 1 := by
  rw [pulse,chord_star,chord,fold_add,fold_add,fold_add,traceOut_smul,traceOut_smul,
    atom_input,atom_input,fold_kronecker,fold_kronecker,atom_trace_zero h,atom_trace_zero h.symm]
  simp

omit [Nonempty n] in
theorem Tracks.pulse_read (h : Tracks A B U) (d : i ≠ j) (u : ℂ) :
    (pulse i j B U u * chord i j U).trace = u * B.trace := by
  rw [pulse,chord_star,chord,Matrix.add_mul,Matrix.add_mul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.smul_mul,← mul_kronecker_mul,atom_mul,
    ← mul_kronecker_mul,atom_zero _ _ _ _ d.symm,zero_kronecker,
    ← mul_kronecker_mul,atom_mul,h.target,
    ← mul_kronecker_mul,atom_zero _ _ _ _ d.symm,zero_kronecker,smul_zero,
    add_zero,add_zero,trace_add,trace_smul,trace_kronecker,trace_kronecker,
    atom_trace_zero d,atom_trace,zero_mul,one_mul,zero_add,smul_eq_mul]

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
