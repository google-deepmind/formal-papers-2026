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

public import Papers.quantum_learning_and_measurement.GateTetraTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalization for every pair of independent channels
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

lemma w_expansion :
    W = (Z:ℂ)⁻¹ • ((V:ℂ) • ((3:ℂ) •
    (lift (ofInt N) + flip (lift (ofInt N))) + 1) + (R:ℂ) • (1:Mat Space)) := by
  ext i j
  simp only [W,of_apply,w,h,extend,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply,flip,submatrix_apply,
    Equiv.prodComm_apply,lift,ofInt,Prod.fst_swap,Prod.snd_swap,apply_ite (Int.cast (R:=ℂ)),
    Int.cast_one,Int.cast_zero,div_eq_mul_inv]
  split_ifs <;> ring

theorem normalized_W {X Y : Mat Port} (hx : Channel X) (hy : Channel Y) :
    (W * (X ⊗ₖ Y)).trace = 1 := by
  rw [w_expansion]
  simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,
    trace_add,flip_trace,test_trace hx hy,test_trace hy hx,trace_kronecker,
    trace_channel hx, trace_channel hy]
  norm_num [V,R,Z]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
