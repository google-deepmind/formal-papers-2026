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

public import Papers.quantum_learning_and_measurement.OrderForward

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Product normalization on the first pair and the intervening isometry
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



open QuantumLearning.CombFactor
theorem tp_compose {X Y : Device} (hx : TP X) (hy : TP Y) :
    TP (tensor2 X Y) := by
  intro i j
  have h : (∑ a, tensor2 X Y (a,i) (a,j)) =
      (∑ a, X (a,topBit i) (a,topBit j)) * (∑ b, Y (b,botBit i) (b,botBit j)) := by
    simp only [Fin.sum_univ_four,Fin.sum_univ_two,tensor2,Matrix.of_apply,ports,topBit,botBit,
      place,high,mid,Matrix.cons_val]
    ring
  rw [h,hx,hy]
  fin_cases i <;> fin_cases j <;> simp [topBit,botBit,place,high,mid]

theorem erase_iso (v : PairIx → ℂ) {U : Matrix Lab PairIx ℂ} (h : Isometric U)
    (i j : DoublePin) :
    ∑ b, beforeTrace v U i j b b =
      (if i.1 = j.1 then 1 else 0) * (conj (v i.2) * v j.2) := by
  have t : (Uᴴ * U) i.1 j.1 = if i.1 = j.1 then 1 else 0 := by
    rw [show Uᴴ * U = 1 from h, Matrix.one_apply]
  rw [← t, Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [front,conjTranspose_apply,Complex.star_def,map_mul]
  ring

theorem last_trace {Z : Device} (h : TP Z) (B : Bit → Bit → ℂ) (x : ℂ) :
    (∑ b, ∑ a, ∑ d, ∑ c, (if a = c then B b d else 0) * (x * Z (c,d) (a,b))) =
      (∑ b, B b b) * x := by
  simp only [ite_mul,zero_mul, Finset.sum_ite_eq,Finset.mem_univ,ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  unfold TP at h
  simp only [← Finset.mul_sum,h,mul_ite,mul_zero,mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
