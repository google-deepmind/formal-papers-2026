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

public import Papers.quantum_learning_and_measurement.OrderTraceOut

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalization for arbitrary, independently chosen input channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



open QuantumLearning.CombFactor

theorem first_trace {G : Mat DoublePin} (h : TP G) (v : PairIx → ℂ) :
    (∑ i : DoublePin, ∑ j : DoublePin,
      ((if i.1 = j.1 then 1 else 0) * (conj (v i.2) * v j.2)) * G j i) =
      ∑ i, conj (v i)*v i := by
  simp only [Fintype.sum_prod_type,ite_mul,zero_mul,one_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  unfold TP at h
  simp only [← Finset.mul_sum,h,mul_ite,mul_zero,mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem whole_normal (v : PairIx → ℂ) {U : Matrix Lab PairIx ℂ} (h : Isometric U)
    {X Y Z : Device} (hx : TP X) (hy : TP Y) (hz : TP Z) :
    ((whole v U)ᴴ * whole v U * tensor3 X Y Z).trace = ∑ i, conj (v i)*v i := by
  rw [← first_trace (tp_compose hx hy), Matrix.trace, expandPins]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m (A : Mat Triple) (j k : Triple) : (A * tensor3 X Y Z) j k =
      ∑ l, A j l * tensor3 X Y Z l k := Matrix.mul_apply
  simp only [Matrix.diag_apply,m,expandPins,whole_gram,triple_components]
  have e (f : Bit → Bit → DoublePin → ℂ) :
      (∑ b, ∑ a, ∑ j, f b a j) = ∑ j, ∑ b, ∑ a, f b a j := by
    simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Bit)) (t:=Finset.univ (α:=DoublePin))]
  rw [e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [last_trace hz (beforeTrace v U i j) (tensor2 X Y j i),erase_iso v h]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
