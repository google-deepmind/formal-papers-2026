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

public import Papers.quantum_learning_and_measurement.StopBridgeProgram
public import Papers.quantum_learning_and_measurement.EchoMemoryDifferential
public import Papers.quantum_learning_and_measurement.UnitaryDerivative

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}

open EchoMemory (matrix_entry matrix_from_entries matrix_product matrix_action)

omit [DecidableEq a] [DecidableEq b] in
omit [Fintype a] [Fintype b] in
theorem dagger_diff [Finite a] [Finite b] {X : ℝ → Matrix b a ℂ} {Z : Matrix b a ℂ}
    (h : HasDerivAt X Z 0) : HasDerivAt (fun t => (X t)ᴴ) Zᴴ 0 := by
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite b
  apply matrix_from_entries
  intro i j
  exact (matrix_entry h j i).star

omit [DecidableEq e] [DecidableEq b] in
omit [DecidableEq a] [Fintype b] in
theorem cross_derivative [Finite b] {Y : ℝ → Matrix (b × e) a ℂ} {Z : Matrix (b × e) a ℂ}
    (hd : HasDerivAt Y Z 0) (X : Mat a) :
    HasDerivAt (fun t => cross (Y t) (Y t) X) (cross Z (Y 0) X + cross (Y 0) Z X) 0 := by
  classical
  let _ := Fintype.ofFinite b
  have hh := matrix_product hd (hasDerivAt_const (0:ℝ) X)
  rw [Matrix.mul_zero,add_zero] at hh
  have hg := matrix_action omitEnv (matrix_product hh (dagger_diff hd))
  rw [map_add] at hg
  exact hg

omit [DecidableEq e] [DecidableEq b] in
omit [DecidableEq a] [Fintype b] in
theorem change_derivative [Finite b] {Y : ℝ → Matrix (b × e) a ℂ} {Z : Matrix (b × e) a ℂ}
    (hd : HasDerivAt Y ((m : ℂ) • Z) 0) (X : Mat a) :
    HasDerivAt (fun t => cross (Y t) (Y t) X) (changeMap m Z (Y 0) X) 0 := by
  classical
  let _ := Fintype.ofFinite b
  have hh := cross_derivative hd X
  rw [(cross_coefficient _ _ _).1,(cross_coefficient _ _ _).2,star_natCast] at hh
  rw [changeMap,smul_add]
  exact hh

omit [Fintype h] [DecidableEq h] in
theorem branch_entry (K : Matrix h (Slots m n × a) ℂ) (A : Axis p → Mat n)
    (i : Axis p) (b : Fin m) (u : h) (x : a) :
    (channelBranch K (A none) b * channelEmbed (a:=a) (A i)) u x =
      ∑ z, K u (z,x) * insertColumns A b z i := by
  simp only [Matrix.mul_apply,channelBranch,channelEmbed,Matrix.of_apply,
    Fintype.sum_prod_type,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true]
  simp only [insertColumns,ketColumns,Matrix.mul_apply,Matrix.of_apply,
    Fintype.sum_prod_type,choiKet,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  conv_lhs =>
    enter [2,z]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

omit [Fintype h] [DecidableEq h] in
theorem transfer_entry (K : Matrix h (Slots m n × a) ℂ) (A : Axis p → Mat n)
    (i : Axis p) (u : h) (x : a) :
    (channelMean K (A none) * channelEmbed (a:=a) (A i)) u x =
      ∑ z, K u (z,x) * meanColumns m A z i := by
  rw [channelMean,matrixMean,Matrix.smul_mul,Matrix.sum_mul,Matrix.smul_apply,
    Matrix.sum_apply,smul_eq_mul]
  simp only [branch_entry,meanColumns,matrixMean,Matrix.smul_apply,Matrix.sum_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype h] [DecidableEq h] in
theorem transfer_derivative (K : Matrix h (Slots m n × a) ℂ) (hm : 0 < m)
    (hf : Sensor f A) (i : Fin p) :
    HasDerivAt (fun x : ℝ => channelOutput K (f (Pi.single i x)))
      ((m:ℂ) • (channelMean K (A none) * channelEmbed (A (some i)))) 0 := by
  apply matrix_from_entries
  intro u x
  rw [Matrix.smul_apply,smul_eq_mul,transfer_entry,Finset.mul_sum]
  simp_rw [mul_left_comm (m:ℂ) (K u _)]
  exact HasDerivAt.fun_sum (u:=univ) fun z _ =>
    (product_derivative hm hf i z).const_mul (K u (z,x))

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
