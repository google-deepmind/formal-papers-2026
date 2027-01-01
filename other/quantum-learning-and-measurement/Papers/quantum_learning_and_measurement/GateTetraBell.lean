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

public import Papers.quantum_learning_and_measurement.GateTetraCircuit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A swap and reflection between two calls
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `turnInt` is given by `(if i.1 = i.2 ∧ j.1 = j.2 then 2 else 0) - if i.swap = j then 3 else
0`. -/
def turnInt (i j : Port) : ℤ :=
  (if i.1 = i.2 ∧ j.1 = j.2 then 2 else 0) - if i.swap = j then 3 else 0

/-- `step` is given by `Matrix.of fun i j => (turnInt i j:ℂ)/3`. -/
def step : Mat Port := Matrix.of fun i j => (turnInt i j:ℂ)/3

/-- `f` is given by `Real.sqrt (1/3)`. -/
def f : ℝ := Real.sqrt (1/3)
/-- `bell` is given by `(f:ℂ) • (1:Mat D)`. -/
def bell := (f:ℂ) • (1:Mat D)
/-- `wire` is given by `step * prepare bell`. -/
def wire := step * prepare bell

lemma f_sq : f^2 = 1/3 := Real.sq_sqrt (by norm_num)
lemma f_sq_complex : (f:ℂ)^2 = 1/3 := by rw [← Complex.ofReal_pow,f_sq]; norm_num

lemma bell_norm : (bellᴴ * bell).trace = 1 := by
  simp only [bell,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_one,
    Matrix.smul_mul,Matrix.one_mul,trace_smul,trace_one,smul_eq_mul,D,Fintype.card_fin]
  push_cast
  linear_combination 3 * f_sq_complex

lemma step_unitary : stepᴴ * step = 1 := by
  have hh : ∀ i j : Port, (∑ k, turnInt k i * turnInt k j) = if i = j then 9 else 0 := by
    decide +kernel
  ext i j
  simp only [Matrix.mul_apply,step,conjTranspose_apply,of_apply,Complex.star_def,
    map_div₀,map_intCast,map_ofNat,div_mul_div_comm,← Finset.sum_div,← Int.cast_mul,
    ← Int.cast_sum,hh,Matrix.one_apply]
  split <;> norm_num

lemma wire_eq : wire = (f:ℂ) • step := by
  have he : prepare bell = (f:ℂ) • (1:Mat Port) := by
    rw [prepare,bell,kronecker_smul,one_kronecker_one]
  rw [wire,he,Matrix.mul_smul,Matrix.mul_one]

lemma chain_product (A : Mat Port) (X Y : Mat D) (i r : D) :
    ((chain A) *ᵥ product X Y) (i,r) =
    ∑ q : D, Y i q * (A *ᵥ choiKet X) (q,r) := by
  simp only [mulVec,dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · apply Finset.sum_congr rfl
    intro k _
    simp [chain,product,choiKet]
    ring
  intro u _ hu
  simp [chain,Ne.symm hu]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
