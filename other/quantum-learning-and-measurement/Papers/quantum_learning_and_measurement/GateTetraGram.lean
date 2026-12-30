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

public import Papers.quantum_learning_and_measurement.GateTetraPair

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Orthogonal output vectors from the four tensor squares
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `product` is given by `choiKet U i.1 * choiKet V i.2`. -/
def product (U V : Mat D) (i : Space) : ℂ := choiKet U i.1 * choiKet V i.2
/-- `S` is given by `Matrix.of fun i g => product (gate g) (gate g) i`. -/
def S : Matrix Space Label ℂ := Matrix.of fun i g => product (gate g) (gate g) i

lemma product_outer (U V X Y : Mat D) :
    vecMulVec (product X Y) (star (product U V)) =
      vecMulVec (choiKet X) (star (choiKet U)) ⊗ₖ vecMulVec (choiKet Y) (star (choiKet V)) := by
  ext i j
  simp only [product,vecMulVec_apply,Pi.star_apply,star_mul,kroneckerMap_apply]
  ring

lemma S_apply (i : Space) (g : Label) : S i g = (ket g i:ℂ) / 489^2 := by
  simp only [ket,S,product,of_apply,choiKet,gate,Int.cast_mul]
  ring

theorem gram : Sᴴ * W * S = 1 := by
  ext g k
  rw [Matrix.mul_assoc]
  have hh : (Sᴴ * (W * S)) g k = (pair g k : ℂ) / ((Z:ℂ) * 489^4) := by
    simp only [Matrix.mul_apply,conjTranspose_apply,S_apply,Complex.star_def,
      map_div₀,map_pow,map_ofNat,map_intCast,W,of_apply,pair,Int.cast_sum,Int.cast_mul]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hh,pair_exact,Matrix.one_apply]
  split <;> norm_num [Z]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
