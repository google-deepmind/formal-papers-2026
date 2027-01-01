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

public import Papers.quantum_learning_and_measurement.OrderRotatePins

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extension of the two-order apparatus to arbitrary qubit channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



open QuantumLearning.CombFactor

/-- `bothFull` is given by `Matrix.fromRows (whole v U) (relabelLab (relabelLab (whole w V)))`.
-/
def bothFull (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) :=
  Matrix.fromRows (whole v U) (relabelLab (relabelLab (whole w V)))

theorem both_diagonal (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) :
    bothFull v w U V * copyBasis Ix = twoRows v w U V := by
  rw [bothFull,Matrix.fromRows_mul,relabel_copy,relabel_copy,whole_diagonal,whole_diagonal]
  rfl

theorem both_normal {v w : PairIx → ℂ} {U V : Matrix Lab PairIx ℂ}
    (p : Prepared (Sum.elim v w)) (h : Isometric U) (k : Isometric V) :
    NormalOnChannels ((bothFull v w U V)ᴴ * bothFull v w U V) := by
  intro X Y Z hx hy hz
  rw [bothFull,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
    relabel_gram,relabel_gram,Matrix.add_mul,trace_add,whole_rotate,whole_rotate,
    whole_normal _ h hx.2 hy.2 hz.2,whole_normal _ k hz.2 hx.2 hy.2]
  rw [Prepared,Fintype.sum_sum_type] at p
  exact p

theorem lift_two {B : Matrix ControlLab Ix ℂ} (p : TwoOrders B) :
    ∃ D : Matrix ControlLab Triple ℂ, D * copyBasis Ix = B ∧ NormalOnChannels (Dᴴ * D) := by
  obtain ⟨v,w,U,V,hn,h,k,rfl⟩ := p
  exact ⟨_,both_diagonal v w U V,both_normal hn h k⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
