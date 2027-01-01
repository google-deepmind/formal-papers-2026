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

public import Papers.quantum_learning_and_measurement.OrderKraus

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Interference of the two orders with the environments kept in label order
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



/-- `firstPair` is given by `v i * (x (high (place 0 i)) * y (mid (place 0 i)))`. -/
def firstPair (v : PairIx → ℂ) (x y : PathAmp) (i : PairIx) : ℂ :=
  v i * (x (high (place 0 i)) * y (mid (place 0 i)))

/-- `thenLast` is given by `(U *ᵥ firstPair v x y) i * z i.1`. -/
def thenLast (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) (x y z : PathAmp) (i : Lab) : ℂ :=
  (U *ᵥ firstPair v x y) i * z i.1

/-- `bothOrders` is given by `Sum.elim (thenLast v U x y z) (thenLast w V z x y)`. -/
def bothOrders (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) (x y z : PathAmp) :=
  Sum.elim (thenLast v U x y z) (thenLast w V z x y)

theorem first_then_last (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) (x y z : PathAmp) :
    lastRows v U *ᵥ gates x y z = thenLast v U x y z := by
  funext i
  have h (g : Ix → ℂ) : (∑ i, g i) = ∑ a, ∑ i, g (place a i) := by
    simpa only [halves,Equiv.coe_fn_mk,Fintype.sum_prod_type] using (halves.sum_comp g).symm
  obtain ⟨a,i⟩ := i
  rw [mulVec,dotProduct,h]
  simp only [lastRows,routed,splitRows,Matrix.of_apply,(unpack _ _).1,(unpack _ _).2,
    mul_diagonal,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,gates,(leading _ _).1,(leading _ _).2,
    thenLast,mulVec,dotProduct,firstPair,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem cycle_gates (x y z : PathAmp) (B : Matrix Lab Ix ℂ) :
    cols (cols B) *ᵥ gates x y z = B *ᵥ gates z x y := by
  funext i
  have h (g : Ix → ℂ) : ∑ j, g j = ∑ j, g (turn j) := (cycleIx.sum_comp g).symm
  rw [mulVec,dotProduct,h]
  simp only [cols,Matrix.submatrix_apply,id_eq,turn3,gates,(bits _).1,(bits _).2.1,
    (bits _).2.2.1,mulVec,dotProduct]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem controlled_paths (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) (x y z : PathAmp) :
    twoRows v w U V *ᵥ gates x y z = bothOrders v w U V x y z := by
  funext i
  cases i with
  | inl i => exact congrFun (first_then_last v U x y z) i
  | inr i => exact congrFun ((cycle_gates x y z (lastRows w V)).trans
      (first_then_last w V z x y)) i

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
