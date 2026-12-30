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

public import Papers.quantum_learning_and_measurement.OrderPaths

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The physical output density retains every off-diagonal term between orders
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
    {A : l → PathAmp} {B : m → PathAmp} {C : n → PathAmp} {x y z : ℂ}

theorem record_state {a k : Type} [Fintype a] {b : Type} [Fintype b]
    (D : Matrix k a ℂ) (g : b → a → ℂ) (S : Mat a)
    (e : ∀ i j, (∑ t, g t i * conj (g t j)) = S i j) (r s : k) :
    (∑ t, (D *ᵥ g t) r * conj ((D *ᵥ g t) s)) = (D * S * Dᴴ) r s := by
  rw [sandwich_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← e, mulVec, dotProduct,map_sum, map_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- `physical` has type `Mat ControlLab` in the physical output density retains every off-diagonal
term between orders. -/
def physical (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ)
    (A : l → PathAmp) (B : m → PathAmp) (C : n → PathAmp) : Mat ControlLab :=
  let out := fun k : l × m × n => bothOrders v w U V (A k.1) (B k.2.1) (C k.2.2)
  Matrix.of fun r s => ∑ k, out k r * conj (out k s)

theorem interference (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ)
    (h : Represents A x) (p : Represents B y) (q : Represents C z) :
    physical v w U V A B C =
      twoRows v w U V * state3 x y z * (twoRows v w U V)ᴴ := by
  ext r s
  rw [← record_state _ _ _ (gate_mixture h p q)]
  simp only [physical,Matrix.of_apply,channels,controlled_paths]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
