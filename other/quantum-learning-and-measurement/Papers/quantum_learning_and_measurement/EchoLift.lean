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

public import Papers.quantum_learning_and_measurement.EchoBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Coherent lift of an arbitrary finite-outcome joint tester

Keep the original record and the purifying output space as separate
coordinates of one output vector. The squared norm in each record
component recovers exactly the corresponding original probability.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω] {m : ℕ}
  {H : Ω → Mat (Slots m n)}

theorem JointTester.echo_purify (ht : JointTester H) :
    ∃ K : Matrix (Ω × Slots m n) (Slots m n) ℂ, Kᴴ * K = ∑ ω, H ω ∧
      JointTester (fun _ : Unit => Kᴴ * K) ∧
      ∀ (V : Mat n) (ω : Ω), rp (H ω) (copies m (choiOp V)) =
        ∑ s, ‖echoState K V (ω,s)‖ ^ 2 := by
  have hf (ω : Ω) : ∃ D : Mat (Slots m n), H ω = Dᴴ * D := by
    obtain ⟨D,hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ht.positive ω).nonneg
    exact ⟨D,hD⟩
  choose D hD using hf
  let K : Matrix (Ω × Slots m n) (Slots m n) ℂ := Matrix.of fun x j => D x.1 x.2 j
  have hk : Kᴴ * K = ∑ ω, H ω := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, hD, K,
      Matrix.conjTranspose_apply, Matrix.of_apply]
  refine ⟨K,hk,⟨fun _ => posSemidef_conjTranspose_mul_self _,fun C hc => ?_⟩,?_⟩
  · rw [Fintype.sum_unique, hk]
    exact ht.normalized C hc
  · intro V ω
    rw [hD ω, copies, ← echoProduct_sq, EuclideanSpace.norm_sq_eq]
    rfl


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
