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

public import Papers.quantum_learning_and_measurement.EchoCompletion
public import Papers.quantum_learning_and_measurement.UnitaryPureSpace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A sharp multilinear norm bound for arbitrary inserted operators
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open QuantumLearning.CombFactor
open scoped Kronecker

variable {m : ℕ} {n h : Type} [Fintype n] [DecidableEq n] [Fintype h]
  {K : Matrix h (Slots m n) ℂ}

/-- `echoProduct` is given by `WithLp.toLp 2 (K *ᵥ fun s => ∏ j, choiKet (X j) (s j))`. -/
def echoProduct (K : Matrix h (Slots m n) ℂ) (X : Fin m → Mat n) : Ket h :=
  WithLp.toLp 2 (K *ᵥ fun s => ∏ j, choiKet (X j) (s j))

omit [DecidableEq n] in
theorem echoProduct_sq (K : Matrix h (Slots m n) ℂ) (X : Fin m → Mat n) :
    ‖echoProduct K X‖^2 = rp (Kᴴ * K) (tensor fun j => choiOp (X j)) := by
  let v : Slots m n → ℂ := fun s => ∏ j, choiKet (X j) (s j)
  have he : (tensor fun j => choiOp (X j)) = vecMulVec v (star v) := by
    ext s t
    simp [tensor,choiOp,vecMulVec,v,Finset.prod_mul_distrib]
  rw [he,rp,trace_outer,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec,dotProduct_comm]
  have hi := inner_self_eq_norm_sq (𝕜:=ℂ) (echoProduct K X)
  rw [EuclideanSpace.inner_eq_star_dotProduct,RCLike.re_to_complex] at hi
  exact hi.symm

theorem echoProduct_bound (ht : JointTester (fun _ : Unit => Kᴴ * K)) (X : Fin m → Mat n) :
    ‖echoProduct K X‖ ≤ ∏ j, ‖X j‖ := by
  choose Y hY hΔ using fun j => echo_completion (X j)
  have hn : rp (Kᴴ * K) (tensor Y) = 1 := by
    have h := ht.normalized Y hY
    simp only [Fintype.sum_unique] at h
    rw [rp,h,Complex.one_re]
  have hp := tensor_difference (fun j => choiOp (X j))
    (fun j => (‖X j‖^2:ℝ) • Y j) (fun j => choi_positive _)
    (fun j => (hY j).1.smul (sq_nonneg ‖X j‖)) hΔ
  have hi := rp_nonneg (ht.positive ()) hp
  rw [tensor_weights,Finset.prod_pow] at hi
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp
  rw [echoProduct_sq]
  have hs : ∀ A B C : Mat (Slots m n), rp A (B-C) = rp A B - rp A C := by
    intro A B C
    simp [rp,Matrix.mul_sub]
  rw [hs,rp_smul,hn,mul_one] at hi
  exact sub_nonneg.mp hi

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
