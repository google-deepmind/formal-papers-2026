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

public import Papers.quantum_learning_and_measurement.ResetBridgeActive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Energy under a fresh tensor product and an archive instruction
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open scoped Kronecker
namespace Archive

variable {n α β γ ι : Type} [Fintype n] [DecidableEq n]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι]
variable {V : Submodule ℝ (Mat n)} {X Y E R : Mat n} {M : ℕ}

variable {κ η : Type} [Fintype κ] [Fintype η]

/-- `productVelocity` is given by `W ⊗ₖ A + U ⊗ₖ D`. -/
def productVelocity (U W : Matrix α κ ℂ) (A D : Matrix γ η ℂ) : Matrix (α × γ) (κ × η) ℂ :=
  W ⊗ₖ A + U ⊗ₖ D

omit [DecidableEq α] [DecidableEq γ] [Fintype α] [Fintype γ] in
lemma product_law (U W : Matrix α κ ℂ) (A D : Matrix γ η ℂ) :
    velocityOf (U ⊗ₖ A) (productVelocity U W A D) =
      velocityOf U W ⊗ₖ (A*Aᴴ) + (U*Uᴴ) ⊗ₖ velocityOf A D := by
  simp only [velocityOf,productVelocity,conjTranspose_add,conjTranspose_kronecker,
    Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,add_kronecker,kronecker_add]
  abel

omit [DecidableEq α] [DecidableEq γ] in
lemma product_mass (U : Matrix α κ ℂ) {A : Matrix γ η ℂ} (ha : (A * Aᴴ).trace = 1) :
    mass (U ⊗ₖ A) = mass U := by
  rw [mass,conjTranspose_kronecker,← mul_kronecker_mul,trace_kronecker,ha,mul_one]
  rfl

omit [DecidableEq α] [DecidableEq γ] in
theorem product_energy (U W : Matrix α κ ℂ) {A D : Matrix γ η ℂ}
    (ha : (A * Aᴴ).trace = 1) (hd : (D * Aᴴ).trace = 0) :
    mass (productVelocity U W A D) = mass W + mass U * mass D := by
  have hh : (A*Dᴴ).trace = 0 := by rw [swap_trace,hd,map_zero]
  have hr : (D*Dᴴ).trace.im = 0 :=
    (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose D).trace_nonneg).2.symm
  simp only [mass,productVelocity,conjTranspose_add,conjTranspose_kronecker,
    Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,trace_add,trace_kronecker,
    ha,hd,hh,mul_zero,mul_one,add_zero,zero_add,Complex.add_re,Complex.mul_re,hr,sub_zero]

lemma instrument_mass {β : ι → Type} [∀ i, Fintype (β i)] {A : ∀ i, Matrix (β i) α ℂ}
    (h : ∑ i, (A i)ᴴ * A i = 1) (U : Matrix α κ ℂ) :
    ∑ i, mass (A i * U) = mass U := by
  simp only [mass,← transport_rect,trace_mul_cycle (A _) _ (A _)ᴴ]
  rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,h,one_mul]

omit [DecidableEq α] in
lemma observed_term {H : Mat α} (hh : H.PosSemidef) (U W : Matrix α κ ℂ) :
    |rp H (velocityOf U W)| ≤ 2 * Real.sqrt (rp H (U*Uᴴ)) * Real.sqrt (rp H (W*Wᴴ)) := by
  have h := block_cauchy hh (gram_block U W)
  have h₁ := rp_nonneg hh (posSemidef_self_mul_conjTranspose U)
  have h₂ := rp_nonneg hh (posSemidef_self_mul_conjTranspose W)
  have he : U*Wᴴ = (W*Uᴴ)ᴴ := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [velocityOf,he,rp_add,rp_conj hh.isHermitian,← two_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← Real.sqrt_mul h₁,mul_comm]
  exact Real.le_sqrt_of_sq_le h

theorem observed (U W : Matrix α κ ℂ) {P : Mat α → ℝ} (hp : Readout P) :
    |P (velocityOf U W)| ≤ Real.sqrt (mass U) * Real.sqrt (4 * mass W) := by
  obtain ⟨H,K,hh,hk,he,hr⟩ := hp
  let F : Bool → Mat α := fun i => if i then H else K
  have hf (i : Bool) : (F i).PosSemidef := by cases i <;> [exact hk;exact hh]
  have hs (U : Matrix α κ ℂ) : ∑ i, rp (F i) (U*Uᴴ) = mass U := by
    simp only [F,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false]
    rw [rp_comm,rp_comm K,← rp_add,he,rp_one]
    rfl
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ
    (fun i => rp_nonneg (hf i) (posSemidef_self_mul_conjTranspose U))
    (fun i => rp_nonneg (hf i) (posSemidef_self_mul_conjTranspose W))
  rw [hs U,hs W] at h
  simp only [F,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] at h
  rw [hr,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  have h4 : Real.sqrt 4 = 2 := by norm_num
  rw [h4]
  refine (abs_sub _ _).trans ?_
  linarith only [observed_term hh U W,observed_term hk U W,h]

end Archive
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
