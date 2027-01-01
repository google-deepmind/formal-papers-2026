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

public import Papers.quantum_learning_and_measurement.CertFiniteReach

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Compression between two independent flat frames
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}

open QuantumLearning.CombFactor (act_mul)
omit [DecidableEq T] in
theorem one_side [Nonempty J] (h : ∀ i j, ‖F i j‖ = 1) (M : Matrix D J ℂ) :
    Often (4/13) (fun x : Draw D =>
      Real.sqrt (dim T / (3*dim D)) * ‖M‖ ≤ ‖(frame F x)ᴴ * M‖) := by
  obtain ⟨v,hv,he⟩ := attain_norm M
  refine (projection h (act M v)).mono fun x hx => ?_
  rw [he,← act_mul] at hx
  exact hx.trans ((channel_eval_le _ _).trans_eq (by rw [hv,mul_one]))

theorem two_sides [Nonempty T] [Nonempty D] (h : ∀ i j, ‖F i j‖ = 1) (A : Mat D) :
    Often (16/169) (fun s : Draw D × Draw D =>
      dim T / (3*dim D) * ‖A‖ ≤ ‖(frame F s.1)ᴴ * A * frame F s.2‖) := by
  rw [show (16/169:ℝ) = (4/13)*(4/13) by norm_num]
  refine (one_side h A).join (by norm_num) fun x hx => ?_
  refine (one_side h ((frame F x)ᴴ * A)ᴴ).mono fun y hy => ?_
  rw [Matrix.l2_opNorm_conjTranspose,← conjTranspose_mul,
    Matrix.l2_opNorm_conjTranspose] at hy
  refine le_trans ?_ hy
  have he := mul_le_mul_of_nonneg_left hx
    (Real.sqrt_nonneg (dim T / (3*dim D)))
  rwa [← mul_assoc,← sq,Real.sq_sqrt (by unfold dim; positivity)] at he

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
