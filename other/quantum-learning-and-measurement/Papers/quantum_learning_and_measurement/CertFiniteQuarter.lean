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

public import Papers.quantum_learning_and_measurement.CertFinitePolarize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing one of four normalized phases uniformly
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
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)

variable {U W : Matrix D J ℂ} [Nonempty J] [Subsingleton J]

omit [DecidableEq D] in
theorem phase_winner (hu : Uᴴ * U = 1) (hw : Wᴴ * W = 1)
    (R : Colour → Matrix D J ℂ)
    (hr : ∀ j, blend U W j = (‖blend U W j‖ : ℂ) • R j) (A : Mat D) :
    Often (1/4) (fun j => ‖Uᴴ*A*W‖ / 2 ≤ ‖(R j)ᴴ * A * R j‖) := by
  let f := fun j => ‖(R j)ᴴ*A*R j‖
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hs : 4 * ‖Uᴴ*A*W‖ ≤ 8 * f i := by
    refine (polar_norm _ _ _).trans ?_
    rw [← blend_power hu hw,Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    conv_lhs => rw [hr j,normalize_eval]
    exact mul_le_mul_of_nonneg_left (hm j hj) (sq_nonneg _)
  intro g hg he
  have hh := he i (by change _ ≤ f i; linarith only [hs])
  rw [show (1/4:ℝ) * Fintype.card Colour = 1 by norm_num [Colour]]
  exact hh.trans (Finset.single_le_sum (fun j _ => hg j) hi)

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
