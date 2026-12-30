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

public import Papers.quantum_learning_and_measurement.CertFiniteQuarter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A dimension-one compression drawn from two independent phase columns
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

/-- Abbreviation for `(Draw D × Draw D) × Colour`. -/
abbrev Samples (D : Type) := (Draw D × Draw D) × Colour

theorem narrow [Nonempty D] [Nonempty J] [Subsingleton J]
    (hd : Fintype.card J ≤ Fintype.card D) :
    ∃ V : Samples D → Matrix D J ℂ, (∀ s, (V s)ᴴ*V s = 1) ∧
    ∀ A : Mat D, Often (4/169) (fun s =>
      dim J / (6*dim D) * ‖A‖ ≤ ‖(V s)ᴴ*A*V s‖) := by
  obtain ⟨F,h,g⟩ := flat_columns hd
  choose V hv he using fun s : Samples D =>
    ray_unit (frame F s.1.1) (blend (frame F s.1.1) (frame F s.1.2) s.2) (frame_gram g _)
  refine ⟨V,hv, fun A => ?_⟩
  rw [show (4/169:ℝ) = (16/169)*(1/4) by norm_num]
  refine (two_sides h A).join (by norm_num) fun s hs => ?_
  refine (phase_winner (frame_gram g s.1) (frame_gram g s.2)
    (fun j => V (s,j)) (fun j => he (s,j)) A).mono fun j hj => ?_
  refine le_trans ?_ hj
  exact (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2))

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
