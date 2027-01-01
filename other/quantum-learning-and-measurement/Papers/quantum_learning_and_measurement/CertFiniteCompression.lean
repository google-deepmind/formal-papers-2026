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

public import Papers.quantum_learning_and_measurement.CertFiniteNarrow

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An explicit finite random compression in all positive dimensions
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

theorem compression [Nonempty J] (hd : Fintype.card J ≤ Fintype.card D) :
    ∃ V : Samples D → Matrix D J ℂ, (∀ s, (V s)ᴴ*V s = 1) ∧
    ∀ A : Mat D, Often (4/169) (fun s =>
      dim J / (9*dim D) * ‖A‖ ≤ ‖(V s)ᴴ*A*V s‖) := by
  let : Nonempty D := Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le hd)
  rcases le_or_gt (Fintype.card J) 1 with h|h
  · let : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp h
    obtain ⟨V,hv,he⟩ := narrow hd
    refine ⟨V,hv,fun A => (he A).mono fun s hs => ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (dim_pos (n := J)).le (by have := dim_pos (n := D); positivity)
        (by linarith only [dim_pos (n := D)])) (norm_nonneg _)) hs
  · obtain ⟨V,hv,he⟩ := wide h hd
    refine ⟨fun s => V s.1,fun s => hv s.1,fun A => ?_⟩
    rw [show (4/169:ℝ) = 4/169*1 by ring]
    refine ((he A).lower (by norm_num : (4/169:ℝ) ≤ 16/169)).join zero_le_one ?_
    exact fun _ hs => certain fun _ => hs

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
