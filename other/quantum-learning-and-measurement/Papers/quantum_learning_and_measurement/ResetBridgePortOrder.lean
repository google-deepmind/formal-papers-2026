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

public import Papers.quantum_learning_and_measurement.ResetBridgePortHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

lemma input_positive (h : inputDim P ≠ 0) :
    (1 < inputDim P) ↔ ∃ a ∈ P, 1 < Fintype.card a.input := by
  induction P with
  | nil => simp [inputDim]
  | cons a P ih =>
    obtain ⟨ha,hp⟩ := previous_input h
    change 1 < Fintype.card a.input * inputDim P ↔ _
    constructor
    · intro ht
      by_cases hc : 1 < Fintype.card a.input
      · exact ⟨a,List.mem_cons_self,hc⟩
      rw [show Fintype.card a.input = 1 by omega,one_mul] at ht
      obtain ⟨b,hb,hc⟩ := (ih hp).mp ht
      exact ⟨b,List.mem_cons_of_mem _ hb,hc⟩
    · rintro ⟨b,hb,hc⟩
      rcases List.mem_cons.mp hb with h | h
      · subst b
        exact hc.trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hp))
      exact ((ih hp).mpr ⟨b,h,hc⟩).trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha))

lemma input_suffix {Q : List Port} (h : inputDim (Q ++ P) ≠ 0) : inputDim P ≠ 0 := by
  induction Q with
  | nil => exact h
  | cons a Q ih => exact ih (previous_input h).2

theorem access_iff (hi : inputDim P ≠ 0) :
    Access P ↔ ∃ (later : List Port) (a : Port) (earlier : List Port),
      P = later ++ a :: earlier ∧ 1 < Fintype.card a.output ∧
      ∃ b ∈ a :: earlier, 1 < Fintype.card b.input := by
  constructor
  · rintro ⟨later,a,earlier,rfl,ha,hb⟩
    exact ⟨later,a,earlier,rfl,ha,(input_positive (input_suffix hi)).mp hb⟩
  · rintro ⟨later,a,earlier,rfl,ha,hb⟩
    exact ⟨later,a,earlier,rfl,ha,(input_positive (input_suffix hi)).mpr hb⟩

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
