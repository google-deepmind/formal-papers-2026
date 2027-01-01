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

public import Papers.quantum_learning_and_measurement.GateTetraChance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Testing a random subset after all answers have been given
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset

variable {D : Type*} [DecidableEq D] {n : ℕ}

/-- `misses` is given by `(univ.filter (fun i => g i ≠ x i)).card`. -/
def misses (g x : Fin n → D) : ℕ :=
  (univ.filter (fun i => g i ≠ x i)).card

/-- Each answer is inspected after the guesses have been made. -/
def avoids (g x : Fin n → D) (b : Fin n → Bool) : Prop :=
  ∀ i, b i = true → g i = x i

instance (g x : Fin n → D) (b : Fin n → Bool) : Decidable (avoids g x b) := by
  unfold avoids
  infer_instance

/-- `ticket` is given by `if b then 1-v else v`. -/
def ticket (v : ℝ) (b : Bool) : ℝ := if b then 1-v else v

theorem tickets (n : ℕ) (v : ℝ) :
    (∑ b : Fin n → Bool, ∏ i, ticket v (b i)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun _ b => ticket v b)]
  simp [ticket]

theorem inspect (g x : Fin n → D) (v : ℝ) :
    (∑ b : Fin n → Bool, if avoids g x b then ∏ i, ticket v (b i) else 0) =
      v ^ misses g x := by
  let w (i : Fin n) (b : Bool) := if b = true → g i = x i then ticket v b else 0
  have hl (b : Fin n → Bool) :
      (if avoids g x b then ∏ i, ticket v (b i) else 0) = ∏ i, w i (b i) := by
    by_cases h : avoids g x b
    · rw [ite_eq_left h]
      exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
    · rw [ite_eq_right h]
      unfold avoids at h
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ i) (show w i (b i) = 0 from ite_eq_right hi)).symm
  simp_rw [hl]
  rw [← Fintype.prod_sum w, misses, ← prod_const, prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases h : g i = x i <;> simp [w,ticket,h]

end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
