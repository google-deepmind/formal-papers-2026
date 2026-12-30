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

public import Papers.quantum_learning_and_measurement.LearnBridgeLikelihoodBarrier

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Iteration of clipped logarithms with bounds independent of the number of rounds
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Info
open ProductTest Samples

variable {X Y I T : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype T]
    {a b c p q δ ε h : ℝ} {r k N : ℕ} {U : T → Type} [∀ i, Fintype (U i)]

variable {Z O : Type}

variable {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}

open Real
variable {j : ℕ} {A : ℝ}

/-- `depth` in iteration of clipped logarithms with bounds independent of the number of rounds. -/
def depth : ℕ → ℝ → ℝ
  | 0, x => x
  | r+1, x => max 1 (log (depth r x))

theorem depth_one (r : ℕ) (hx : 1 ≤ x) : 1 ≤ depth r x := by
  cases r
  · exact hx
  · exact le_max_left _ _

theorem depth_mono (r : ℕ) (hx : 1 ≤ x) (h : x ≤ y) : depth r x ≤ depth r y := by
  induction r with
  | zero => exact h
  | succ r ih =>
    exact max_le_max le_rfl (log_le_log (zero_lt_one.trans_le (depth_one r hx)) ih)

theorem depth_decreases (hx : 1 ≤ x) : Antitone (fun j => depth j x) := by
  refine antitone_nat_of_succ_le fun j => ?_
  have h₁ := depth_one j hx
  exact max_le h₁ (log_le_self (zero_le_one.trans h₁))

theorem depth_add (j r : ℕ) (x : ℝ) :
    depth (j+r) x = depth r (depth j x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← Nat.add_assoc,depth,ih]
    rfl

theorem depth_offset (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 0 ≤ c) (h : x ≤ y + c) (j : ℕ) :
    depth j x ≤ depth j y + c := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have h₁ := depth_one j hy
    have h₂ := depth_one j hx
    have h₃ : depth j x ≤ depth j y * exp c := by
      exact ih.trans (le_trans (b := depth j y * (c+1)) (by nlinarith)
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith)))
    rw [depth,depth]
    refine max_le (le_trans (le_max_left _ _) (le_add_of_nonneg_right hc)) ?_
    refine (log_le_log (by linarith) h₃).trans ?_
    rw [log_mul (by linarith) (exp_pos _).ne',log_exp]
    exact add_le_add (le_max_right _ _) le_rfl

theorem depth_factor (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 1 ≤ c) (h : x ≤ c * y)
    (j : ℕ) :
    depth (j+1) x ≤ depth (j+1) y + log c := by
  rw [Nat.add_comm j 1,depth_add,depth_add]
  refine depth_offset (depth_one _ hx) (depth_one _ hy) (log_nonneg hc) ?_ _
  simp only [depth]
  refine max_le (le_trans (le_max_left _ _) (le_add_of_nonneg_right (log_nonneg hc))) ?_
  refine (log_le_log (by linarith) h).trans ?_
  rw [log_mul (by linarith) (by linarith),add_comm]
  exact add_le_add (le_max_right _ _) le_rfl

theorem depth_eventually (hx : 1 ≤ x) : ∃ j, depth j x = 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt x
  by_contra! hn
  have h (j : ℕ) : depth j x ≤ x-j := by
    induction j with
    | zero => simp [depth]
    | succ j ih =>
      have ht := log_le_sub_one_of_pos (zero_lt_one.trans_le (depth_one j hx))
      have hh : 1 < max 1 (log (depth j x)) :=
        lt_of_le_of_ne (depth_one (j+1) hx) (Ne.symm (hn (j+1)))
      rw [depth,max_eq_right ((lt_max_iff.mp hh).resolve_left (lt_irrefl _)).le]
      push_cast
      linarith
  linarith [h k,depth_one k hx]


end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
