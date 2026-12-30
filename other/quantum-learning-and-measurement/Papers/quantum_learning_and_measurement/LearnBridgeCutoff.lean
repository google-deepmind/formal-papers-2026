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

public import Papers.quantum_learning_and_measurement.LearnBridgeExtraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common logarithmic cutoff for the analytic and dyadic estimates
-/

open Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control

variable {a b z : ℂ} {k n : ℕ} {B : ℝ} {p : ℕ → ℂ}

variable {δ R : ℝ}

/-- `L` is given by `Real.log (Real.exp 1 / δ)`. -/
def L (δ : ℝ) := Real.log (Real.exp 1 / δ)

/-- `width` is given by `2 + (2*R+1) / Real.log 2`. -/
def width (R : ℝ) := 2 + (2*R+1) / Real.log 2

theorem L_eq (hδ : 0 < δ) : L δ = 1 - Real.log δ := by
  rw [L, Real.log_div (Real.exp_pos _).ne' hδ.ne', Real.log_exp]

theorem L_one (hδ : 0 < δ) (h : δ ≤ 1) : 1 ≤ L δ := by
  rw [L_eq hδ]
  linarith only [Real.log_nonpos hδ.le h]

theorem width_pos (hR : 0 ≤ R) : 0 < width R := by
  have ht : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold width
  positivity

theorem cutoff (hR : 0 ≤ R) (hδ : 0 < δ) (h : δ ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ width R * L δ ∧
      2 * Real.exp (2*R) / 2^k ≤ δ ∧ 1 / (2:ℝ)^k ≤ δ := by
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL := L_one hδ h
  let u := (Real.log 2 + 2*R + L δ) / Real.log 2
  have hu : 0 < u := div_pos (by linarith) h₂
  let k := ⌈u⌉₊
  have hk : u ≤ (k : ℝ) := Nat.le_ceil _
  have hb : 2 * Real.exp (2*R) / 2^k ≤ δ := by
    rw [← Real.log_le_log_iff (by positivity) hδ, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
    have hh := (div_le_iff₀ h₂).mp hk
    rw [L_eq hδ] at hh
    linarith
  refine ⟨k, Nat.cast_pos.mp (hu.trans_le hk), ?_, hb, ?_⟩
  · refine (Nat.ceil_lt_add_one hu.le).le.trans ?_
    unfold u width
    field_simp
    nlinarith only [hL, h₂, hR]
  · exact (div_le_div_of_nonneg_right (by
      linarith only [Real.one_le_exp (show 0 ≤ 2*R by positivity)]) (by positivity)).trans hb


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
