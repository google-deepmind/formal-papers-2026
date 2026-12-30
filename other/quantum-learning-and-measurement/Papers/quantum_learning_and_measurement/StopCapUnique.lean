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

public import Papers.quantum_learning_and_measurement.StopCapPolicy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniqueness of the conditional law

Tightness of the Bellman inequality implies tightness of its tangent
bound.  The zeroth survival is one.  Comparing each coordinate with
that zeroth one fixes the full survival profile, even if the reference
profile is zero past the remaining budget.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopCap

open StopTail

variable {L m q r j : ℕ} {w : ℕ → ℝ}

theorem Feasible.pos (hw : Feasible L m w) : 0 < m := by
  by_contra! h
  have he := hw.tail_zero_of_le h
  rw [hw.toIsLaw.tail_zero] at he
  exact one_ne_zero he

theorem tangent_tight (hr : r < L) (hw : Feasible L (q * L + r) w)
    (he : step L (q * L + r) w (stopped L) = stopped L (q * L + r)) :
    reward L w = ∑ j ∈ range L, w j * price L q r (j + 1) := by
  unfold step at he
  linarith only [he, priced_step_le hr hw, tangent hr hw]

theorem root_zero_pos (hw : Feasible L (q * L + r) w) : 0 < root q r 0 := by
  by_cases h : r = 0
  · subst r
    have hq : 0 < q := by
      by_contra! hz
      have hp := hw.pos
      simp [Nat.eq_zero_of_le_zero hz] at hp
    rw [root, ite_eq_right (lt_irrefl _), ratio]
    positivity
  · rw [root, ite_eq_left (Nat.pos_of_ne_zero h)]
    exact zero_lt_one

theorem optimal_root (hr : r < L) (hw : Feasible L (q * L + r) w)
    (he : step L (q * L + r) w (stopped L) = stopped L (q * L + r)) (hj : j < L) :
    √(tail L w j) = root q r j * slope q r 0 := by
  let d (i k : ℕ) := root q r i * root q r k * (scaled L q r w i - scaled L q r w k) ^ 2
  have hd (i : ℕ) (_ : i ∈ range L) (k : ℕ) (_ : k ∈ range L) : 0 ≤ d i k :=
    mul_nonneg (mul_nonneg (root_nonneg _ _ _) (root_nonneg _ _ _)) (sq_nonneg _)
  have hz : ∑ i ∈ range L, ∑ k ∈ range L, d i k = 0 := by
    unfold d
    rw [← tangent_gap hr hw, tangent_tight hr hw he, sub_self, mul_zero]
  have h₀ := (sum_eq_zero_iff_of_nonneg (fun i hi => sum_nonneg (hd i hi))).mp hz
    j (mem_range.mpr hj)
  have h₁ := (sum_eq_zero_iff_of_nonneg (hd j (mem_range.mpr hj))).mp h₀
    0 (mem_range.mpr hw.toIsLaw.pos)
  rw [← rescale hw j]
  rcases (root_nonneg q r j).eq_or_lt with hz' | hp
  · rw [← hz', zero_mul, zero_mul]
  have hs := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp h₁).resolve_left (mul_pos hp (root_zero_pos hw)).ne'))
  rw [hs, scaled, hw.toIsLaw.tail_zero, Real.sqrt_one, mul_one]

theorem policy_unique (hr : r < L) (hw : Feasible L (q * L + r) w)
    (he : step L (q * L + r) w (stopped L) = stopped L (q * L + r)) :
    ∀ j < L, w j = policy L q r j := by
  have hp := policy_feasible hr hw.pos
  have ht (i : ℕ) (hi : i ≤ L) : tail L w i = tail L (policy L q r) i := by
    rcases hi.eq_or_lt with rfl | hi'
    · simp [tail]
    have ha := (optimal_root hr hw he hi').trans
      (optimal_root hr hp (policy_step hr hw.pos) hi').symm
    have hb := congrArg (fun x : ℝ => x ^ 2) ha
    rw [Real.sq_sqrt (hw.toIsLaw.tail_nonneg _), Real.sq_sqrt (hp.toIsLaw.tail_nonneg _)] at hb
    exact hb
  intro j hj
  rw [← tail_diff w hj, ← tail_diff (policy L q r) hj, ht j hj.le, ht _ hj]

theorem gain (q : ℕ) (hr : r < L) :
    stopped L (q * L + r) - declared L (q * L + r) =
      ratio q * r * ((L : ℝ) - r) := by
  rw [stopped_eq q hr, declared_eq q hr, ratio]
  field_simp
  ring

theorem strict_gain (hq : 0 < q) (hr₀ : 0 < r) (hr : r < L) :
    declared L (q * L + r) < stopped L (q * L + r) := by
  rw [← sub_pos, gain q hr]
  have hd : 0 < (L : ℝ) - r := sub_pos.mpr (Nat.cast_lt.mpr hr)
  unfold ratio
  positivity


end QuantumLearning.StopCap
end

end Papers.quantum_learning_and_measurement
