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

public import Papers.quantum_learning_and_measurement.StopCap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Tangent inequality and the stopped Bellman upper bound

The two-level reference vector is allowed to vanish after the budget
when q = 0. Feasibility then forces those same tails to be zero.
The exact Cauchy gap controls all other cases, including r = 0.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopCap

open StopTail

variable {L m q r j : ℕ} {w : ℕ → ℝ}

/-- `ratio` is given by `(q : ℝ) / ((q : ℝ) + 1)`. -/
def ratio (q : ℕ) : ℝ := (q : ℝ) / ((q : ℝ) + 1)

/-- `root` is given by `if i < r then 1 else ratio q`. -/
def root (q r i : ℕ) : ℝ := if i < r then 1 else ratio q

/-- `scaled` is given by `slope q r i * √(tail L w i)`. -/
def scaled (L q r : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ := slope q r i * √(tail L w i)

theorem ratio_nonneg (q : ℕ) : 0 ≤ ratio q := by unfold ratio; positivity

theorem ratio_lt (q : ℕ) : ratio q < 1 :=
  (div_lt_one (by positivity : (0 : ℝ) < q + 1)).mpr (by linarith)

theorem root_nonneg (q r i : ℕ) : 0 ≤ root q r i :=
  ite_nonneg zero_le_one (ratio_nonneg q)

theorem sum_root (q : ℕ) (hr : r < L) : ∑ i ∈ range L, root q r i = amplitude L q r := by
  unfold root
  rw [two_levels _ _ hr.le, amplitude, ratio]
  field_simp
  ring

theorem Feasible.tail_zero_of_le (hw : Feasible L m w) (hj : m ≤ j) : tail L w j = 0 := by
  refine sum_eq_zero fun k hk => ?_
  obtain ⟨hjk, hkL⟩ := mem_Ico.mp hk
  exact le_antisymm (le_of_not_gt fun hp => by
    have := hw.budget k hkL hp
    omega) (hw.nonneg k hkL)

theorem rescale (hw : Feasible L (q * L + r) w) (i : ℕ) :
    root q r i * scaled L q r w i = √(tail L w i) := by
  unfold root scaled slope
  by_cases hi : i < r
  · simp [hi]
  rw [ite_eq_right hi, ite_eq_right hi, ratio]
  by_cases hq : q = 0
  · subst q
    have hz := hw.tail_zero_of_le (by simpa using (le_of_not_gt hi : r ≤ i))
    simp [hz]
  field_simp

theorem rescale_sq (hw : Feasible L (q * L + r) w) (i : ℕ) :
    root q r i * scaled L q r w i ^ 2 = slope q r i * tail L w i := by
  rw [sq, ← mul_assoc, rescale hw, scaled, mul_left_comm, ← sq,
    Real.sq_sqrt (hw.toIsLaw.tail_nonneg i)]

theorem sum_price (L q r : ℕ) (w : ℕ → ℝ) :
    (∑ j ∈ range L, w j * price L q r (j + 1)) =
      amplitude L q r * ∑ i ∈ range L, slope q r i * tail L w i := by
  let f (k : ℕ) := ∑ i ∈ range k, slope q r i
  have hf (k : ℕ) : f (k + 1) - f k = slope q r k := by
    unfold f
    rw [sum_range_succ, add_sub_cancel_left]
  have hz : f 0 = 0 := by simp [f]
  have he := tail_sum L w f
  simp only [hf, hz, sub_zero] at he
  rw [he, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by unfold price f; ring

theorem tangent_gap (hr : r < L) (hw : Feasible L (q * L + r) w) :
    2 * ((∑ j ∈ range L, w j * price L q r (j + 1)) - reward L w) =
      ∑ i ∈ range L, ∑ j ∈ range L,
        root q r i * root q r j * (scaled L q r w i - scaled L q r w j) ^ 2 := by
  have he := dispersion (range L) (root q r) (scaled L q r w)
  simp only [sum_root q hr, rescale_sq hw, rescale hw] at he
  rw [sum_price]
  exact he

theorem tangent (hr : r < L) (hw : Feasible L (q * L + r) w) :
    reward L w ≤ ∑ j ∈ range L, w j * price L q r (j + 1) := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 2 by norm_num)
  rw [tangent_gap hr hw]
  exact sum_nonneg fun i _ => sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (root_nonneg _ _ i) (root_nonneg _ _ k)) (sq_nonneg _)

/-- Every positive-mass action must respect both the cap and the budget. -/
theorem priced_step_le (hr : r < L) (hw : Feasible L (q * L + r) w) :
    (∑ j ∈ range L, w j * price L q r (j + 1)) +
      (∑ j ∈ range L, w j * stopped L (q * L + r - (j + 1))) ≤ stopped L (q * L + r) := by
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ j ∈ range L, w j * stopped L (q * L + r) := by
      refine sum_le_sum fun j hj => ?_
      have h := mem_range.mp hj
      rcases (hw.nonneg _ h).eq_or_lt with hz | hp
      · simp [← hz]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (price_le hr h (hw.budget j h hp)) hp.le
    _ = _ := by rw [← Finset.sum_mul, hw.mass, one_mul]

theorem step_le (hw : Feasible L m w) : step L m w (stopped L) ≤ stopped L m := by
  have hr := Nat.mod_lt m hw.toIsLaw.pos
  rw [← decompose L m] at hw ⊢
  exact (add_le_add_left (tangent hr hw) _).trans (priced_step_le hr hw)

/-- Finite adaptive trees. A child is needed at each positive nominal
duration, with no requirement that subtrees at different histories agree. -/
inductive Earns (L : ℕ) : ℕ → ℝ → Prop where
  | done : Earns L 0 0
  | block {m : ℕ} {w continuation : ℕ → ℝ}
      (hw : Feasible L m w)
      (next : ∀ j < L, 0 < w j → Earns L (m - (j + 1)) (continuation j)) :
      Earns L m (reward L w + ∑ j ∈ range L, w j * continuation j)

theorem Earns.le {v : ℝ} (h : Earns L m v) : v ≤ stopped L m := by
  induction h with
  | done => exact (stopped_zero L).symm.le
  | block hw _ ih =>
    refine le_trans ?_ (step_le hw)
    apply add_le_add_right
    refine sum_le_sum fun j hj => ?_
    have h := mem_range.mp hj
    rcases (hw.nonneg _ h).eq_or_lt with hz | hp
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (ih _ h hp) hp.le


end QuantumLearning.StopCap
end

end Papers.quantum_learning_and_measurement
