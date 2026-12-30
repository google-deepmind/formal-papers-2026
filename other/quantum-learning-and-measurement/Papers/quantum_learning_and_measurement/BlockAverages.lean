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

public import Papers.quantum_learning_and_measurement.BlockCausal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Averaging over schedules

All order events are retained during the sum. For a fixed pivot i every
off-diagonal contribution vanishes on its own event. Averaging the branch
bound then gives the constant 12 in the normalized coordinates.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]
  {Ω : Type*} [Fintype I] [Fintype Ω]

namespace Tester

variable [DecidableEq I] {t : Tester Ω I A} {m : Model D d} {w : Wires I D A}

private theorem later_erase (o : OrderOf I) (i : I) :
    later o i = (univ.erase i).filter fun j => o.time i < o.time j := by
  ext j
  simp only [mem_later, mem_filter, mem_erase, mem_univ, and_true, iff_and_self]
  intro h
  exact (ne_of_apply_ne o.time h.ne).symm

/-- Change from a branch-dependent sum of pairs to event-restricted expectations. -/
theorem sum_events (t : Tester Ω I A) (i : I) (f : Ω → I → I → ℝ) :
    (∑ y, ∑ j ∈ later (t.order y) i, ∑ l ∈ later (t.order y) i, f y j l) =
      ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, ∑ y ∈ t.first i j l, f y j l := by
  simp only [first, later_erase, sum_filter, ite_and]
  conv_rhs => arg 2; ext j; rw [sum_comm]
  rw [sum_comm]
  simp only [sum_ite_irrel, sum_const_zero]

omit [DecidableEq I] in
theorem diagonal_event_le (hn : t.Normalized m w) {i j : I} (hij : i ≠ j) :
    (∑ y ∈ t.first i j j, t.p m w y * (post hn y).R (swap m w i j * swap m w i j)) ≤ 16 := by
  have hs : ∑ y ∈ t.first i j j, t.p m w y ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => t.p_nonneg m w y)).trans
      (p_sum hn).le
  calc
    _ ≤ ∑ y ∈ t.first i j j, t.p m w y * 16 := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (t.p_nonneg m w y)
      have h := (post hn y).square_bound (swap m w i j)
      rw [star_swap m w hij] at h
      exact h.trans ((pow_le_pow_left₀ (norm_nonneg _) (norm_swap m w hij) 2).trans (by norm_num))
    _ ≤ 16 := by rw [← Finset.sum_mul]; linarith only [hs]

/-- Equation (crosscancel), including adaptive, outcome-dependent schedules. -/
theorem crosscancel (hn : t.Normalized m w) (hc : t.Causal m w) (i : I) :
    (∑ y, t.p m w y * (post hn y).R (V m w (t.order y) i * V m w (t.order y) i)) ≤
      16 * ((Fintype.card I : ℝ) - 1) := by
  have : Nonempty I := ⟨i⟩
  simp only [V, Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]
  rw [sum_events t i]
  calc
    _ ≤ ∑ _j ∈ univ.erase i, (16 : ℝ) := by
      refine sum_le_sum fun j hj => ?_
      have hij := (mem_erase.mp hj).1.symm
      rw [sum_eq_single_of_mem j hj]
      · exact diagonal_event_le hn hij
      · intro l hl hlj
        exact mixed_swap_zero hn hc hij (mem_erase.mp hl).1.symm hlj.symm
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ,
        Nat.cast_sub (show 1 ≤ Fintype.card I from Fintype.card_pos), Nat.cast_one, mul_comm]

/-- Total trace in the virtual register for one observed branch. -/
def energy (hn : t.Normalized m w) (y : Ω) : ℝ :=
  (Matrix.trace (score m w (post hn y) * score m w (post hn y))).re

private theorem weighted_energy (hn : t.Normalized m w) (hc : t.Causal m w)
    (r : ℝ) (hr : r = Fintype.card I) :
    ∑ y, t.p m w y * energy hn y ≤ 24 * r * Real.sqrt r := by
  cases isEmpty_or_nonempty I with
  | inl he =>
    simp [energy, score, moment_apply, hr, Matrix.trace, Matrix.mul_apply]
  | inr he =>
    have hrp : 0 < r := hr.symm ▸ (by positivity : 0 < (Fintype.card I : ℝ))
    let g (y : Ω) (i : I) :=
      (post hn y).R (V m w (t.order y) i * V m w (t.order y) i)
    have hper (y : Ω) : 2 * Real.sqrt r * (t.p m w y * energy hn y) ≤
        t.p m w y * (32 * r ^ 2) + ∑ i, t.p m w y * g y i := by
      rw [← Finset.mul_sum, ← mul_add, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (branch_estimate m w (t.order y) (post hn y) r hr) (t.p_nonneg m w y)
    have htotal : (∑ y, ∑ i, t.p m w y * g y i) ≤ 16 * r ^ 2 := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _ : I, 16 * (r - 1) := by
          refine sum_le_sum fun i _ => ?_
          rw [hr]
          exact crosscancel hn hc i
        _ ≤ 16 * r ^ 2 := by
          rw [sum_const, nsmul_eq_mul, card_univ, ← hr]
          linarith
    have hav := sum_le_sum (s := univ) fun y _ => hper y
    rw [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_mul, p_sum hn, one_mul] at hav
    apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt r by positivity)
    linarith only [hav, htotal, congrArg (fun x => x * r) (Real.sq_sqrt hrp.le)]

/-- Equation (limitedFI) in trace form. The factor 1/2 is from normalizing
the signed embedding. -/
theorem limitedFI (hn : t.Normalized m w) (hc : t.Causal m w) :
    (∑ y, t.p m w y * energy hn y) / 2 ≤
      12 * (Fintype.card I : ℝ) * Real.sqrt (Fintype.card I) := by
  linarith only [weighted_energy hn hc _ rfl]

end Tester


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
