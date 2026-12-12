/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.QuadraticStatistic
public import Papers.arxiv_2611_30220.BinaryReadout
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.FunProp

/-!
# The complementary quadratic discrimination bound

Section 6.1 of arXiv:2611.30220v1. The posterior argument adapts the author's Lean companion.
Taking the infimum uses continuity of the quadratic polynomial.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Quadratic

open Matrix Set
open scoped BigOperators ComplexOrder

variable {X B Y : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype Y]

/-- The probability of error for a finite POVM followed by the decision rule `g`. -/
@[expose] def decisionError (A : X → Matrix B B ℂ) (M : Y → Matrix B B ℂ) (g : Y → X) : ℝ :=
  1 - ∑ y, (M y * A (g y)).trace.re

/-- All attainable errors. A finite outcome space can be numbered by `Fin k`. -/
@[expose] def errors (A : X → Matrix B B ℂ) : Set ℝ :=
  {r | ∃ (k : ℕ) (M : Fin k → Matrix B B ℂ) (g : Fin k → X),
    QuantumCounterexample.IsPOVM M ∧ decisionError A M g = r}

/-- The infimum of the discrimination error over finite measurements and decisions. -/
@[expose] def optimalError (A : X → Matrix B B ℂ) := sInf (errors A)

omit [Fintype X] [DecidableEq X] in
theorem constant_guess_mem (A : X → Matrix B B ℂ) (x : X) :
    1 - (A x).trace.re ∈ errors A := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ x, ⟨fun _ ↦ Matrix.PosSemidef.one, by simp⟩, ?_⟩
  simp [decisionError]

/-- The quadratic upper bound holds for every finite POVM and every decoding. -/
theorem finite_error_bound (m : ℕ) (hn : Fintype.card X = m + 2)
    (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) (ht : ∑ x, (A x).trace.re = 1)
    (M : Y → Matrix B B ℂ) (hM : QuantumCounterexample.IsPOVM M) (g : Y → X) :
    statistic A ≤ curve m (decisionError A M g) := by
  let G y := effectGram A (M y)
  let q y := mass (G y)
  let b y := labelPosterior (G y)
  have hp y : (G y).PosSemidef := (hM.1 y).conjTranspose_mul_mul_same _
  have hq y : 0 ≤ q y := mass_nonneg _ (hp y)
  have hsum : ∑ y, G y = (rowRoot A).conjTranspose * rowRoot A := by
    simp only [G, effectGram]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hM.2, Matrix.mul_one]
  have hs : ∑ y, q y = 1 := by
    simp only [q, ← sum_labelMass, G, labelMass_effectGram A hA]
    rw [Finset.sum_comm]
    have total (x : X) : (∑ y, (M y * A x).trace.re) = (A x).trace.re := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hM.2, Matrix.one_mul]
    simpa only [total] using ht
  have localBound (y : Y) : q y * collisionGap (b y) ≤ q y * curve m (1 - b y (g y)) := by
    by_cases hz : q y = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (collision_coordinate m hn _ (labelPosterior_probability _
      (hp y) (lt_of_le_of_ne (hq y) (Ne.symm hz))).2 (g y)) (hq y)
  have pair (y : Y) : q y * b y (g y) = (M y * A (g y)).trace.re := by
    rw [← labelMass_effectGram A hA]
    change q y * (labelMass (G y) (g y) / q y) = labelMass (G y) (g y)
    by_cases hz : q y = 0
    · rw [hz, zero_mul, psd_eq_zero_of_mass_zero _ (hp y) hz]
      simp [labelMass]
    · field_simp
  have h := (gram_posterior_bound G hp hs).trans
    ((Finset.sum_le_sum (fun y _ ↦ localBound y)).trans (curve_average m q _ hq hs))
  rw [hsum, ← statistic_eq_gram A hA] at h
  simpa only [mul_sub, mul_one, Finset.sum_sub_distrib, pair, hs, decisionError] using h

/-- The infimum obeys the curve inequality by continuity, including singular blocks and
zero priors. The prescribed square-root branch yields the lower bound on the error. -/
theorem optimal_error_bound (m : ℕ) (hn : Fintype.card X = m + 2)
    (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) (ht : ∑ x, (A x).trace.re = 1) :
    0 ≤ statistic A ∧ statistic A ≤ curve m (optimalError A) ∧
      inverse m (statistic A) ≤ optimalError A := by
  have hc : 0 ≤ statistic A := by
    rw [statistic_eq_gram A hA]
    exact div_nonneg (offSquare_nonneg _) (by norm_num)
  have hall : errors A ⊆ {r | statistic A ≤ curve m r} := by
    rintro _ ⟨k, M, g, hp, rfl⟩
    exact finite_error_bound m hn A hA ht M hp g
  have below : ∀ r ∈ errors A, 0 ≤ r := by
    intro r hr
    exact hc.trans ((hall hr).trans (sub_le_self _ (div_nonneg (sq_nonneg r)
      (mul_nonneg (by norm_num) (radius_pos m).le))))
  have hX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have ne : (errors A).Nonempty := ⟨_, constant_guess_mem A (Classical.choice hX)⟩
  have he := le_csInf ne below
  have hclosed : IsClosed {r : ℝ | statistic A ≤ curve m r} :=
    isClosed_le continuous_const (by unfold curve; fun_prop)
  have hu : statistic A ≤ curve m (optimalError A) :=
    closure_minimal hall hclosed (csInf_mem_closure ne ⟨0, below⟩)
  obtain ⟨hi, hi'⟩ := inverse_spec m _ ⟨hc, hu.trans (curve_le_max m _)⟩
  refine ⟨hc, hu, ?_⟩
  by_contra! hh
  exact (not_lt_of_ge hu) ((curve_strict m ⟨he, hh.le.trans hi.2⟩ hi hh).trans_eq hi')


end Papers.arxiv_2611_30220.Quadratic
