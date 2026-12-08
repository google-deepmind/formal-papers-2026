/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CommutingGuessing
public import Papers.arxiv_2611_30220.QuadraticStatistic
public import Papers.arxiv_2611_30220.NonzeroSpectrum
public import Papers.arxiv_2611_30220.EnsembleContinuity
import all Papers.arxiv_2611_30220.EnsembleContinuity

/-! The two commuting three-label ensembles of Section 6.1. -/
public section
noncomputable section
open Matrix Polynomial
open scoped BigOperators ComplexOrder MatrixOrder
namespace Papers.arxiv_2611_30220.EqualSpectra
open Representations Measurement CommutingGuessing BinarySpectra CompactStability

/-- Both ensembles use these priors, obtained by summing the rows of either table. -/
@[expose] def prior : Fin 3 → ℝ := ![8/21,6/21,7/21]

/-- The two joint probability tables in (equal-spectra-ensembles). -/
@[expose] def table (swap : Bool) (x : Fin 3) (i : Fin 2) : ℝ :=
  (if swap then (!![2,6;5,1;7,0] : Matrix (Fin 3) (Fin 2) ℝ)
    else !![6,2;1,5;7,0]) x i / 21

theorem prior_nonnegative (x : Fin 3) : 0 ≤ prior x := by
  fin_cases x <;> norm_num [prior]

theorem prior_normalized : ∑ x, prior x = 1 := by norm_num [Fin.sum_univ_succ,prior]

theorem row_probability (swap : Bool) (x : Fin 3) :
    (fun i ↦ table swap x i / prior x) ∈ probabilitySimplex (Fin 2) := by
  constructor
  · intro i
    cases swap <;> fin_cases x <;> fin_cases i <;> norm_num [table, prior]
  · cases swap <;> fin_cases x <;> norm_num [table, prior, Fin.sum_univ_two]

/-- A normalized diagonal signal for the indicated row of the joint table. -/
@[expose] def signal (s : Bool) (x : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal (fun i ↦ ((table s x i / prior x : ℝ) : ℂ))

/-- The diagonal matrix of prior-weighted probabilities in a single row. -/
@[expose] def weighted (s : Bool) (x : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal (fun i ↦ (table s x i : ℂ))

theorem weighted_signal (s : Bool) (x : Fin 3) : prior x • signal s x = weighted s x := by
  ext i j
  by_cases h : i = j
  · subst j
    have hp : prior x ≠ 0 := by fin_cases x <;> norm_num [prior]
    simp [signal, weighted, Complex.real_smul, hp, mul_div_cancel₀]
  · simp [signal, weighted, diagonal, h]

/-- The signals commute and each label has the same full spectrum in the two examples. -/
theorem signal_spectra (x : Fin 3) :
    (signal false x).charpoly.roots = (signal true x).charpoly.roots := by
  apply congrArg Polynomial.roots
  change (diagonal (fun i : Fin 2 ↦ ((table false x i / prior x : ℝ) : ℂ))).charpoly =
    (diagonal (fun i : Fin 2 ↦ ((table true x i / prior x : ℝ) : ℂ))).charpoly
  rw [charpoly_diagonal,charpoly_diagonal,Fin.prod_univ_two,Fin.prod_univ_two]
  fin_cases x <;> norm_num [table, prior] <;> ring

theorem signals_commute (s : Bool) (x y : Fin 3) :
    Commute (signal s x) (signal s y) :=
  by simp [Commute, SemiconjBy, signal, Matrix.diagonal_mul_diagonal, mul_comm]

/-- The exact common average density matrix. -/
theorem average_state (s : Bool) :
    (∑ x, weighted s x) =
      diagonal ![14 / 21, 7 / 21] := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> norm_num [weighted,table,Fin.sum_univ_succ,diagonal]

private theorem joint_state (s : Bool) :
    jointState (weighted s) =
      diagonal (fun v : Fin 3 × Fin 2 ↦ (table s v.1 v.2 : ℂ)) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases hx : x = y <;> by_cases hi : i = j <;>
    simp [jointState, weighted, diagonal, hx, hi]

/-- The full joint spectrum, including its zero eigenvalue. -/
theorem joint_spectrum (s : Bool) :
    (jointState (weighted s)).charpoly.roots =
      ({0, 1 / 21, 2 / 21, 5 / 21, 6 / 21, 7 / 21} : Multiset ℂ) := by
  rw [joint_state,charpoly_diagonal,Fintype.prod_prod_type]
  change _ = {0} + ({1/21} + ({2/21} + ({5/21} + ({6/21} + ({7/21} : Multiset ℂ)))))
  cases s <;>
    norm_num [table, Fin.prod_univ_succ, Polynomial.roots_mul, Polynomial.X_sub_C_ne_zero,
      -Multiset.singleton_add] <;> ac_rfl

private def select (s : Bool) : Fin 2 → Fin 3 := if s then ![2,0] else ![2,1]

/-- The optimum over all POVMs is the sum of the two column maxima. -/
theorem guessing_probabilities :
    guessingProbability (weighted false) = 12 / 21 ∧
      guessingProbability (weighted true) = 13 / 21 := by
  have eqn (s : Bool) := basis_guessing_optimal (table s) (select s) (by
      intro i x
      cases s <;> fin_cases i <;> fin_cases x <;> norm_num [table,select])
  constructor
  · change guessingProbability (fun x ↦ diagonal (fun i ↦ (table false x i : ℂ))) = _
    rw [eqn false]
    norm_num [table,select,Fin.sum_univ_two]
  · change guessingProbability (fun x ↦ diagonal (fun i ↦ (table true x i : ℂ))) = _
    rw [eqn true]
    norm_num [table,select,Fin.sum_univ_two]

theorem distinct_optimal_errors :
    1 - guessingProbability (weighted false) = 3 / 7 ∧
      1 - guessingProbability (weighted true) = 8 / 21 := by
  rw [guessing_probabilities.1,guessing_probabilities.2]
  norm_num

/-- Equal joint and average spectra give equal conditional subentropy. -/
theorem conditional_subentropy_equal : conditionalQ (weighted false) =
    conditionalQ (weighted true) := by
  have hh (s : Bool) : (jointState (weighted s)).IsHermitian := by
    rw [joint_state]
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    ext
    simp
  have hj := subentropy_eq_of_nonzeroSpectrum (hh false) (hh true)
    (show nonzeroSpectrum (jointState (weighted false)) =
      nonzeroSpectrum (jointState (weighted true))
      by simp only [nonzeroSpectrum, joint_spectrum])
  unfold conditionalQ
  rw [hj, average_state, average_state]

/-- The two commuting examples also have the same quadratic statistic. -/
theorem quadratic_statistic (s : Bool) : Quadratic.statistic (weighted s) = 65 / 441 := by
  rw [Quadratic.statistic_eq_unordered]
  cases s <;> norm_num [Quadratic.overlap, weighted, table, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_succ]

end Papers.arxiv_2611_30220.EqualSpectra
