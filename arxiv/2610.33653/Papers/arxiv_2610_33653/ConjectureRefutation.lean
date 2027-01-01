module

/-
Released under Apache 2.0 license as described in the file LICENSE.
Source paper attribution (adapted work):
   Adapted from: Mohammad Javaheri, "A new arrangement inequality (revised and extended
   version)", arXiv:2610.33653v1, https://arxiv.org/abs/2610.33653. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: explicit positive
   counterexample and formal refutation of Conjecture 1.3 (`ArrangementConjecture`) in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2610_33653.Defs
public import Papers.arxiv_2610_33653.SpectralUpper
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Refutation of the Arrangement Conjecture

This module gives an explicit positive three-point counterexample at the parameters
`a = 17/8` and `b = 1/8`. It proves that the arrangement inequality fails at length three, while
the spectral threshold is exactly three, and hence refutes `ArrangementConjecture`.
-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-- The first parameter in the explicit counterexample. -/
noncomputable def conjectureWitnessA : ℝ := 17 / 8

/-- The second parameter in the explicit counterexample. -/
noncomputable def conjectureWitnessB : ℝ := 1 / 8

/-- The three positive integer roots used to encode the counterexample. -/
def conjectureWitnessRoots : Fin 3 → ℕ := ![10064, 10000, 9936]

/-- The positive counterexample tuple, with entries `xᵢ = rᵢ ^ 16`. -/
noncomputable def conjectureWitnessTuple : Fin 3 → ℝ :=
  fun i => (conjectureWitnessRoots i : ℝ) ^ 16

/-- Every entry of the counterexample tuple is strictly positive. -/
theorem conjectureWitnessTuple_pos (i : Fin 3) : 0 < conjectureWitnessTuple i := by
  have hroot : 0 < conjectureWitnessRoots i := by
    fin_cases i <;> norm_num [conjectureWitnessRoots]
  unfold conjectureWitnessTuple
  exact pow_pos (Nat.cast_pos.mpr hroot) 16

private lemma conjecture_witness_cycNext_zero : cycNext (0 : Fin 3) = 1 := by
  apply Fin.ext
  norm_num [cycNext]

private lemma conjecture_witness_cycNext_one : cycNext (1 : Fin 3) = 2 := by
  apply Fin.ext
  norm_num [cycNext]

private lemma conjecture_witness_cycNext_two : cycNext (2 : Fin 3) = 0 := by
  apply Fin.ext
  norm_num [cycNext]

private lemma conjecture_witness_polynomial_strict_failure :
    (∑ i : Fin 3, conjectureWitnessRoots i ^ 16) *
        (∑ i : Fin 3,
          conjectureWitnessRoots i ^ 34 * conjectureWitnessRoots (cycNext i) ^ 2) >
      (∑ i : Fin 3, conjectureWitnessRoots i ^ 26) ^ 2 := by
  simp only [Fin.sum_univ_three, conjecture_witness_cycNext_zero,
    conjecture_witness_cycNext_one, conjecture_witness_cycNext_two]
  norm_num [conjectureWitnessRoots]

private lemma conjecture_witness_rpow_reduction {r : ℝ} (hr : 0 < r) :
    (r ^ 16) ^ (17 / 8 : ℝ) = r ^ 34 ∧
      (r ^ 16) ^ (1 / 8 : ℝ) = r ^ 2 ∧
      (r ^ 16) ^ (13 / 8 : ℝ) = r ^ 26 := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      (r ^ 16) ^ (17 / 8 : ℝ)
          = (r ^ (16 : ℝ)) ^ (17 / 8 : ℝ) :=
            congrArg (fun t : ℝ => t ^ (17 / 8 : ℝ))
              (Real.rpow_natCast r 16).symm
      _ = r ^ ((16 : ℝ) * (17 / 8 : ℝ)) :=
            (Real.rpow_mul hr.le 16 (17 / 8 : ℝ)).symm
      _ = r ^ (34 : ℝ) :=
            congrArg (fun t : ℝ => r ^ t) (by norm_num)
      _ = r ^ 34 := Real.rpow_natCast r 34
  · calc
      (r ^ 16) ^ (1 / 8 : ℝ)
          = (r ^ (16 : ℝ)) ^ (1 / 8 : ℝ) :=
            congrArg (fun t : ℝ => t ^ (1 / 8 : ℝ))
              (Real.rpow_natCast r 16).symm
      _ = r ^ ((16 : ℝ) * (1 / 8 : ℝ)) :=
            (Real.rpow_mul hr.le 16 (1 / 8 : ℝ)).symm
      _ = r ^ (2 : ℝ) :=
            congrArg (fun t : ℝ => r ^ t) (by norm_num)
      _ = r ^ 2 := Real.rpow_natCast r 2
  · calc
      (r ^ 16) ^ (13 / 8 : ℝ)
          = (r ^ (16 : ℝ)) ^ (13 / 8 : ℝ) :=
            congrArg (fun t : ℝ => t ^ (13 / 8 : ℝ))
              (Real.rpow_natCast r 16).symm
      _ = r ^ ((16 : ℝ) * (13 / 8 : ℝ)) :=
            (Real.rpow_mul hr.le 16 (13 / 8 : ℝ)).symm
      _ = r ^ (26 : ℝ) :=
            congrArg (fun t : ℝ => r ^ t) (by norm_num)
      _ = r ^ 26 := Real.rpow_natCast r 26

private lemma conjecture_witness_tuple_rpow (i : Fin 3) :
    conjectureWitnessTuple i ^ conjectureWitnessA =
        (conjectureWitnessRoots i : ℝ) ^ 34 ∧
      conjectureWitnessTuple i ^ conjectureWitnessB =
        (conjectureWitnessRoots i : ℝ) ^ 2 ∧
      conjectureWitnessTuple i ^ exponentC conjectureWitnessA conjectureWitnessB =
        (conjectureWitnessRoots i : ℝ) ^ 26 := by
  have hroot : 0 < (conjectureWitnessRoots i : ℝ) :=
    Nat.cast_pos.mpr (by
      fin_cases i <;> norm_num [conjectureWitnessRoots])
  have h := conjecture_witness_rpow_reduction hroot
  have hc : exponentC conjectureWitnessA conjectureWitnessB = 13 / 8 := by
    rw [exponentC_def]
    norm_num [conjectureWitnessA, conjectureWitnessB]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [conjectureWitnessTuple, conjectureWitnessA] using h.1
  · simpa only [conjectureWitnessTuple, conjectureWitnessB] using h.2.1
  · rw [hc]
    simpa only [conjectureWitnessTuple] using h.2.2

private lemma conjecture_witness_left_eq :
    (∑ i : Fin 3, conjectureWitnessTuple i) *
        cyclicSum conjectureWitnessA conjectureWitnessB conjectureWitnessTuple =
      (((∑ i : Fin 3, conjectureWitnessRoots i ^ 16) *
          (∑ i : Fin 3,
            conjectureWitnessRoots i ^ 34 *
              conjectureWitnessRoots (cycNext i) ^ 2) : ℕ) : ℝ) := by
  rw [cyclicSum_def]
  simp only [Fin.sum_univ_three]
  rw [(conjecture_witness_tuple_rpow 0).1, (conjecture_witness_tuple_rpow 1).1,
    (conjecture_witness_tuple_rpow 2).1,
    (conjecture_witness_tuple_rpow (cycNext 0)).2.1,
    (conjecture_witness_tuple_rpow (cycNext 1)).2.1,
    (conjecture_witness_tuple_rpow (cycNext 2)).2.1]
  simp only [conjectureWitnessTuple]
  rw [conjecture_witness_cycNext_zero, conjecture_witness_cycNext_one,
    conjecture_witness_cycNext_two]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow]

private lemma conjecture_witness_right_eq :
    (∑ i : Fin 3,
        conjectureWitnessTuple i ^
          exponentC conjectureWitnessA conjectureWitnessB) ^ 2 =
      (((∑ i : Fin 3, conjectureWitnessRoots i ^ 26) ^ 2 : ℕ) : ℝ) := by
  simp only [Fin.sum_univ_three]
  rw [(conjecture_witness_tuple_rpow 0).2.2, (conjecture_witness_tuple_rpow 1).2.2,
    (conjecture_witness_tuple_rpow 2).2.2]
  simp only [Nat.cast_pow, Nat.cast_add]

/-- The positive three-point tuple violates the arrangement inequality. -/
theorem not_holdsFor_conjectureWitness_three :
    ¬ HoldsFor conjectureWitnessA conjectureWitnessB 3 := by
  intro h
  have hle := h conjectureWitnessTuple fun i => (conjectureWitnessTuple_pos i).le
  rw [conjecture_witness_left_eq, conjecture_witness_right_eq] at hle
  exact not_le_of_gt
    (Nat.cast_lt.mpr conjecture_witness_polynomial_strict_failure) hle

private lemma conjecture_witness_starCond_three :
    starCond conjectureWitnessA conjectureWitnessB 3 := by
  rw [starCond_def]
  right
  refine ⟨by norm_num, ?_⟩
  norm_num [conjectureWitnessA, conjectureWitnessB, Real.sin_pi_div_three]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma conjecture_witness_not_starCond_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ¬ starCond conjectureWitnessA conjectureWitnessB n := by
  intro h
  rw [starCond_def] at h
  rcases h with rfl | ⟨_, hineq⟩
  · omega
  · have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    have hdiv : Real.pi / (n : ℝ) ≤ Real.pi / 4 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn4
    have hsin : Real.sin (Real.pi / (n : ℝ)) ≤ Real.sin (Real.pi / 4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by
          have hnonneg : 0 ≤ Real.pi / (n : ℝ) :=
            div_nonneg Real.pi_pos.le (Nat.cast_nonneg n)
          linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
        hdiv
    have hsinNonneg : 0 ≤ Real.sin (Real.pi / (n : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi
        (div_nonneg Real.pi_pos.le (Nat.cast_nonneg n))
        (by linarith [Real.pi_pos])
    have hsq : Real.sin (Real.pi / (n : ℝ)) ^ 2 ≤
        Real.sin (Real.pi / 4) ^ 2 := by
      nlinarith
    have hquarter : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsq' : Real.sin (Real.pi / (n : ℝ)) ^ 2 ≤ 1 / 2 := by
      linarith
    have hcoef : 8 * conjectureWitnessA * conjectureWitnessB = 17 / 8 := by
      norm_num [conjectureWitnessA, conjectureWitnessB]
    have hbound :
        8 * conjectureWitnessA * conjectureWitnessB *
            Real.sin (Real.pi / (n : ℝ)) ^ 2 ≤
          17 / 16 := by
      rw [hcoef]
      linarith
    have hlhs : (conjectureWitnessA + conjectureWitnessB - 1) ^ 2 = 25 / 16 := by
      norm_num [conjectureWitnessA, conjectureWitnessB]
    linarith

private lemma conjecture_witness_starCond_le_three {n : ℕ}
    (hn : starCond conjectureWitnessA conjectureWitnessB n) : n ≤ 3 := by
  by_contra h
  have hn4 : 4 ≤ n := by omega
  exact conjecture_witness_not_starCond_of_four_le hn4 hn

/-- The spectral threshold at the counterexample parameters is exactly three. -/
theorem thresholdNStar_conjectureWitness_eq_three :
    thresholdNStar conjectureWitnessA conjectureWitnessB = 3 := by
  apply le_antisymm
  · rw [thresholdNStar_def]
    refine sSup_le ?_
    rintro _ ⟨n, hn, rfl⟩
    change ((n : ℕ) : ℕ∞) ≤ ((3 : ℕ) : ℕ∞)
    exact ENat.natCast_le_natCast.mpr (conjecture_witness_starCond_le_three hn)
  · exact natCast_le_thresholdNStar_of_starCond conjecture_witness_starCond_three

/-- The arrangement threshold at the counterexample parameters is at most two. -/
theorem thresholdN_conjectureWitness_le_two :
    thresholdN conjectureWitnessA conjectureWitnessB ≤ 2 := by
  have ha : 0 ≤ conjectureWitnessA := by norm_num [conjectureWitnessA]
  have hb : 0 ≤ conjectureWitnessB := by norm_num [conjectureWitnessB]
  rw [thresholdN_def]
  refine sSup_le ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn2 : n ≤ 2 := by
    by_contra h
    have h3 : HoldsFor conjectureWitnessA conjectureWitnessB 3 :=
      holdsFor_of_le ha hb (by omega) hn
    exact not_holdsFor_conjectureWitness_three h3
  change ((n : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞)
  exact ENat.natCast_le_natCast.mpr hn2

/-- The two thresholds are strictly different at the counterexample parameters. -/
theorem thresholdN_conjectureWitness_lt_thresholdNStar :
    thresholdN conjectureWitnessA conjectureWitnessB <
      thresholdNStar conjectureWitnessA conjectureWitnessB := by
  rw [thresholdNStar_conjectureWitness_eq_three]
  have h23 : ((2 : ℕ) : ℕ∞) < ((3 : ℕ) : ℕ∞) := by decide
  exact thresholdN_conjectureWitness_le_two.trans_lt h23

/-- The arrangement conjecture is false. -/
theorem not_arrangementConjecture : ¬ ArrangementConjecture := by
  intro h
  have heq := h conjectureWitnessA conjectureWitnessB
    (by norm_num [conjectureWitnessA])
    (by norm_num [conjectureWitnessB])
    (by norm_num [conjectureWitnessA, conjectureWitnessB])
  exact ne_of_lt thresholdN_conjectureWitness_lt_thresholdNStar heq

end Papers.arxiv_2610_33653
