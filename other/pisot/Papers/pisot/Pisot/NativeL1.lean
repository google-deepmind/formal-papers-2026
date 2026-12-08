/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Native
public import Papers.pisot.Pisot.Strip
public import Mathlib.Analysis.Normed.Group.Rat

public section

/-! # The coefficient norm of genuine substitution words -/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Strip
open scoped BigOperators

theorem augmentation_eq_sum_coeff (P : Laurent) :
    augmentation P = ∑ u ∈ P.coeff.support, P.coeff u := by
  classical
  calc
    augmentation P = augmentation (P.coeff.sum AddMonoidAlgebra.single) :=
      congrArg augmentation (AddMonoidAlgebra.sum_coeff_single P).symm
    _ = _ := by
      simp [Finsupp.sum, augmentation, AddMonoidAlgebra.liftNC_single]

theorem l1_eq_augmentation_of_nonneg (P : Laurent)
    (hP : ∀ u, 0 ≤ P.coeff u) : l1 P = (augmentation P : ℝ) := by
  classical
  rw [augmentation_eq_sum_coeff, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  change ‖P.coeff u‖ = (P.coeff u : ℝ)
  rw [← Rat.norm_cast_real, Real.norm_eq_abs, abs_of_nonneg]
  exact_mod_cast hP u

theorem wordChain_l1 (u : Population) (w : Word) (i : Letter) :
    l1 (wordChain u w i) = (w.count i : ℝ) := by
  rw [l1_eq_augmentation_of_nonneg, augmentation_wordChain]
  · simp
  · intro z
    rw [wordChain_coeff]
    positivity

theorem prefixMatrix_l1 (σ : Substitution) (i j : Letter) :
    l1 (prefixMatrix σ i j) = ((σ j).count i : ℝ) := wordChain_l1 _ _ _

/-- Combining terms sent to the same exponent can only lower the norm.
This estimate also holds for singular incidence matrices. -/
theorem l1_alpha_le (σ : Substitution) (P : Laurent) : l1 (alpha σ P) ≤ l1 P := by
  classical
  calc
    l1 (alpha σ P) = l1 (∑ u ∈ P.coeff.support,
        AddMonoidAlgebra.single (pushPopulation σ u) (P.coeff u)) := by
      congr 1
      calc
        alpha σ P = alpha σ (P.coeff.sum AddMonoidAlgebra.single) :=
          congrArg (alpha σ) (AddMonoidAlgebra.sum_coeff_single P).symm
        _ = _ := by simp [Finsupp.sum, alpha]
    _ ≤ ∑ u ∈ P.coeff.support,
        l1 (AddMonoidAlgebra.single (pushPopulation σ u) (P.coeff u)) :=
      l1_sum_le _ _
    _ = l1 P := by
      simp only [l1_single]
      rfl

theorem sum_letter_count (w : Word) : (∑ i : Letter, w.count i) = w.length := by
  classical
  induction w with
  | nil => simp
  | cons a w ih =>
    have h (i : Letter) : (a :: w).count i = w.count i + (if i = a then 1 else 0) := by
      by_cases hi : i = a
      · subst i
        simp
      · simp [hi, Ne.symm hi]
    simp [h, Finset.sum_add_distrib, ih]

/-- The maximum length of a substituted letter. -/
def maxWordLength (σ : Substitution) : ℕ :=
  Finset.univ.sup (fun j => (σ j).length)

/-- One-step coefficient norm estimate with the maximum actual image word length. -/
theorem chainL1_edgeSubstitution_le (σ : Substitution) (C : Chain) :
    chainL1 (edgeSubstitution σ C) ≤ maxWordLength σ * chainL1 C := by
  classical
  calc
    chainL1 (edgeSubstitution σ C) ≤
        ∑ i, ∑ j, l1 (prefixMatrix σ i j) * l1 (alpha σ (C j)) := by
      apply Finset.sum_le_sum
      intro i _
      exact (l1_sum_le Finset.univ _).trans
        (Finset.sum_le_sum fun j _ => l1_mul_le _ _)
    _ ≤ ∑ i, ∑ j, ((σ j).count i : ℝ) * l1 (C j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [prefixMatrix_l1]
      exact mul_le_mul_of_nonneg_left (l1_alpha_le σ (C j)) (Nat.cast_nonneg _)
    _ = ∑ j, ((σ j).length : ℝ) * l1 (C j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast sum_letter_count (σ j)
    _ ≤ ∑ j, (maxWordLength σ : ℝ) * l1 (C j) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right _ (l1_nonneg _)
      exact_mod_cast (Finset.le_sup (s := Finset.univ) (f := fun j => (σ j).length)
        (Finset.mem_univ j))
    _ = (maxWordLength σ : ℝ) * chainL1 C := by rw [chainL1, Finset.mul_sum]

end Papers.pisot.Pisot.Native
