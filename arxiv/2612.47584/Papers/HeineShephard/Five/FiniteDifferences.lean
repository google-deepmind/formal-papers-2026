/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Recovering homogeneous coefficients by finite differences (§5.3)

At a multi-index of full degree, the product of the forward differences
extracts the ordinary coefficient times the product of the factorials.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.CoeffSpace.Difference

open Finset MvPolynomial

variable {n d : ℕ}

/-- Signed binomial coefficient for a one-dimensional forward difference. -/
def factor (a b : ℕ) : ℝ := (-1 : ℝ) ^ (a - b) * a.choose b

theorem univariate (a m : ℕ) :
    ∑ b ∈ range (a + 1), factor a b * (b : ℝ) ^ m =
      (fwdDiff (1 : ℝ))^[a] (fun x => x ^ m) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp [factor, zsmul_eq_mul, nsmul_eq_mul]

theorem diagonal (a : ℕ) :
    ∑ b ∈ range (a + 1), factor a b * (b : ℝ) ^ a = a.factorial := by
  rw [univariate, fwdDiff_iter_eq_factorial]
  simp

theorem vanishes {a m : ℕ} (hm : m < a) :
    ∑ b ∈ range (a + 1), factor a b * (b : ℝ) ^ m = 0 := by
  rw [univariate, fwdDiff_iter_pow_eq_zero_of_lt hm, Pi.zero_apply]

/-- Finite product of integer intervals from zero to the multi-index entries. -/
def grid (a : Fin n →₀ ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i => range (a i + 1)

theorem mem_grid {a : Fin n →₀ ℕ} {b : Fin n → ℕ} :
    b ∈ grid a ↔ ∀ i, b i ≤ a i := by
  simp only [grid, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]

/-- Product of signed binomial coefficients in the multivariate difference formula. -/
def weight (a : Fin n →₀ ℕ) (b : Fin n → ℕ) : ℝ := ∏ i, factor (a i) (b i)

/-- Product of the factorials of the multi-index entries. -/
def factorial (a : Fin n →₀ ℕ) : ℝ := ∏ i, ((a i).factorial : ℝ)

theorem factorial_ge (a : Fin n →₀ ℕ) : 1 ≤ factorial a :=
  Finset.one_le_prod₀ (fun i _ => by exact_mod_cast Nat.factorial_pos (a i))

theorem weight_eq {a : Fin n →₀ ℕ} (ha : ∑ i, a i = d) {b} (hb : b ∈ grid a) :
    weight a b = (-1 : ℝ) ^ (d - ∑ i, b i) * ∏ i, ((a i).choose (b i) : ℝ) := by
  rw [weight, ← ha, ← sum_tsub_distrib _ (fun i _ => mem_grid.mp hb i), ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  rfl

theorem monomial_weight {a m : Fin n →₀ ℕ} (h : ∑ i, a i = ∑ i, m i) :
    (∑ b ∈ grid a, weight a b * ∏ i, (b i : ℝ) ^ (m i)) =
      if m = a then factorial a else 0 := by
  simp only [weight, grid, ← prod_mul_distrib]
  rw [← prod_univ_sum (fun i => range (a i + 1))
    (fun i b => factor (a i) b * (b : ℝ) ^ (m i))]
  split
  next he =>
    rw [he]
    exact Finset.prod_congr rfl fun i _ => diagonal _
  next hne =>
    have hl : ∃ i, m i < a i := by
      by_contra! hn
      have he := (sum_eq_sum_iff_of_le (fun i _ => hn i)).mp h
      exact hne (Finsupp.ext fun i => (he i (mem_univ _)).symm)
    obtain ⟨i,hi⟩ := hl
    exact prod_eq_zero (mem_univ i) (vanishes hi)

theorem sum_weight_eval {a : Fin n →₀ ℕ} (ha : ∑ i, a i = d)
    {Q : MvPolynomial (Fin n) ℝ} (hQ : Q.IsHomogeneous d) :
    (∑ b ∈ grid a, weight a b * eval (fun i => (b i : ℝ)) Q) =
      factorial a * Q.coeff a := by
  have he (b : Fin n → ℕ) : eval (fun i => (b i : ℝ)) Q =
      ∑ m ∈ Q.support, Q.coeff m * ∏ i, (b i : ℝ) ^ (m i) := by
    conv_lhs => rw [Q.as_sum, map_sum]
    exact sum_congr rfl fun _ _ => by
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp_rw [he, Finset.mul_sum, mul_left_comm (weight a _)]
  rw [sum_comm]
  calc
    _ = ∑ m ∈ Q.support, Q.coeff m * (if m = a then factorial a else 0) := by
      apply sum_congr rfl
      intro m hm
      have hd : ∑ i, m i = d := by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        exact hQ (mem_support_iff.mp hm)
      rw [← Finset.mul_sum, monomial_weight (ha.trans hd.symm)]
    _ = _ := by
      by_cases hs : a ∈ Q.support
      · simp [hs, mul_comm]
      · simp [hs, notMem_support_iff.mp hs]

/-- The multivariate identity for extracting coefficients by finite differences. -/
theorem coefficient {a : Fin n →₀ ℕ} (ha : ∑ i, a i = d)
    {Q : MvPolynomial (Fin n) ℝ} (hQ : Q.IsHomogeneous d) :
    Q.coeff a = (1 / ∏ i, ((a i).factorial : ℝ)) * ∑ b ∈ grid a,
      (-1 : ℝ) ^ (d - ∑ i, b i) * (∏ i, ((a i).choose (b i) : ℝ)) *
        eval (fun i => (b i : ℝ)) Q := by
  change Q.coeff a = 1 / factorial a * _
  have hf := lt_of_lt_of_le zero_lt_one (factorial_ge a)
  rw [one_div]
  refine (inv_mul_cancel_left₀ hf.ne' (Q.coeff a)).symm.trans ?_
  rw [← sum_weight_eval ha hQ]
  congr 1
  apply sum_congr rfl
  intro b hb
  rw [weight_eq ha hb]

end Papers.HeineShephard.CoeffSpace.Difference
