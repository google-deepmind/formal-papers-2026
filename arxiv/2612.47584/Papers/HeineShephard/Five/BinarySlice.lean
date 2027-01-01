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

public import Papers.HeineShephard.Five.SharpForm

/-!
# The binary coefficients in the sharpness argument

Set every variable except xᵢ and xⱼ to zero. The binomially normalized
coefficient of xᵢ^(d−k)xⱼ^k changes by at most the ℓ¹ distance of the
full coefficient vectors, independently of the number of variables.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials BinaryMixed BinarySequences Approximation Finset MeasureTheory
open scoped Pointwise

variable {n d : ℕ} {i j : Fin n}

/-- Restriction to the two indicated variables, with exponent of xⱼ left free. -/
def mask (i j : Fin n) (α : MultiIndex n d) : ℝ :=
  ∏ k ∈ univ.erase j, ((Pi.single i 1 : Fin n → ℝ) k) ^ (α.val k : ℕ)

private theorem mask_bound (i j : Fin n) (α : MultiIndex n d) : |mask i j α| ≤ 1 := by
  rw [mask, abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun k _ => ?_
  by_cases hk : k = i
  · simp [hk]
  · rw [Pi.single_eq_of_ne hk, abs_pow, abs_zero]
    exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Coefficient with k copies of the second argument. -/
def M (i j : Fin n) (c : Coefficients n d) (k : ℕ) : ℝ :=
  (∑ α, if (α.val j : ℕ) = k then c α * mask i j α else 0) / d.choose k

theorem M_gap (i j : Fin n) (c e : Coefficients n d) {k : ℕ} (hk : k ≤ d) :
    |M i j c k - M i j e k| ≤ gap c e := by
  have hp : (1 : ℝ) ≤ d.choose k := by exact_mod_cast Nat.choose_pos hk
  unfold M
  rw [← sub_div, abs_div, Nat.abs_cast]
  refine (div_le_self (abs_nonneg _) hp).trans ?_
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => by
    split
    · rw [← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (mask_bound i j α)
    · simp)

theorem M_realizes (hij : i ≠ j) {K : Fin n → Body d} {c : Coefficients n d}
    (h : Realizes K c) {k : ℕ} (hk : k ≤ d) :
    M i j c k = coefficient volume d (K i) (K j) k := by
  let f : Polynomial ℝ := ∑ α, Polynomial.monomial (α.val j : ℕ) (c α * mask i j α)
  let a := coefficient volume d (K i) (K j)
  have he : f = BinarySimplex.univariate d a := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ici_infinite (0 : ℝ)).mono fun t ht => ?_
    have ht' : 0 ≤ t := ht
    let x : Fin n → ℝ := Pi.single i 1
    let y : Fin n → ℝ := Pi.single j t
    have hx : ∀ k, 0 ≤ x k := by intro k; by_cases h : k = i <;> simp [x, h]
    have hy : ∀ k, 0 ≤ y k := by intro k; by_cases h : k = j <;> simp [y, h, ht']
    have hv := h (x + y) (fun k => add_nonneg (hx k) (hy k))
    rw [volumeFunction, weightedSum_add _ x y hx hy, weightedSum_single, weightedSum_single] at hv
    have hr := binary_volume_formula volume (show Module.finrank ℝ (Space d) = d by simp)
      (K i) (K j) zero_le_one ht'
    change f.eval t = (BinarySimplex.univariate d a).eval t
    rw [BinarySimplex.eval_univariate]
    refine Eq.trans ?_ (hv.trans hr)
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_monomial, evaluate]
    refine sum_congr rfl fun α _ => ?_
    rw [← prod_erase_mul _ _ (mem_univ j), mul_assoc]
    have hz : (x + y) j = t := by simp [x, y, hij.symm]
    rw [hz]
    congr 2
    exact prod_congr rfl fun l hl => by simp [x, y, (mem_erase.mp hl).1]
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff k) he
  simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
    BinarySimplex.coeff_univariate _ hk, eq_comm (a := k)] at hc
  unfold M
  rw [hc, mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.choose_pos hk).ne')]

theorem M_criterion (hd : 0 < d) (hij : i ≠ j) {c : Coefficients n d}
    (hc : c ∈ VolumeLocus n d) : Criterion d (M i j c) := by
  obtain ⟨K, h⟩ := hc
  have hh := coefficient_criterion hd (K i) (K j)
  refine ⟨fun k hk => (M_realizes hij h hk).symm ▸ hh.1 k hk, ?_⟩
  intro k l hk hkl hl
  rw [M_realizes hij h (show k - 1 ≤ d by omega), M_realizes hij h (show l + 1 ≤ d by omega),
    M_realizes hij h (show k ≤ d by omega), M_realizes hij h hl.le]
  exact hh.2 k l hk hkl hl

theorem M_corrected (m : ℕ) (h : ℝ) (hij : i ≠ j) {k : ℕ} (hk : k ≤ m + 2) :
    M i j (form m h i j) k = coefficient volume (m + 2) (K₀ m h) (L m h) k +
      if k = 0 then correction m h else 0 := by
  have ha := M_realizes hij (coefficientMap_realizes (pair m h i j)) hk
  rw [pair_left _ _ hij, pair_right _ _ hij] at ha
  rw [← ha]
  unfold M form
  have hs (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x + y else 0) = (if p then x else 0) + (if p then y else 0) := by
    split <;> simp
  simp only [Pi.add_apply, add_mul, hs, sum_add_distrib, add_div]
  congr 1
  rw [sum_eq_single (pureIndex (m + 2) i)]
  · have hm : mask i j (pureIndex (m + 2) i) = 1 := by
      exact prod_eq_one fun l _ => by by_cases hl : l = i <;> simp [hl, pureIndex]
    rw [hm, Pi.single_eq_same]
    by_cases h : k = 0
    · simp [h, pureIndex, hij.symm]
    · simp [h, pureIndex, hij.symm, Ne.symm h]
  · intro α _ hα
    simp [hα]
  · simp

end Papers.HeineShephard.Comparison.Sharp

end
