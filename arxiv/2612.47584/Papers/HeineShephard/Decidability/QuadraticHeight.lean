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

public import Papers.HeineShephard.Effective.CoRE

/-!
# Integral separating quadratics

The entries of a matrix encode a homogeneous quadratic. The height counts a
mixed monomial only once, so its coefficient is the sum of two entries.
After clearing denominators, negativity gives a gap of at least one.
-/

@[expose] public section

namespace Papers.HeineShephard.Height

open VolumePolynomials Finset

variable {ι : Type} {n d : ℕ}

/-- A common denominator must be positive, also for the zero vector. -/
def Clears (c : ι → ℚ) (D : ℕ) : Prop :=
  0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ) * c i = z

theorem exists_clears [Finite ι] (c : ι → ℚ) : ∃ D, Clears c D := by
  let := Fintype.ofFinite ι
  refine ⟨∏ i, (c i).den, prod_pos (fun i _ => (c i).den_pos), ?_⟩
  intro i
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun j => (c j).den) (mem_univ i)
  refine ⟨(k : ℤ) * (c i).num, ?_⟩
  rw [hk, Nat.cast_mul, mul_comm _ (k : ℚ), mul_assoc, Rat.den_mul_eq_num]
  norm_cast

/-- The least common denominator H(c) in §6.6. -/
noncomputable def denominator [Finite ι] (c : ι → ℚ) : ℕ := by
  classical
  exact Nat.find (exists_clears c)

theorem clears_denominator [Finite ι] (c : ι → ℚ) : Clears c (denominator c) := by
  classical
  exact Nat.find_spec (exists_clears c)

theorem denominator_min [Finite ι] {c : ι → ℚ} {D : ℕ} (h : Clears c D) : denominator c ≤ D := by
  classical
  exact Nat.find_min' (exists_clears c) h

variable [Fintype ι]

/-- Evaluate an integer quadratic in real coordinates. -/
def form (A : ι → ι → ℤ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j : ℝ) * x i * x j

/-- The bound on the coefficients after collecting like monomials. -/
def HeightLE (A : ι → ι → ℤ) (M : ℕ) : Prop :=
  (∀ i, |A i i| ≤ (M : ℤ)) ∧ ∀ i j, i ≠ j → |A i j + A j i| ≤ (M : ℤ)

/-- Strict separation at a given rational point, global validity on the cone. -/
def Separates (c : MultiIndex n d → ℚ) (A : MultiIndex n d → MultiIndex n d → ℤ) : Prop :=
  (∀ x ∈ VolumeLocus n d, 0 ≤ form A x) ∧ form A (fun i => (c i : ℝ)) < 0

/-- The integer separator exists, with no prescribed bound on its height. -/
theorem exists_separator (hd : 0 < d) {c : MultiIndex n d → ℚ} (hc : ∀ i, 0 ≤ c i)
    (hout : (fun i => (c i : ℝ)) ∉ VolumeLocus n d) : ∃ A, Separates c A := by
  have hn : ∀ i, 0 ≤ (c i : ℝ) := fun i => by exact_mod_cast hc i
  rw [Main.volumeLocus_iff_countableQuadratics n d hd, not_and] at hout
  obtain ⟨k, hk⟩ := not_forall.mp (hout hn)
  let a := Main.volumeInequalityMatrix n d k
  obtain ⟨D, hD, h⟩ := exists_clears (fun p : MultiIndex n d × MultiIndex n d => a p.1 p.2)
  choose z hz using h
  let A (i j : MultiIndex n d) := z (i, j)
  have he (x : Coefficients n d) :
      form A x = (D : ℝ) * ∑ i, ∑ j, (a i j : ℝ) * x i * x j := by
    simp only [form, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hij : (D : ℝ) * (a i j : ℝ) = (A i j : ℝ) := by exact_mod_cast hz (i, j)
    rw [← hij, mul_assoc, mul_assoc, mul_assoc]
  have hp : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨A, fun x hx => ?_, ?_⟩
  · rw [he]
    exact mul_nonneg hp.le (((Main.volumeLocus_iff_countableQuadratics n d hd x).mp hx).2 k)
  · rw [he]
    exact mul_neg_of_pos_of_neg hp (lt_of_not_ge hk)

/-- Multiplication by the squared common denominator yields a negative integer. -/
theorem negative_gap {c : ι → ℚ} {D : ℕ} (hD : Clears c D) {A : ι → ι → ℤ}
    (h : form A (fun i => (c i : ℝ)) < 0) :
    (D : ℝ) ^ 2 * form A (fun i => (c i : ℝ)) ≤ -1 := by
  choose z hz using hD.2
  let m := ∑ i, ∑ j, A i j * z i * z j
  have he : (D : ℝ) ^ 2 * form A (fun i => (c i : ℝ)) = (m : ℝ) := by
    have hz' (i : ι) : (D : ℝ) * (c i : ℝ) = (z i : ℝ) := by exact_mod_cast hz i
    simp only [form, m, mul_sum, Int.cast_sum, Int.cast_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← hz' i, ← hz' j]
    ring
  have hp : (0 : ℝ) < D := by exact_mod_cast hD.1
  have hm : (m : ℝ) < 0 := he ▸ mul_neg_of_pos_of_neg (sq_pos_of_pos hp) h
  have hm' : m < 0 := by exact_mod_cast hm
  rw [he]
  exact_mod_cast (show m ≤ -1 by omega)

private theorem twice_form (A : ι → ι → ℤ) (x : ι → ℝ) :
    2 * form A x = ∑ i, ∑ j, ((A i j : ℝ) + A j i) * (x i * x j) := by
  rw [two_mul, form]
  conv_lhs =>
    rhs
    rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

omit [Fintype ι] in
private theorem symm_bound {A : ι → ι → ℤ} {M : ℕ} (h : HeightLE A M) (i j : ι) :
    |(A i j : ℝ) + A j i| ≤ 2 * M := by
  by_cases he : i = j
  · subst j
    rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.1 i) (by norm_num)
  · have hb : |(A i j : ℝ) + A j i| ≤ (M : ℝ) := by exact_mod_cast h.2 i j he
    linarith [Nat.cast_nonneg (α := ℝ) M]

/-- An ℓ¹ estimate valid also when the second vector lies off the simplex. -/
theorem difference_bound {A : ι → ι → ℤ} {M : ℕ} (h : HeightLE A M)
    {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    |form A x - form A y| ≤ (M : ℝ) * ((∑ i, x i) + ∑ i, y i) * ∑ i, |x i - y i| := by
  have hp (i j : ι) : |x i * x j - y i * y j| ≤
      x i * |x j - y j| + |x i - y i| * y j := by
    rw [show x i * x j - y i * y j = x i * (x j - y j) + (x i - y i) * y j by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (hx i), abs_of_nonneg (hy j)]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  calc
    _ = |∑ i, ∑ j, ((A i j : ℝ) + A j i) * (x i * x j - y i * y j)| := by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, mul_sub,
        twice_form, twice_form]
      simp only [← sum_sub_distrib, mul_sub]
    _ ≤ ∑ i, ∑ j, 2 * (M : ℝ) * (x i * |x j - y j| + |x i - y i| * y j) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul (symm_bound h i j) (hp i j) (abs_nonneg _) (by positivity)
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib, ← sum_mul]
      ring

/-- On the simplex this is precisely the distance estimate in Corollary 6.5,
multiplied through by the denominator to include M = 0. -/
theorem distance_gap {c : MultiIndex n d → ℚ} (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1)
    {A : MultiIndex n d → MultiIndex n d → ℤ} {M : ℕ} (h : HeightLE A M)
    (hsep : Separates c A) {x : Coefficients n d} (hx : x ∈ VolumeLocus n d)
    (ht : ∑ i, x i = 1) :
    1 ≤ 2 * (M : ℝ) * (denominator c : ℝ) ^ 2 * ∑ i, |x i - c i| := by
  have hx' := hsep.1 x hx
  obtain ⟨K, hK⟩ := hx
  have hb := difference_bound h hK.coefficients_nonnegative
    (show ∀ i, 0 ≤ (c i : ℝ) from fun i => by exact_mod_cast hc i)
  rw [ht, show ∑ i, (c i : ℝ) = 1 by exact_mod_cast hs] at hb
  have hgap := negative_gap (clears_denominator c) hsep.2
  have he := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) (sq_nonneg (denominator c : ℝ))
  linarith [mul_nonneg (sq_nonneg (denominator c : ℝ)) hx']

end Papers.HeineShephard.Height
