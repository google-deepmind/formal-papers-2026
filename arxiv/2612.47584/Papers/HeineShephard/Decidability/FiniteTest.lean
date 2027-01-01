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

public import Papers.HeineShephard.Decidability.QuadraticHeight

/-!
# A finite test at a putative height bound

The rational coefficient nets cover a bounded slice of the cone, including
the unit simplex section after normalization. A point close to a net vector
need not have sum exactly one. This is why the estimate below allows sum two.
-/

@[expose] public section

namespace Papers.HeineShephard.Height

open VolumePolynomials VolumePolynomials.QuadraticSeparation
open VolumePolynomials.RationalCoefficientNets Filter Finset
open scoped Topology

variable {n d : ℕ}

/-- An explicit bound on the ℓ¹ error used to decide the test at step k. -/
def budget (n d k : ℕ) : ℚ := Fintype.card (MultiIndex n d) * (3 * netError n d d k)

/-- The first comparison bounds the sum of coefficients. The second makes
the quadratic evaluation error smaller than the integrality gap. -/
def Fine (n d M D k : ℕ) : Prop :=
  budget n d k < 1 ∧ 3 * (M : ℚ) * (D : ℚ) ^ 2 * budget n d k < 1

theorem exists_fine (n d M D : ℕ) : ∃ k, Fine n d M D k := by
  have ht : Tendsto (fun k => (budget n d k : ℝ)) atTop (𝓝 0) := by
    have h := ((model n d d).error_tendsto.const_mul 3).const_mul
      (Fintype.card (MultiIndex n d) : ℝ)
    simpa only [model, budget, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, mul_zero] using h
  have hu := ht.const_mul (3 * (M : ℝ) * (D : ℝ) ^ 2)
  rw [mul_zero] at hu
  obtain ⟨k, h, h'⟩ := ((ht.eventually (gt_mem_nhds zero_lt_one)).and
    (hu.eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨k, by exact_mod_cast h, by exact_mod_cast h'⟩

private theorem error_pos (n d k : ℕ) : 0 < (model n d d).error k := by
  change 0 < netError n d d k
  exact mul_pos (mul_pos (by positivity) (coordinateBudget_pos n d d)) (samplingTolerance_pos k)

/-- When this particular ball fails the finite admission test, the center
is within three net errors of an actual point of the bounded target. -/
theorem near_of_not_admitted (a : MultiIndex n d → ℚ) (k : ℕ)
    (h : ¬(model n d d).Admitted a (netError n d d k) k) :
    ∃ x ∈ VolumeLocus n d, ∑ i, |x i - a i| ≤ (budget n d k : ℝ) := by
  let T := model n d d
  change ¬T.Admitted a (T.error k) k at h
  rw [Model.Admitted, not_and] at h
  have hf := h (error_pos n d k)
  push Not at hf
  obtain ⟨q, hq, he⟩ := hf
  obtain ⟨y, hy, hqy⟩ := T.net_near k q hq
  have hp : (0 : ℝ) < T.error k := by exact_mod_cast error_pos n d k
  have hdist : dist (ofRat a) (ofRat q) ≤ (T.error k : ℝ) + T.error k := by
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [dist_ofRat_sq]
    exact_mod_cast he
  have hnear : dist y (ofRat a) ≤ 3 * (T.error k : ℝ) := by
    rw [dist_comm]
    linarith [dist_triangle (ofRat a) (ofRat q) y]
  obtain ⟨x, ⟨K, _, hK⟩, rfl⟩ := hy
  refine ⟨x, ⟨K, hK⟩, ?_⟩
  calc
    _ ≤ ∑ _i : MultiIndex n d, 3 * (T.error k : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [← Real.dist_eq]
      exact (PiLp.dist_apply_le _ _ i).trans hnear
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, budget, T, model, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_ofNat]

/-- A separator at the proposed height compels admission of this ball. -/
theorem admitted_of_separator {c : MultiIndex n d → ℚ} (hc : ∀ i, 0 ≤ c i)
    (hs : ∑ i, c i = 1) {A : MultiIndex n d → MultiIndex n d → ℤ}
    {M k : ℕ} (h : HeightLE A M) (hsep : Separates c A)
    (hf : Fine n d M (denominator c) k) :
    (model n d d).Admitted c (netError n d d k) k := by
  by_contra hno
  obtain ⟨x, hx, hb⟩ := near_of_not_admitted c k hno
  have h₁ : (budget n d k : ℝ) < 1 := by exact_mod_cast hf.1
  have h₂ : 3 * (M : ℝ) * (denominator c : ℝ) ^ 2 * (budget n d k : ℝ) < 1 := by
    exact_mod_cast hf.2
  have hs' : ∑ i, (c i : ℝ) = 1 := by exact_mod_cast hs
  have ht : ∑ i, x i ≤ 2 := by
    have ha := sum_le_sum (s := univ) (fun i _ => le_abs_self (x i - (c i : ℝ)))
    rw [sum_sub_distrib, hs'] at ha
    linarith
  have hvalid := hsep.1 x hx
  obtain ⟨_, hK⟩ := hx
  have hdiff := difference_bound h hK.coefficients_nonnegative
    (show ∀ i, 0 ≤ (c i : ℝ) from fun i => by exact_mod_cast hc i)
  rw [hs'] at hdiff
  have he : form A x - form A (fun i => (c i : ℝ)) ≤ 3 * (M : ℝ) * (budget n d k : ℝ) := by
    apply ((le_abs_self _).trans hdiff).trans
    rw [mul_comm 3 (M : ℝ)]
    gcongr
    linarith
  have hgap := negative_gap (clears_denominator c) hsep.2
  have hp := sq_nonneg (denominator c : ℝ)
  linarith [mul_nonneg hp hvalid, mul_le_mul_of_nonneg_left he hp]

/-- The converse uses the geometric normalization of a realizing tuple. -/
theorem not_admitted_of_mem (hd : 0 < d) {c : MultiIndex n d → ℚ}
    (hs : ∑ i, c i = 1) (hx : (fun i => (c i : ℝ)) ∈ VolumeLocus n d) (k : ℕ) :
    ¬(model n d d).Admitted c (netError n d d k) k := by
  intro ha
  have hs' : ∑ i, (c i : ℝ) = 1 := by exact_mod_cast hs
  have hy : ofRat c ∈ (model n d d).target := by
    refine ⟨_, ?_, rfl⟩
    have hb := normalized_mem_explicit_boundedLocus hd hx (by rw [hs']; exact zero_lt_one)
    simpa only [hs', inv_one, one_smul] using hb
  have he := (model n d d).admitted_separates ha hy
  rw [dist_self] at he
  exact he.not_ge (by exact_mod_cast ha.1.le)

end Papers.HeineShephard.Height
