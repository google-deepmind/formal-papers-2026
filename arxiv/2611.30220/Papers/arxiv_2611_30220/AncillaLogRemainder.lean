/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.AncillaReplicatedFactor

/-! A finite-dimension error estimate for the logarithm expansion in Appendix C. -/
public section
noncomputable section
open Set
open scoped BigOperators

namespace Papers.arxiv_2611_30220.AncillaLimit

private theorem nonneg_from_zero {f d : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → HasDerivAt f (d x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ d x)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hpos x (interior_subset hx))
  simpa only [h0] using hm (le_refl 0 : (0 : ℝ) ∈ Ici 0) hu hu

/-- The quadratic Taylor remainder of the logarithm lies between zero and the cubic bound. -/
theorem log_quadratic_error {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.log (1+u) - u + u^2/2 ∧ Real.log (1+u) - u + u^2/2 ≤ u^3/3 := by
  let R := fun x : ℝ ↦ Real.log (1+x) - x + x^2/2
  have hR (x : ℝ) (hx : 0 ≤ x) : HasDerivAt R (x^2/(1+x)) x := by
    have hn : 0 < 1+x := by linarith
    have hlog := ((hasDerivAt_id x).const_add 1).log hn.ne'
    apply ((hlog.sub (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
    simp only [id_eq]
    field_simp
    ring
  have hbase : R 0 = 0 := by simp [R]
  refine ⟨nonneg_from_zero hbase hR (fun x hx ↦ by positivity) hu, ?_⟩
  apply sub_nonneg.mp
  apply nonneg_from_zero (f := fun x ↦ x^3/3 - R x) (d :=
    fun x ↦ x^3/(1+x)) (by simp [hbase]) _ _ hu
  · intro x hx
    have hn : 0 < 1+x := by linarith
    apply (((hasDerivAt_pow 3 x).div_const 3).sub (hR x hx)).congr_deriv
    field_simp
    ring
  · intro x hx
    positivity

/-- For every ancillary dimension K=k+1 and every t≥0 the absolute error in the
quadratic expansion of log L is at most t³/(3K²), including for singular spectra. -/
theorem replicatedFactor_log_remainder {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let K : ℝ := (k+1 : ℕ)
    |Real.log (replicatedFactor w k t) + t - t^2*(∑ i, w i^2)/(2*K)| ≤ t^3/(3*K^2) := by
  let K : ℝ := (k+1 : ℕ)
  let a := t/K
  let u := fun i ↦ a*w i
  let R := fun i ↦ Real.log (1+u i) - u i + u i^2/2
  have hK : 0 < K := by dsimp [K]; positivity
  have ha : 0 ≤ a := div_nonneg ht hK.le
  have hu i : 0 ≤ u i := mul_nonneg ha (hw i)
  have he i : 0 ≤ R i ∧ R i ≤ u i^3/3 := log_quadratic_error (hu i)
  have hsp : ∑ i, u i = a := by simp [u, ← Finset.mul_sum, hs]
  have hsq : ∑ i, u i^2/2 = a^2*(∑ i, w i^2)/2 := by
    simp only [u, mul_pow, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  have hcube : ∑ i, w i^3 ≤ 1 := by
    rw [← hs]
    apply Finset.sum_le_sum
    intro i _
    have hi : w i ≤ 1 := hs ▸ Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i)
    calc
      w i^3 = (w i)^2 * w i := by ring
      _ ≤ 1 * w i := mul_le_mul_of_nonneg_right
        (by simpa only [one_pow] using pow_le_pow_left₀ (hw i) hi 2) (hw i)
      _ = _ := one_mul _
  have htotal : ∑ i, R i ≤ a^3/3 := calc
    _ ≤ ∑ i, u i^3/3 := Finset.sum_le_sum (fun i _ ↦ (he i).2)
    _ = a^3 * (∑ i, w i^3)/3 := by
      simp only [u, mul_pow, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by simpa using div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube
      (pow_nonneg ha 3)) (by norm_num : (0 : ℝ) ≤ 3)
  have hf : Real.log (replicatedFactor w k t) = -K * ∑ i, Real.log (1+u i) := by
    have hvec (i) : t * w i / K = u i := by dsimp [u,a]; ring
    change Real.log ((∏ i, (1+t*w i/K))⁻¹ ^ (k+1)) = _
    have hn (i : I) (_ : i ∈ Finset.univ) : 1+u i ≠ 0 := by have := hu i; positivity
    simp only [hvec, Real.log_pow, Real.log_inv, Real.log_prod hn, mul_neg, neg_mul, K]
  have hR : ∑ i, R i = (∑ i, Real.log (1+u i)) - a + a^2*(∑ i, w i^2)/2 := by
    simp only [R, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsp, hsq]
  have hsumpos : 0 ≤ ∑ i, R i := Finset.sum_nonneg (fun i _ ↦ (he i).1)
  change |Real.log (replicatedFactor w k t) + t - t^2*(∑ i, w i^2)/(2*K)| ≤ t^3/(3*K^2)
  rw [hf, show -K*(∑ i, Real.log (1+u i)) + t - t^2*(∑ i, w i^2)/(2*K)
      = -(K*∑ i, R i) by rw [hR]; dsimp [a]; field_simp; ring, abs_neg,
    abs_of_nonneg (mul_nonneg hK.le hsumpos)]
  calc
    _ ≤ K*(a^3/3) := mul_le_mul_of_nonneg_left htotal hK.le
    _ = _ := by dsimp [a]; field_simp

end Papers.arxiv_2611_30220.AncillaLimit
