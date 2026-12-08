/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.BlockDeterminant
public import Papers.arxiv_2611_30220.AncillaLogRemainder
public import Papers.arxiv_2611_30220.AncillaKernelBound
import all Papers.arxiv_2611_30220.AncillaLogRemainder
import all Papers.arxiv_2611_30220.AncillaKernelBound

/-! The purity-dependent integrable majorant used in Appendix C. -/
public section
noncomputable section
open Matrix Finset Real
open scoped BigOperators ComplexOrder MatrixOrder
namespace Papers.arxiv_2611_30220.AncillaLimit
open Papers.arxiv_2611_30220.DeterminantComparison
open Papers.arxiv_2611_30220.ConditionalContinuity

private theorem log_factor_bounds {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let K : ℝ := (k+1 : ℕ); -t ≤ log (replicatedFactor w k t) ∧
      log (replicatedFactor w k t) ≤ -t + t^2*(∑ i, w i^2)/(2*K) := by
  let K : ℝ := (k+1 : ℕ)
  have hK : 0 < K := by dsimp [K]; positivity
  let u := fun i ↦ t*w i/K
  have hu i : 0 ≤ u i := div_nonneg (mul_nonneg ht (hw i)) hK.le
  have hpos (i : I) (_ : i ∈ Finset.univ) : 1+u i ≠ 0 := by linarith [hu i]
  have hL : log (replicatedFactor w k t) = -K*∑ i, log (1+u i) := by
    change log ((∏ i, (1+u i))⁻¹^(k+1)) = _
    simp only [log_pow,log_inv,log_prod hpos, mul_neg, neg_mul, K]
  have hsum : ∑ i, u i = t/K := by simp [u, ← Finset.sum_div, ← Finset.mul_sum,sw]
  have hsquare : ∑ i, (u i)^2 = (t^2/K^2) * ∑ i, w i^2 := by
    simp only [u, div_pow,mul_pow, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hupper := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦
    show log (1+u i) ≤ u i by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1+u i by linarith [hu i])
      linarith)
  have hlower := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ ↦ show u i-(u i)^2/2 ≤ log (1+u i) by linarith [(log_quadratic_error (hu i)).1])
  rw [hsum] at hupper
  rw [Finset.sum_sub_distrib, hsum, ← Finset.sum_div, hsquare] at hlower
  dsimp only
  rw [hL]
  change -t ≤ -K*_ ∧ -K*_ ≤ -t+t^2*_/ (2*K)
  have a := mul_le_mul_of_nonneg_left hupper hK.le
  have b := mul_le_mul_of_nonneg_left hlower hK.le
  field_simp [hK.ne'] at a b ⊢
  constructor <;> nlinarith

private theorem factor_envelope {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    0 < replicatedFactor w k t ∧ replicatedFactor w k t ≤ 1 / (1 + t / 2) ^ 2 := by
  let n := k+1
  have hK : 0 < (n:ℝ) := by dsimp [n]; positivity
  let u (i : I) := t*w i/(n:ℝ)
  have hu (i : I) : 0 ≤ u i := by dsimp [u]; positivity [hw i]
  have hp : 0 < ∏ i, (1+u i) := Finset.prod_pos (fun i _ ↦ by linarith [hu i])
  have hs : ∑ i, u i = t/n := by simp [u, ← Finset.sum_div,← Finset.mul_sum,sw]
  have hb := sum_le_product Finset.univ u hu
  rw [hs] at hb
  have hlarge : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by dsimp [n]; omega)
  have hx : 0 < 1+t/(n:ℝ) := by positivity
  have hhalf := one_add_mul_self_le_rpow_one_add (s:=t/n) (p:=(n:ℝ)/2)
    (by linarith [div_pos ht hK]) (by linarith)
  rw [show (n:ℝ)/2*(t/n) = t/2 by field_simp] at hhalf
  have hsq := pow_le_pow_left₀ (show 0 ≤ 1+t/2 by linarith) hhalf 2
  rw [← Real.rpow_natCast (_ ^ (_/2:ℝ)) 2, ← Real.rpow_mul hx.le] at hsq
  norm_num at hsq
  have h := hsq.trans (pow_le_pow_left₀ hx.le hb n)
  change 0 < (∏ i, (1+u i))⁻¹^n ∧ (∏ i, (1+u i))⁻¹^n ≤ _
  rw [inv_pow]
  exact ⟨inv_pos.mpr (pow_pos hp _), by
    rw [one_div]
    exact inv_anti₀ (sq_pos_of_pos (by linarith)) h⟩

/-- Difference of replicated determinant factors under the determinant ordering. -/
theorem purity_majorant_spectral {I J : Type*} [Fintype I] [Fintype J] (w : I → ℝ) (v : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) (sw : ∑ i, w i = 1) (sv : ∑ j, v j = 1)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (ho : replicatedFactor v k t ≤ replicatedFactor w k t) :
    let K : ℝ := (k+1 : ℕ)
    0 ≤ K*(replicatedFactor w k t-replicatedFactor v k t)/t^2 ∧
      K*(replicatedFactor w k t-replicatedFactor v k t)/t^2 ≤
        (∑ i, w i^2)/2 * (1/(1+t/2)^2) := by
  let A := replicatedFactor w k t
  let B := replicatedFactor v k t
  let K : ℝ := (k+1 : ℕ)
  let P := ∑ i, w i^2
  have hK : 0 < K := by dsimp [K]; positivity
  have hp : 0 ≤ P := Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
  have ha := factor_envelope w hw sw hk ht
  have hb := factor_envelope v hv sv hk ht
  have h := Real.log_le_sub_one_of_pos (div_pos hb.1 ha.1)
  rw [Real.log_div hb.1.ne' ha.1.ne'] at h
  change log B-log A ≤ B/A-1 at h
  have hmul := mul_le_mul_of_nonneg_right h ha.1.le
  have hba : (B/A-1)*A = B-A := by field_simp [show A ≠ 0 from ha.1.ne']
  rw [hba] at hmul
  have hd : log A - log B ≤ t^2*P/(2*K) := by
    linarith [(log_factor_bounds w hw sw k ht.le).2, (log_factor_bounds v hv sv k ht.le).1]
  have hh := mul_le_mul_of_nonneg_right hd ha.1.le
  have hdiff : A-B ≤ (t^2*P/(2*K))*A := by nlinarith
  change 0 ≤ K*(A-B)/t^2 ∧ K*(A-B)/t^2 ≤ _
  refine ⟨div_nonneg (mul_nonneg hK.le (sub_nonneg.mpr ho)) (sq_nonneg _), ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left ha.2 (div_nonneg hp (by norm_num)))
  apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
  have hh' := mul_le_mul_of_nonneg_left hdiff hK.le
  field_simp [hK.ne'] at hh'
  nlinarith

end Papers.arxiv_2611_30220.AncillaLimit
