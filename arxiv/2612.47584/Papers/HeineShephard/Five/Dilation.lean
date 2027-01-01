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

public import Papers.HeineShephard.Five.Levels

/-!
# Common dilation of comparison witnesses

Scale the vector attached to a monomial of degree k by the kth power
of the dilation. This preserves the identity simultaneously for all
test polytopes.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials CoeffSpace
open scoped Pointwise

variable {n d s : ℕ} {K : Fin n → Body d} {c : Coefficients n d} {Q : Fan d}

theorem weight_dilate (r : ℝ) (x : Fin n → ℝ) (α : MultiIndex n d) :
    weight (r • x) α = r ^ d * weight x α := by
  simp only [weight, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, α.property]

theorem evaluate_dilate (r : ℝ) (x : Fin n → ℝ) (c : Coefficients n d) :
    evaluate c (r • x) = evaluate (r ^ d • c) x := by
  rw [evaluate_smul, evaluate, evaluate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  change c α * weight (r • x) α = _
  rw [weight_dilate, mul_left_comm]
  rfl

theorem HasComparison.dilate (h : HasComparison Q K c) {r : ℝ} (hr : 0 ≤ r) :
    HasComparison Q (fun i => r • K i) (r ^ d • c) := by
  obtain ⟨A, hA, he⟩ := h
  let B : Atoms Q n := fun F α i => r ^ (F.j - 1) • A F α i
  refine ⟨B, fun F α i => F.smul_mem (hA F α i) (pow_nonneg hr _), fun x hx P hp => ?_⟩
  have ht : ∀ i, 0 ≤ (r • x) i := fun i => mul_nonneg hr (hx i)
  have hy : weightedSum K (r • x) = weightedSum (fun i => r • K i) x := by
    rw [weightedSum_smul, weightedSum, weightedSum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_smul r (x i) (K i)).symm
  rw [← evaluate_dilate, he _ ht P hp]
  refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun α _ => ?_
  simp only [B, hy, weight_dilate, supportGap_smul _ _ _ (pow_nonneg hr _), ← Finset.mul_sum]
  ring

theorem InnerCube.dilate (h : InnerCube K) {r : ℝ} (hr : 0 ≤ r) :
    InnerCube (fun i => r • K i) := by
  unfold InnerCube
  rw [← Finset.smul_sum, widthSum_smul _ hr, ← smul_smul, smul_comm _ r]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

theorem normalized_level (hd : 0 < d) {hs : 0 < s} (h0 : ∀ i, (0 : Space d) ∈ K i)
    (hi : InnerCube K) (h : HasComparison (gridFan d hs) K c) (hc : ∀ α, 0 ≤ c α)
    (hp : 0 < ∑ α, c α) : (∑ α, c α)⁻¹ • c ∈ level n d hs := by
  let r := (∑ α, c α)⁻¹ ^ ((d : ℝ)⁻¹)
  have hr : 0 ≤ r := Real.rpow_nonneg (inv_nonneg.mpr hp.le) _
  have he : r ^ d = (∑ α, c α)⁻¹ :=
    Real.rpow_inv_natCast_pow (inv_nonneg.mpr hp.le) hd.ne'
  refine ⟨fun i => r • K i, ⟨fun α => mul_nonneg (inv_nonneg.mpr hp.le) (hc α), ?_⟩,
    fun i => ⟨0, h0 i, smul_zero _⟩, hi.dilate hr, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hp.ne']
  · exact he ▸ h.dilate hr

end Papers.HeineShephard.Comparison

end
