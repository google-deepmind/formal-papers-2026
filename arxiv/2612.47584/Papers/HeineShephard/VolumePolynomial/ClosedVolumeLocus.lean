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

public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.FiniteBodyApproximation
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.PolynomialCoordinates
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence

namespace Papers.HeineShephard

@[expose] public section DegreeDimension

noncomputable section

/-!
# Degrees and dimensions of every partial Minkowski sum

The support statement is derived from actual volume growth, rather than from
an assumed positivity criterion for mixed volumes. The empty partial sum is
also covered; its value is the point body at zero and its dimension is zero.
-/

open Set Finset MeasureTheory
open scoped BigOperators Pointwise

namespace VolumePolynomials

/-- Minkowski sum restricted to the body indices in I. -/
def partialBodySum {n d : ℕ} (K : Fin n → Body d) (I : Finset (Fin n)) : Body d :=
  ∑ i ∈ I, K i

/-- Total degree of the monomial in the variables indexed by I. -/
def partialExponent {n d : ℕ} (I : Finset (Fin n)) (α : MultiIndex n d) : ℕ :=
  ∑ i ∈ I, (α.val i : ℕ)

/-- Weight t on the chosen subset of indices and weight one elsewhere. -/
def partialWeights {n : ℕ} (I : Finset (Fin n)) (t : ℝ) : Fin n → ℝ :=
  fun i => if i ∈ I then t else 1

theorem partialBodySum_add_compl {n d : ℕ} (K : Fin n → Body d)
    (I : Finset (Fin n)) : partialBodySum K I + partialBodySum K Iᶜ = ∑ i, K i := by
  classical
  exact Finset.sum_add_sum_compl I K

theorem partialWeights_nonneg {n : ℕ} (I : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i, 0 ≤ partialWeights I t i := by
  intro i
  simp only [partialWeights]
  split_ifs <;> positivity

theorem weightedSum_partialWeights {n d : ℕ} (K : Fin n → Body d)
    (I : Finset (Fin n)) (t : ℝ) :
    weightedSum K (partialWeights I t) = t • partialBodySum K I + partialBodySum K Iᶜ := by
  classical
  rw [weightedSum, partialBodySum, partialBodySum, Finset.smul_sum]
  calc
    (∑ i, partialWeights I t i • K i) =
        ∑ i, if i ∈ I then t • K i else K i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ I <;> simp [partialWeights, hi]
    _ = (∑ i ∈ I, t • K i) + ∑ i ∈ Iᶜ, K i := by
      simpa only [Finset.piecewise, Finset.univ_inter, Finset.compl_eq_univ_sdiff] using
        Finset.sum_piecewise (Finset.univ : Finset (Fin n)) I (fun i => t • K i) K

theorem evaluate_partialWeights {n d : ℕ} (c : Coefficients n d)
    (I : Finset (Fin n)) (t : ℝ) :
    evaluate c (partialWeights I t) = ∑ α, c α * t ^ partialExponent I α := by
  classical
  apply Finset.sum_congr rfl
  intro α _
  congr 1
  calc
    (∏ i, partialWeights I t i ^ (α.val i : ℕ)) =
        ∏ i, if i ∈ I then t ^ (α.val i : ℕ) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ I <;> simp [partialWeights, hi]
    _ = ∏ i ∈ I, t ^ (α.val i : ℕ) := by
      exact Fintype.prod_ite_mem I _
    _ = t ^ partialExponent I α := Finset.prod_pow_eq_pow_sum I _ t

theorem Realizes.partial_volume_formula {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (h : Realizes K c) (I : Finset (Fin n))
    {t : ℝ} (ht : 0 ≤ t) :
    bodyVolume (t • partialBodySum K I + partialBodySum K Iᶜ) =
      ∑ α, c α * t ^ partialExponent I α := by
  have hv := h (partialWeights I t) (partialWeights_nonneg I ht)
  rw [evaluate_partialWeights, volumeFunction, weightedSum_partialWeights] at hv
  exact hv.symm

theorem finite_nonnegative_polynomial_growth {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (e : ι → ℕ) (ha : ∀ i, 0 ≤ a i)
    (hpos : 0 < ∑ i, a i) :
    ∃ j, 0 < a j ∧ (∀ i, a i ≠ 0 → e i ≤ e j) ∧
      ∀ t : ℝ, 1 ≤ t →
        a j * t ^ e j ≤ ∑ i, a i * t ^ e i ∧
          (∑ i, a i * t ^ e i) ≤ (∑ i, a i) * t ^ e j := by
  classical
  let S : Finset ι := Finset.univ.filter (fun i => a i ≠ 0)
  have hS : S.Nonempty := by
    by_contra h
    have hz : ∀ i, a i = 0 := by
      intro i
      by_contra hi
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    simp only [hz, Finset.sum_const_zero, lt_self_iff_false] at hpos
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image S e hS
  have hjpos : 0 < a j := lt_of_le_of_ne (ha j)
    (Ne.symm (Finset.mem_filter.mp hj).2)
  have hle (i : ι) (hi : a i ≠ 0) : e i ≤ e j :=
    hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  refine ⟨j, hjpos, hle, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  constructor
  · exact Finset.single_le_sum (fun i _ => mul_nonneg (ha i) (pow_nonneg ht0 _))
      (Finset.mem_univ j)
  · calc
      (∑ i, a i * t ^ e i) ≤ ∑ i, a i * t ^ e j := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : a i = 0
        · simp only [hi, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (hle i hi)) (ha i)
      _ = (∑ i, a i) * t ^ e j := (Finset.sum_mul ..).symm

/-- Lemma 2.2, expressed without a convention for the maximum of an empty
support: a positive coefficient attains the affine dimension, and every other
nonzero coefficient has no larger partial exponent. -/
theorem degree_dimension {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (h : Realizes K c)
    (hfull : 0 < bodyVolume (∑ i, K i)) (I : Finset (Fin n)) :
    ∃ α : MultiIndex n d, 0 < c α ∧
      partialExponent I α = affineDimension (partialBodySum K I) ∧
      ∀ β : MultiIndex n d, c β ≠ 0 →
        partialExponent I β ≤ affineDimension (partialBodySum K I) := by
  have hc : ∀ α, 0 ≤ c α := Realizes.coefficients_nonnegative h
  have hsum : 0 < ∑ α, c α := h.sum_coefficients.symm ▸ hfull
  obtain ⟨α, hα, hmax, hgrowth⟩ := finite_nonnegative_polynomial_growth c
    (partialExponent I) hc hsum
  have hfull' : 0 < bodyVolume (partialBodySum K I + partialBodySum K Iᶜ) := by
    rwa [partialBodySum_add_compl]
  have hdim : affineDimension (partialBodySum K I) = partialExponent I α :=
    affineDimension_eq_of_growth (partialBodySum K I) (partialBodySum K Iᶜ)
      hfull' hα (by
        intro t ht
        rw [Realizes.partial_volume_formula h I (zero_le_one.trans ht)]
        exact hgrowth t ht)
  exact ⟨α, hα, hdim.symm, fun β hβ => (hmax β hβ).trans_eq hdim.symm⟩

/-- The paper's hypothesis of a full-dimensional total body, stated literally
as equality of its affine span with the ambient affine space. -/
theorem degree_dimension_of_affineSpan_eq_top {n d : ℕ} {K : Fin n → Body d} {c : Coefficients n d}
    (h : Realizes K c)
    (hfull : affineSpan ℝ ((∑ i, K i : Body d) : Set (Space d)) = ⊤)
    (I : Finset (Fin n)) (_hI : I.Nonempty) :
    ∃ α : MultiIndex n d, 0 < c α ∧
      partialExponent I α = affineDimension (partialBodySum K I) ∧
      ∀ β : MultiIndex n d, c β ≠ 0 →
        partialExponent I β ≤ affineDimension (partialBodySum K I) := by
  exact degree_dimension h (Iff.mpr (bodyVolume_pos_iff_affineSpan_eq_top _) hfull) I

theorem degree_dimension_eq_of_support_bound {n d m : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (h : Realizes K c) (I : Finset (Fin n))
    (hupper : ∀ β : MultiIndex n d, c β ≠ 0 → partialExponent I β ≤ m)
    (hlower : ∃ α : MultiIndex n d, 0 < c α ∧ partialExponent I α = m) :
    affineDimension (partialBodySum K I) = m := by
  obtain ⟨α, hα, heα⟩ := hlower
  have hc := Realizes.coefficients_nonnegative h
  have hsum : 0 < ∑ β, c β := lt_of_lt_of_le hα
    (Finset.single_le_sum (fun β _ => hc β) (Finset.mem_univ α))
  have hfull : 0 < bodyVolume (∑ i, K i) := h.sum_coefficients ▸ hsum
  obtain ⟨β, hβ, heβ, hmax⟩ := degree_dimension h hfull I
  apply le_antisymm
  · rw [← heβ]
    exact hupper β hβ.ne'
  · rw [← heα]
    exact hmax α hα.ne'

end VolumePolynomials

end
end DegreeDimension

@[expose] public section ClosedVolumeLocus

/-!
# Closedness of the literal volume-polynomial realization locus

The argument includes zero-volume limits. Compactness is used for tuples with
normalized total volume, and geometric monotonicity controls the zero stratum.
No general mixed-volume or coefficient-positivity theorem is assumed.
-/

noncomputable section
open Set MeasureTheory Finset Metric Filter Topology
open scoped Pointwise BigOperators

namespace VolumePolynomials

theorem continuous_coefficientSum (n d : ℕ) :
    Continuous (fun c : Coefficients n d => ∑ α, c α) := by fun_prop

theorem normalized_mem_boundedLocus {d : ℕ} (hd : 0 < d) {R : ℝ}
    (hR : ∀ (n : ℕ) (K : Fin n → Body d) (c : Coefficients n d),
      Realizes K c → (∑ α, c α) = 1 →
      ∃ L : Fin n → Body d, Realizes L c ∧
        ∀ i, (0 : Space d) ∈ L i ∧ (L i : Set (Space d)) ⊆ closedBall 0 R)
    {n : ℕ} {c : Coefficients n d} (hc : c ∈ VolumeLocus n d)
    (hs : 0 < ∑ α, c α) :
    (∑ α, c α)⁻¹ • c ∈ boundedVolumeLocus n d (closedBall 0 R) := by
  have hmem := smul_mem_volumeLocus hd hc (inv_nonneg.mpr hs.le)
  obtain ⟨K, hK⟩ := hmem
  have hsum : ∑ α, ((∑ β, c β)⁻¹ • c) α = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
  obtain ⟨L, hL, hbound⟩ := hR n K _ hK hsum
  exact ⟨L, hbound, hL⟩

/-- The realization locus for arbitrary compact convex bodies is closed in the
full finite-dimensional coefficient space, in every positive dimension. -/
theorem isClosed_volumeLocus (n d : ℕ) (hd : 0 < d) : IsClosed (VolumeLocus n d) := by
  obtain ⟨R, hRpos, hR⟩ := exists_uniform_normalization d hd
  have hcompact := isCompact_boundedVolumeLocus n d (isCompact_closedBall (0 : Space d) R)
  apply IsSeqClosed.isClosed
  intro u c hu huc
  have hsum : Tendsto (fun k => ∑ α, u k α) atTop (𝓝 (∑ α, c α)) :=
    (continuous_coefficientSum n d).continuousAt.tendsto.comp huc
  have hsum_nonneg : 0 ≤ ∑ α, c α := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hsum
    intro k
    obtain ⟨K, hK⟩ := hu k
    exact hK.sum_coefficients_nonneg
  by_cases hs0 : (∑ α, c α) = 0
  · have hc0 : c = 0 := by
      apply coefficients_eq_of_evaluate_nonneg
      intro t ht
      have heval : Tendsto (fun k => evaluate (u k) t) atTop (𝓝 (evaluate c t)) :=
        (continuous_evaluate t).continuousAt.tendsto.comp huc
      have hlow : 0 ≤ evaluate c t := by
        apply le_of_tendsto_of_tendsto' tendsto_const_nhds heval
        intro k
        obtain ⟨K, hK⟩ := hu k
        exact hK.evaluate_nonneg ht
      have hupp : evaluate c t ≤ (1 + ∑ i, t i) ^ d * ∑ α, c α := by
        apply le_of_tendsto_of_tendsto' heval (tendsto_const_nhds.mul hsum)
        intro k
        obtain ⟨K, hK⟩ := hu k
        exact hK.evaluate_le_sum t ht
      rw [hs0, mul_zero] at hupp
      simpa [evaluate] using le_antisymm hupp hlow
    rw [hc0]
    exact zero_mem_volumeLocus hd
  · have hspos : 0 < ∑ α, c α := lt_of_le_of_ne hsum_nonneg (Ne.symm hs0)
    have hevent : ∀ᶠ k in atTop, 0 < ∑ α, u k α := hsum.eventually_const_lt hspos
    have hnorm : Tendsto (fun k => (∑ α, u k α)⁻¹ • u k) atTop
        (𝓝 ((∑ α, c α)⁻¹ • c)) := (hsum.inv₀ hs0).smul huc
    have hnormalized : (∑ α, c α)⁻¹ • c ∈ boundedVolumeLocus n d (closedBall 0 R) := by
      apply hcompact.isClosed.mem_of_tendsto hnorm
      filter_upwards [hevent] with k hk
      exact normalized_mem_boundedLocus hd hR (hu k) hk
    have hmem := smul_mem_volumeLocus hd
      (boundedVolumeLocus_subset n d _ hnormalized) hspos.le
    simpa only [smul_smul, mul_inv_cancel₀ hs0, one_smul] using hmem

end VolumePolynomials

end
end ClosedVolumeLocus

end Papers.HeineShephard
