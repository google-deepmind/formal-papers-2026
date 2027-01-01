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

public import Papers.HeineShephard.Reduction.Dimensions
public import Papers.HeineShephard.VolumePolynomial.Zonoids

/-!
# The zonoid promise at the end of §6.5

The nonhalting instances have realizations by zonoids, even with the
origin-symmetric convention. The planar copies are absolutely convergent
sums of centered segments. Centering the five extra segments changes no
volumes. Multiplication by a power of one variable adds a centered cube in the
complementary space, and the unused variables receive the zero body.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard

open Filter MeasureTheory VolumePolynomials MixedVolume
open MixedVolume.CoefficientCoding
open scoped Topology

/-- An absolutely summable family of centered segments is a zonoid.
The Hausdorff error is at most half the sum of omitted lengths. -/
theorem segmentSeries_isZonoid {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u : ι → E) (hu : Summable fun i => ‖u i‖) :
    (IndexedSeries.segmentSeriesBody u hu).IsZonoid := by
  let v (i : ι) := (1 / 2 : ℝ) • u i
  refine ConvexBody.IsZonoid.of_tendsto
    (l := atTop) (K := fun s : Finset ι => ConvexBody.symmZonotope s v)
    (.of_forall fun s => ConvexBody.isZonoid_symmZonotope s v) ?_
  have hlim : Tendsto (fun s : Finset ι => (1 / 2 : ℝ) *
      ((∑' i, ‖u i‖) - ∑ i ∈ s, ‖u i‖)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      ((tendsto_const_nhds (x := ∑' i, ‖u i‖)).sub hu.hasSum)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hlim
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  have hf' : ‖f‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hf
  have hdiff (i : ι) : 0 ≤ ‖u i‖ - |f (u i)| := by
    rw [sub_nonneg, ← Real.norm_eq_abs]
    exact (f.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hf')
  have hs := SeriesSupport.summable_abs_image f u hu
  have htail := (hu.sub hs).sum_le_tsum s (fun i _ => hdiff i)
  rw [hu.tsum_sub hs, Finset.sum_sub_distrib] at htail
  dsimp only
  rw [ConvexBody.supportFun_symmZonotope, ConvexBody.supportFun_def]
  change |(∑ i ∈ s, |f (v i)|) - BodySupport.support (IndexedSeries.segmentSeriesBody u hu) f| ≤ _
  rw [SeriesSupport.support_series]
  simp only [v, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Finset.mul_sum, ← mul_sub, abs_mul]
  rw [abs_of_nonpos (sub_nonpos.mpr
    (hs.sum_le_tsum s fun i _ => abs_nonneg _))]
  exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

namespace ZonoidRealizable

open Arithmetic

variable {n d : ℕ}

private theorem centered_cube (k : ℕ) :
    ∃ C : Body k, C.IsZonoid ∧ bodyVolume C = 1 := by
  let v (i : Fin k) : Space k := Pi.single i 1
  let C := IndexedSeries.segmentSeriesBody v
    (summable_of_ne_finset_zero (s := Finset.univ) (by simp))
  let a : Space k := fun _ => -(1 / 2)
  have he (t : IndexedSeries.SegmentChoice (Fin k)) (i : Fin k) :
      IndexedSeries.seriesPoint v t i = (t i : ℝ) := by
    simp [IndexedSeries.seriesPoint, tsum_fintype, Finset.sum_apply, v, Pi.single_apply]
  have hc : C = translateBody a (unitCube k) := by
    apply ConvexBody.ext
    ext x
    change x ∈ C ↔ x ∈ translateBody a (unitCube k)
    rw [mem_translateBody]
    change (∃ t, IndexedSeries.seriesPoint v t = x) ↔
      (∀ i, 0 ≤ x i - -(1 / 2)) ∧ ∀ i, x i - -(1 / 2) ≤ 1
    constructor
    · rintro ⟨t, rfl⟩
      constructor <;> intro i <;> rw [he] <;> linarith [(t i).property.1, (t i).property.2]
    · rintro ⟨hl, hr⟩
      exact ⟨fun i => ⟨x i, by constructor <;> linarith [hl i, hr i]⟩, funext (he _)⟩
  exact ⟨C, segmentSeries_isZonoid v _, by rw [hc, bodyVolume_translate, bodyVolume_unitCube]⟩

theorem shift {c : Coefficients n d} (h : ZonoidRealizable c) (hd : 0 < d) (i : Fin n)
    (k : ℕ) : ZonoidRealizable (shifted i k c) := by
  obtain ⟨K, hK, hz⟩ := h
  obtain ⟨C, hC, hc⟩ := centered_cube k
  let B (j : Fin n) := mapBody (ContinuousLinearMap.inl ℝ (Space d) (Space k)) (K j)
  let D := mapBody (ContinuousLinearMap.inr ℝ (Space d) (Space k)) C
  let A (j : Fin n) := B j + if j = i then D else 0
  have ha (j : Fin n) : (A j).IsZonoid := by
    refine ConvexBody.IsZonoid.add (map_zonoid (hz j) _) ?_
    split
    · exact map_zonoid hC _
    · exact ConvexBody.isZonoid_zero
  have hva (t : Fin n → ℝ) (ht : ∀ j, 0 ≤ t j) :
      evaluate (shifted i k c) t = volume.real (mix A t : Set (Space d × Space k)) := by
    dsimp only [A, B, D]
    rw [mix_add_single, mix_map, ← mapBody_smul, complementary_sum, measureReal_def,
      Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    change evaluate (shifted i k c) t = volumeFunction K t * bodyVolume (t i • C)
    rw [evaluate_shifted, hK t ht, bodyVolume_smul _ (ht i), hc, mul_one, mul_comm]
  let T := (LinearEquiv.ofFinrankEq (R := ℝ) (Space d × Space k)
    (Space (d + k)) (by simp [Space])).toContinuousLinearEquiv
  let J : ℝ := LinearFrame.volumeFactor T
  have hj : 0 ≤ J := NNReal.coe_nonneg _
  let r := J ^ ((d + k : ℕ) : ℝ)⁻¹
  have hr : 0 ≤ r := Real.rpow_nonneg hj _
  let L (j : Fin n) := mapBody T.toContinuousLinearMap (A j)
  refine ⟨fun j => r • L j, ?_,
    fun j => (map_zonoid (ha j) T.toContinuousLinearMap).smul_of_nonneg hr⟩
  intro t ht
  rw [hva t ht, LinearFrame.realVolume_eq_factor_mul_image T, volumeFunction,
    weightedSum_smul, bodyVolume_smul _ hr,
    show r ^ (d + k) = J from Real.rpow_inv_natCast_pow hj (by omega)]
  change J * volume.real (T '' (mix A t : Set (Space d × Space k))) =
    J * bodyVolume (mix (fun j => mapBody T.toContinuousLinearMap (A j)) t)
  rw [mix_map]
  rfl

theorem padding {c : Coefficients n d} (h : ZonoidRealizable c) (m : ℕ) :
    ZonoidRealizable (pad m c) := by
  obtain ⟨K, hK, hz⟩ := h
  rw [pad_real]
  refine ⟨_, hK.extraPointBodies m, fun i => ?_⟩
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [extraPointBodies, Fin.addCases_left] using hz j
  · intro j
    simpa only [extraPointBodies, Fin.addCases_right] using
      (ConvexBody.isZonoid_zero : (0 : Body d).IsZonoid)

private theorem centered_spoke (v : P3) : ∃ w : P3, (translateBody w (spoke v)).IsZonoid := by
  refine ⟨-((1 / 2 : ℝ) • v), ?_⟩
  rw [spoke, translate_segmentBody, add_zero,
    show -((1 / 2 : ℝ) • v) + v = (1 / 2 : ℝ) • v by module]
  have h (x : P3) : segmentBody (-x) x = ConvexBody.originSegment x := by
    apply ConvexBody.ext
    rw [coe_segmentBody, ConvexBody.coe_originSegment]
  rw [h]
  exact ConvexBody.isZonoid_originSegment _

/-- The diagram of two planar copies of zonoids, each allowed its own
translation, has a realization by centered zonoids. -/
theorem placement {σ τ : Type} {D : Diagram σ τ ℝ} {Z : σ → K2}
    (u : Fin n ≃ Label σ τ) (hq : 1 ≤ D.q) (h : D.Data Z)
    (hz : ∀ i, ∃ p, (translateBody p (Z i)).IsZonoid) :
    ZonoidRealizable (cubic u D.table) := by
  let A := place Z Z D.label (fun _ => D.q)
  have ha (i : Label σ τ) : ∃ w : P3, (translateBody w (A i)).IsZonoid := by
    cases i with
    | B j =>
      obtain ⟨p, hp⟩ := hz j
      refine ⟨Holonomy.embedXZ p, ?_⟩
      simpa only [A, place, Bplane, mapBody_translate] using map_zonoid hp Holonomy.embedXZ
    | C j =>
      obtain ⟨p, hp⟩ := hz j
      refine ⟨Holonomy.embedXY p, ?_⟩
      simpa only [A, place, Cplane, mapBody_translate] using map_zonoid hp Holonomy.embedXY
    | S _ => exact centered_spoke _
    | I => exact centered_spoke _
  choose w hw using ha
  have hf : D.Fits A := Diagram.placement hq h
  have ht : bodyTable A = D.table := funext fun i => funext fun j => funext fun k => hf i j k
  rw [← ht]
  have hr : Realizes (A ∘ u) (cubic u (bodyTable A)) := fun t ht => evaluate_bodyTable dim3 u A t ht
  exact ⟨_, hr.translate (w ∘ u), fun i => hw _⟩

end ZonoidRealizable

end Papers.HeineShephard
end
