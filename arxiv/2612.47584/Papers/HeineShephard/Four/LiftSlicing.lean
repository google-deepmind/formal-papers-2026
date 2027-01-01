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

public import Papers.HeineShephard.Four.LiftFrame

/-!
# Integrating the distinguished summand

The projection and the scaling factor come from a single change of variables
for the whole tuple. The bodies in the complementary space may be degenerate.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.QuadraticLift

open ConvexFibers FiberVolume HigherLift

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {d k n : ℕ}

theorem split_bodies (T : Space (d + k) ≃L[ℝ] (E × F) × Space k)
    (K : Body (d + k)) (L : Fin n → Body (d + k))
    (hK : ∀ x ∈ linearHull K, (T x).1.2 = 0)
    (hL : ∀ x ∈ linearHull (∑ i, L i), (T x).2 = 0)
    (h₀ : ∀ i, (0 : Space (d + k)) ∈ L i) :
    ∃ (C : ConvexBody (E × Space k)) (B : Fin n → ConvexBody (E × F)),
      mapBody (insert F) C = mapBody T.toContinuousLinearMap K ∧
      ∀ (x : ℝ) (t : Fin n → ℝ),
        mapBody T.toContinuousLinearMap (x • K + weightedSum L t) =
          x • mapBody (insert F) C + embedBody (∑ i, t i • B i) := by
  let f := T.toContinuousLinearMap
  have ha : ∀ x ∈ mapBody f K, x.1.2 = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hK _ (mem_linearHull hx)
  obtain ⟨C, hC⟩ := compress _ ha
  have hb (i : Fin n) : ∀ x ∈ mapBody f (L i), x.2 = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hL _ (mem_linearHull (body_le_sum_of_zero_mem L h₀ i hx))
  choose B hB using fun i => horizontal _ (hb i)
  refine ⟨C, B, hC, ?_⟩
  intro x t
  have hs : mapBody f (weightedSum L t) = ∑ i, mapBody f (t i • L i) :=
    map_sum (mapBodyHom f) _ _
  have he : embedBody (U := Space k) (∑ i, t i • B i) =
      ∑ i, embedBody (U := Space k) (t i • B i) :=
    map_sum (mapBodyHom (ContinuousLinearMap.inl ℝ (E × F) (Space k))) _ _
  rw [hC, mapBody_add, mapBody_smul, hs, he]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mapBody_smul, ← hB]
  exact (mapBody_smul _ _ _).symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

/-- Volume after adding the dilate of `A` in the first factor. -/
def sliceVolume (D : ConvexBody (E × F)) (A : ConvexBody E) (x : ℝ) : ℝ :=
  volume.real ((D + embedBody (x • A) : ConvexBody (E × F)) : Set (E × F))

theorem sliced_volume (C : ConvexBody (E × Space k)) (D : ConvexBody (E × F))
    {x : ℝ} (hx : 0 < x) :
    volume.real ((x • mapBody (insert F) C + embedBody D :
        ConvexBody ((E × F) × Space k)) : Set ((E × F) × Space k)) =
      x ^ k * ∫ y in projection C, sliceVolume D (fiberBody C y) x := by
  rw [realVolume_scaled_sum_of_pos _ _ hx, projection_insert,
    show finrank ℝ (Space k) = k by simp [Space]]
  congr 1
  apply setIntegral_congr_fun (projection_compact C).measurableSet
  intro y hy
  dsimp only [sliceVolume]
  rw [fiber_insert C hy, add_comm (x • embedBody _) D]
  simp only [embedBody, mapBody_smul]

variable {G H J : (Fin n → ℝ) → ℝ}

/-- The coefficient identity before averaging, with a single common set of fibres. -/
theorem slices (K : Body (d + k)) (L : Fin n → Body (d + k))
    (hK : (0 : Space (d + k)) ∈ K) (hL : ∀ i, (0 : Space (d + k)) ∈ L i)
    (hpos : 0 < bodyVolume (K + ∑ i, L i))
    (h : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → ∀ x : ℝ, 0 ≤ x →
      bodyVolume (x • K + weightedSum L t) = lifted k G H J x t)
    (hV : finrank ℝ (linearHull (∑ i, L i)) ≤ d)
    (hH : finrank ℝ (linearHull K) ≤ finrank ℝ E + k)
    (hd : finrank ℝ E + finrank ℝ F = d) :
    ∃ (C : ConvexBody (E × Space k)) (B : Fin n → ConvexBody (E × F)) (r : ℝ),
      0 < r ∧ 0 < volume.real (projection C) ∧ (0 : E × Space k) ∈ C ∧
      (finrank ℝ (linearHull K) = finrank ℝ E + k → linearHull C = ⊤) ∧
      ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → ∀ x : ℝ, 0 < x →
        G t + x * H t + correction k * x ^ 2 * J t =
          r * ∫ y in projection C, sliceVolume (∑ i, t i • B i) (fiberBody C y) x := by
  have hs : (0 : Space (d + k)) ∈ ∑ i, L i :=
    (mem_sum_body L 0).mpr ⟨fun _ => 0, hL, Finset.sum_const_zero⟩
  have ht := (bodyVolume_pos_iff_linearHull_eq_top (zero_mem_body_add hK hs)).mp hpos
  rw [linearHull_add hK hs] at ht
  obtain ⟨T, ha, hb⟩ := simultaneous_frame _ _ ht hV hH hd
  obtain ⟨C, B, hC, hsum⟩ := split_bodies T K L ha hb hL
  let r : ℝ := LinearFrame.volumeFactor T
  have hr : 0 < r := by exact_mod_cast LinearFrame.volumeFactor_pos T
  have he (t : Fin n → ℝ) (x : ℝ) (hx : 0 < x) :
      bodyVolume (x • K + weightedSum L t) =
        r * (x ^ k * ∫ y in projection C, sliceVolume (∑ i, t i • B i) (fiberBody C y) x) := by
    have hv := LinearFrame.realVolume_eq_factor_mul_image T
      ((x • K + weightedSum L t : Body (d + k)) : Set _)
    change bodyVolume (x • K + weightedSum L t) =
      r * volume.real (mapBody T.toContinuousLinearMap (x • K + weightedSum L t) :
        Set ((E × F) × Space k)) at hv
    rwa [hsum, sliced_volume _ _ hx] at hv
  have hp : 0 < volume.real (projection C) := by
    by_contra! hle
    have hz : volume (projection C) = 0 := by
      by_contra hne
      exact hle.not_gt (ENNReal.toReal_pos hne (projection_compact C).measure_ne_top)
    have h₁ := he (fun _ => 1) 1 zero_lt_one
    rw [one_smul, weightedSum_one, Measure.restrict_eq_zero.mpr hz, integral_zero_measure,
      mul_zero, mul_zero] at h₁
    exact hpos.ne' h₁
  have hc : (0 : E × Space k) ∈ C := by
    have hm : (0 : (E × F) × Space k) ∈ mapBody (insert F) C := by
      rw [hC]
      exact ⟨0, hK, map_zero _⟩
    obtain ⟨⟨a, y⟩, hay, heq⟩ := hm
    change ((a, (0 : F)), y) = ((0, 0), 0) at heq
    cases heq
    exact hay
  refine ⟨C, B, r, hr, hp, hc, compressed_full T K C hC, ?_⟩
  intro t ht' x hx
  have hu := he t x hx
  rw [h _ ht' _ hx.le, lifted, mul_left_comm r (x ^ k)] at hu
  exact mul_left_cancel₀ (pow_pos hx k).ne' hu

end VolumePolynomials.QuadraticLift

end

end

end Papers.HeineShephard
