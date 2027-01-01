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

public import Papers.HeineShephard.Five.CubicBox
public import Papers.HeineShephard.Five.TriangleProjection
public import Papers.HeineShephard.VolumePolynomial.CoefficientModulus

/-!
# Reduction to three planar sets in §5.6

A linear projection with small coordinate displacement changes each
coefficient by at most a fixed multiple of this displacement. The terms of
partial degree two in the cubic exclude every sufficiently close projection
onto a line. Each body therefore contains a triangle whose projected area
is bounded below. The pure coefficients bound the volumes from above, so
projecting onto the planes of these triangles costs only O(1/s).
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials VolumePolynomials.SectionFour Approximation

private theorem projection_stability :
    ∃ D : ℝ, 0 < D ∧ ∀ {K : Fin 3 → Body 3}, (∀ i, ∀ z ∈ K i, ∀ k, |z k| ≤ 54) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε * D ≤ 1 → ∀ f : Fin 3 → Space 3 →L[ℝ] Space 3,
      (∀ i, ∀ z ∈ K i, ∀ k, |z k - f i z k| ≤ ε) →
      ∀ α, |coefficientMap (fun i => mapBody (f i) (K i)) α - coefficientMap K α| ≤ ε * D := by
  let T : ℝ := interpolationWeightBound 3 3
  let M : ℝ := coefficientModulus 3 3 55
  let D := 1 + |T| + |M|
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro K hK ε hε hsmall f hf α
  have ht : T ≤ D := (le_abs_self T).trans (by unfold D; linarith [abs_nonneg M])
  have hm : M ≤ D := (le_abs_self M).trans (by unfold D; linarith [abs_nonneg T])
  have h1 : ε ≤ 1 := by
    have hu : 1 ≤ D := by unfold D; linarith [abs_nonneg T, abs_nonneg M]
    exact (le_mul_of_one_le_right hε hu).trans hsmall
  let L : Fin 3 → Body 3 := fun i => mapBody (f i) (K i)
  have he (i) (z) (hz : z ∈ K i) : dist z (f i z) ≤ ε := by
    apply (dist_pi_le_iff hε).mpr
    intro k
    rw [Real.dist_eq]
    exact hf i z hz k
  have hd (i) : dist (K i) (L i) ≤ ε := by
    rw [← ConvexBody.hausdorffDist_coe]
    apply Metric.hausdorffDist_le_of_mem_dist hε
    · exact fun z hz => ⟨f i z, ⟨z, hz, rfl⟩, he i z hz⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz, (dist_comm _ _).trans_le (he i z hz)⟩
  rw [abs_sub_comm]
  refine le_trans ((coefficientMap_realizes K).coefficient_sub_le_of_dist_le
    (coefficientMap_realizes L) 55 (by norm_num) ?_ ?_ hε
      ((mul_le_mul_of_nonneg_left ht hε).trans hsmall) hd α)
    (mul_le_mul_of_nonneg_left hm hε)
  · intro i z hz
    constructor <;> intro k <;> norm_num <;> linarith [(abs_le.mp (hK i z hz k)).1,
      (abs_le.mp (hK i z hz k)).2]
  · rintro i _ ⟨z, hz, rfl⟩
    constructor <;> intro k <;> norm_num <;>
      linarith [(abs_le.mp (hK i z hz k)).1, (abs_le.mp (hK i z hz k)).2,
        (abs_le.mp (hf i z hz k)).1, (abs_le.mp (hf i z hz k)).2]

/-- Passing all the quadratic tests through level s gives three planar bodies
at a coefficient distance bounded by C/s, uniformly in the parameters. The
same conclusion holds for the comparison level by level_subset_matrixLevel. -/
theorem planar_approximation :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ {s : ℕ}, N ≤ s → ∀ {u b : ℝ},
      2 ≤ u → 1 / 2 ≤ b → b ≤ 1 → u + b ≤ 3 → cubicPoint u b ∈ matrixLevel 3 3 s →
      PlanarApproximation u b (C / s) := by
  obtain ⟨D, hD, hstab⟩ := projection_stability
  let r := 1 / (8 * D)
  have hr : 0 < r := by unfold r; positivity
  have hrD : r * D = 1 / 8 := by unfold r; field_simp
  let C := 5196 + (6 * 5196 / r ^ 2) * D
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * C)
  refine ⟨C, hC, N, ?_⟩
  intro s hs u b hu hb hb' hub h
  have hs' : 4 * C < (s : ℝ) := hN.trans_le (by exact_mod_cast hs)
  have hs0 : 0 < (s : ℝ) := by linarith
  have hc : C / s < 1 / 4 := by rw [div_lt_iff₀ hs0]; linarith
  obtain ⟨K, h0, hbox, hK⟩ := cubic_box (by exact_mod_cast hs0) hu hb hb' hub h
  let η : ℝ := 5196 / s
  let δ := 6 * η / r ^ 2
  have hη : 0 ≤ η := by unfold η; positivity
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have he : δ * D + η = C / s := by unfold δ η C; ring
  have hη' : η < 1 / 4 := by linarith [mul_nonneg hδ hD.le]
  have hδ' : δ * D ≤ 1 := by linarith
  have hplane (i : Fin 3) : ∃ f : Space 3 →L[ℝ] Space 3,
      affineDimension (mapBody f (K i)) ≤ 2 ∧ ∀ z ∈ K i, ∀ k, |z k - f z k| ≤ δ := by
    rcases triangle_projection (h0 i) hr with ⟨f, hd, hf⟩ | ⟨f, hd, hf⟩
    · let g (j : Fin 3) := if j = i then f else ContinuousLinearMap.id ℝ (Space 3)
      have hg (j) (z) (hz : z ∈ K j) (k) : |z k - g j z k| ≤ r := by
        by_cases hj : j = i
        · subst j
          simpa [g] using hf z hz k
        · simp [g, hj, hr.le]
      have hp := hstab hbox hr.le (by rw [hrD]; norm_num) g hg
      let L : Fin 3 → Body 3 := fun j => mapBody (g j) (K j)
      have hL (α) : |coefficientMap L α - family 2 u b α| < 1 / 2 := by
        apply lt_of_le_of_lt (abs_sub_le _ (coefficientMap K α) _)
        exact (add_le_add (hp α) (hK α)).trans_lt (by rw [hrD]; change 1 / 8 + η < _; linarith)
      have ha := cubic_dimensions hu hb hL i
      have : 2 ≤ affineDimension (mapBody f (K i)) := by simpa [L, g] using ha
      omega
    · have hv : bodyVolume (K i) ≤ η := by
        have hp := hK (pureIndex 3 i)
        rw [endpoint_volume (coefficientMap_realizes K), cubic_pure, sub_zero] at hp
        exact (le_abs_self _).trans hp
      refine ⟨f, hd, fun z hz k => (hf _ hz k).trans ?_⟩
      exact div_le_div_of_nonneg_right (by gcongr) (sq_nonneg _)
  choose f hd hf using hplane
  let L : Fin 3 → Body 3 := fun i => mapBody (f i) (K i)
  have hL (α) : |coefficientMap L α - family 2 u b α| ≤ C / s := by
    apply (abs_sub_le _ (coefficientMap K α) _).trans
    exact (add_le_add (hstab hbox hδ hδ' f hf α) (hK α)).trans_eq he
  refine ⟨L, fun i => le_antisymm (hd i) ?_, hL⟩
  exact cubic_dimensions hu hb (fun α => (hL α).trans_lt (by linarith)) i

end Papers.HeineShephard.Comparison

end
