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

public import Papers.HeineShephard.VolumePolynomial.AxisSimplexVolume
public import Papers.HeineShephard.VolumePolynomial.ClosedVolumeLocus
public import Papers.HeineShephard.VolumePolynomial.SimplexCoordinates

namespace Papers.HeineShephard

/-!
# A common volume-preserving normalization

The outer box has radius (d! v)^(1/d), including for tuples of arbitrary
positive volume v. The earlier normalization used the inscribed coordinate
cube. We retain all of the coordinate simplex and its exact volume instead.
-/

@[expose] public section Normalization

noncomputable section

open Set MeasureTheory Finset
open scoped Pointwise ENNReal

section GlobalResults

open VolumePolynomials

variable {n d : ℕ}

theorem coordinate_simplex_subset (K : Body d)
    (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) (hb : ∀ i, b i ∈ K) :
    SimplexCoordinates.simplex d ⊆ droppedCoordinateEquiv b '' (K : Set (Space d)) := by
  classical
  intro y hy
  have hsum : ∑ i, y i ≤ 1 := hy.2
  let w : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ i, y i) y
  have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ w i := by
    intro i _
    cases i using Fin.cases with
    | zero => exact sub_nonneg.mpr hsum
    | succ i => exact hy.1 i
  let x := Finset.univ.affineCombination ℝ b w
  have hx : x ∈ K := (convexHull_min (Set.range_subset_iff.mpr hb) K.convex)
    (affineCombination_mem_convexHull hw0 hw)
  refine ⟨x, hx, ?_⟩
  funext i
  exact (b.coord_apply_combination_of_mem (Finset.mem_univ i.succ) hw).trans
    (by simp [w])

/-- An exact choice of the radius used in the normalization. -/
def normalizationRadius (d : ℕ) (v : ℝ) : ℝ :=
  ((d.factorial : ℝ) * v) ^ ((d : ℝ)⁻¹)

/-- An outer box containing the whole translated sum. -/
theorem normalize_sum (hd : 0 < d) (K : Fin n → Body d)
    {v : ℝ} (hv : 0 < v) (hvol : bodyVolume (∑ i, K i) = v) :
    ∃ (g : Space d →L[ℝ] Space d) (p : Fin n → Space d),
      |LinearMap.det g.toLinearMap| = 1 ∧ (∀ i, p i ∈ K i) ∧
      let L : Fin n → Body d := fun i => mapBody g (translateBody (-p i) (K i))
      (∀ i, (0 : Space d) ∈ L i) ∧
        ((∑ i, L i : Body d) : Set (Space d)) ⊆
          Icc (fun _ => -normalizationRadius d v) (fun _ => normalizationRadius d v) := by
  classical
  let S : Body d := ∑ i, K i
  have hSpos : 0 < volume (S : Set (Space d)) :=
    (ENNReal.toReal_pos_iff.mp (show 0 < (volume (S : Set (Space d))).toReal from
      lt_of_lt_of_eq hv hvol.symm)).1
  have hspan : affineSpan ℝ (S : Set (Space d)) = ⊤ :=
    (S.convex.addHaar_pos_iff_affineSpan_eq_top (μ := volume)).mp hSpos
  obtain ⟨b, hb, hcoord⟩ := S.isCompact.exists_affineBasis_abs_coord_le_one
    (ι := Fin (d + 1)) hspan (by simp)
  let T : Space d ≃ᵃ[ℝ] Space d := droppedCoordinateEquiv b
  let f : Space d →L[ℝ] Space d := T.linear.toContinuousLinearEquiv.toContinuousLinearMap
  let D : ℝ := |LinearMap.det f.toLinearMap|
  have hTD : volume.real (T '' (S : Set (Space d))) = D * v := by
    rw [bodyVolume_affine_image, show bodyVolume S = v from hvol]
    rfl
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hlow : 1 / (d.factorial : ℝ) ≤ D * v := by
    rw [← hTD, ← AxisSimplex.simplex_volume]
    exact measureReal_mono (coordinate_simplex_subset S b hb)
      (show volume (T '' (S : Set (Space d))) ≠ ∞ from by
        rw [affine_image_eq_translate_linear_image]
        exact (translateBody (T 0) (mapBody f S)).isCompact.measure_lt_top.ne)
  have hD : 0 < D := pos_of_mul_pos_left ((div_pos zero_lt_one hf).trans_le hlow) hv.le
  let a : ℝ := D ^ (-((d : ℝ)⁻¹))
  have ha : 0 < a := Real.rpow_pos_of_pos hD _
  have hapow : a ^ d = D⁻¹ := by
    dsimp [a]
    rw [Real.rpow_neg hD.le, inv_pow, Real.rpow_inv_natCast_pow hD.le hd.ne']
  have had : a ≤ normalizationRadius d v := by
    apply (pow_le_pow_iff_left₀ ha.le (Real.rpow_nonneg (mul_pos hf hv).le _)
      hd.ne').mp
    rw [hapow, Real.rpow_inv_natCast_pow (mul_pos hf hv).le hd.ne',
      inv_le_iff_one_le_mul₀ hD]
    simpa only [mul_left_comm, mul_comm, mul_assoc] using (div_le_iff₀ hf).mp hlow
  let g : Space d →L[ℝ] Space d := a • f
  have hg : |LinearMap.det g.toLinearMap| = 1 := by
    change |LinearMap.det (a • f.toLinearMap)| = 1
    rw [LinearMap.det_smul, abs_mul, abs_pow, abs_of_pos ha]
    have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
    rw [hdim]
    change a ^ d * D = 1
    rw [hapow, inv_mul_cancel₀ hD.ne']
  obtain ⟨p, hp, hpsum⟩ := (mem_sum_body K (b 0)).mp (hb 0)
  let P : Fin n → Body d := fun i => translateBody (-p i) (K i)
  have hP0 : ∀ i, (0 : Space d) ∈ P i := by
    intro i
    simpa [P, mem_translateBody] using hp i
  have hPsum : ∑ i, P i = translateBody (-(b 0)) S := by
    simpa only [weightedSum_one, one_smul, Finset.sum_neg_distrib, hpsum, P, S] using
      weightedSum_translate K (fun i => -p i) (fun _ => 1)
  refine ⟨g, p, hg, hp, ?_⟩
  constructor
  · intro i
    exact ⟨0, hP0 i, map_zero g⟩
  · intro y hy
    have hmapsum : (∑ i, mapBody g (P i)) = mapBody g (∑ i, P i) :=
      (map_sum (mapBodyHom g) P Finset.univ).symm
    change y ∈ ∑ i, mapBody g (P i) at hy
    rw [hmapsum] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [hPsum] at hu
    change u ∈ translateBody (-(b 0)) S at hu
    rw [mem_translateBody, sub_neg_eq_add] at hu
    have hfu : f u = T (u + b 0) := by
      change T.linear u = T (u + b 0)
      have h := T.map_vadd (b 0) u
      simpa only [vadd_eq_add, T, droppedCoordinateEquiv_zero_vertex, add_zero] using h.symm
    have hbound : ∀ j, |g u j| ≤ normalizationRadius d v := by
      intro j
      have hc : |f u j| ≤ 1 := by
        rw [hfu]
        exact hcoord (u + b 0) hu j.succ
      change |a * f u j| ≤ normalizationRadius d v
      rw [abs_mul, abs_of_pos ha]
      exact (mul_le_of_le_one_right ha.le hc).trans had
    exact ⟨fun j => (abs_le.mp (hbound j)).1, fun j => (abs_le.mp (hbound j)).2⟩

/-- The statement for every summand with a *single* map. -/
theorem normalize_summands (hd : 0 < d) (K : Fin n → Body d)
    {v : ℝ} (hv : 0 < v) (hvol : bodyVolume (∑ i, K i) = v) :
    ∃ (g : Space d →L[ℝ] Space d) (p : Fin n → Space d),
      |LinearMap.det g.toLinearMap| = 1 ∧ (∀ i, p i ∈ K i) ∧
      ∀ i, ∀ x ∈ K i, ∀ j, |g (x - p i) j| ≤ normalizationRadius d v := by
  obtain ⟨g, p, hg, hp, hzero, hbox⟩ := normalize_sum hd K hv hvol
  let L : Fin n → Body d := fun i => mapBody g (translateBody (-p i) (K i))
  refine ⟨g, p, hg, hp, fun i x hx j => ?_⟩
  have hi : x - p i ∈ translateBody (-p i) (K i) := by
    rw [mem_translateBody, sub_neg_eq_add, sub_add_cancel]
    exact hx
  have hxL : g (x - p i) ∈ L i := ⟨x - p i, hi, rfl⟩
  have h := hbox (body_le_sum_of_zero_mem L hzero i hxL)
  exact abs_le.mpr ⟨h.1 j, h.2 j⟩

/-- Lemma 2.2 including its assertion for a block of variables. -/
theorem block_degree {K : Fin n → Body d} {c : Coefficients n d}
    (h : Realizes K c) (hfull : 0 < bodyVolume (∑ i, K i)) (I : Finset (Fin n)) :
    IsGreatest {m | ∃ a : MultiIndex n d, c a ≠ 0 ∧ partialExponent I a = m}
      (affineDimension (partialBodySum K I)) := by
  obtain ⟨a, hpos, he, hle⟩ := degree_dimension h hfull I
  refine ⟨⟨a, hpos.ne', he⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact hle b hb

end GlobalResults

end
end Normalization

end Papers.HeineShephard
