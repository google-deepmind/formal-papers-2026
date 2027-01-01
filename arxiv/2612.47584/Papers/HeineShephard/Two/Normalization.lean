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

public import Papers.HeineShephard.Foundations.Normalization
public import Papers.HeineShephard.Two.CoordinateWidths

/-!
# A centrally placed box inside the normalized sum

The origin represents the centre of an inscribed cube in barycentric
coordinates. The same choice of linear map acts on every summand.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard

open VolumePolynomials
open Set MeasureTheory Finset
open scoped Pointwise ENNReal

variable {n d : ℕ}

/-- A rescaled simplex chart maps the original body to a set whose width
in every coordinate is at most twice the scale. -/
private theorem chart_width {K S : Body d} (T : Space d ≃ᵃ[ℝ] Space d)
    (a : ℝ) (ha : 0 < a) (c : Space d)
    (him : (S : Set (Space d)) = (fun x => a • (T x - c)) '' (K : Set (Space d)))
    (hbox : ∀ x ∈ K, ∀ i, |T x i| ≤ 1) :
    widthSum S ≤ 2 * d * a := by
  calc
    widthSum S ≤ d * (2 * a) := by
      apply widthSum_le_of_differences
      intro x hx y hy i
      change x ∈ (S : Set (Space d)) at hx
      change y ∈ (S : Set (Space d)) at hy
      rw [him] at hx hy
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      change a * (T x i - c i) - a * (T y i - c i) ≤ 2 * a
      have h := mul_le_mul_of_nonneg_left
        (sub_le_sub (abs_le.mp (hbox x hx i)).2 (abs_le.mp (hbox y hy i)).1) ha.le
      linarith
    _ = _ := by ring

/-- The box of side length `1/d` inside the standard simplex has centre `c`.
Translate it to the origin and use the scale-independent width ratio. -/
private theorem chart_inner_cube {K S : Body d} (hd : 0 < d)
    (T : Space d ≃ᵃ[ℝ] Space d) (a : ℝ) (ha : 0 < a)
    (hsmall : Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹) ⊆ T '' (K : Set (Space d)))
    (him : (S : Set (Space d)) =
      (fun x => a • (T x - fun _ => (d : ℝ)⁻¹ / 2)) '' (K : Set (Space d)))
    (hW : widthSum S ≤ 2 * d * a) :
    widthSum S • coordinateCube d ≤ (4 * (d : ℝ)^2) • S := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let r := widthSum S / (4 * (d : ℝ)^2 * a)
  have hr : 0 ≤ r := div_nonneg (widthSum_nonneg S) (by positivity)
  have hr' : r ≤ (d : ℝ)⁻¹ / 2 := by
    change widthSum S / _ ≤ _
    rw [div_le_iff₀ (by positivity)]
    calc
      widthSum S ≤ 2 * d * a := hW
      _ = _ := by field_simp; norm_num
  rintro _ ⟨z, hz, rfl⟩
  let y : Space d := fun i => (d : ℝ)⁻¹ / 2 + r * z i
  have hzi (i : Fin d) : |r * z i| ≤ (d : ℝ)⁻¹ / 2 := by
    rw [abs_mul, abs_of_nonneg hr]
    exact (mul_le_of_le_one_right hr (abs_le.mpr ⟨hz.1 i, hz.2 i⟩)).trans hr'
  have hy : y ∈ Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹) := by
    constructor
    · intro i
      change 0 ≤ (d : ℝ)⁻¹ / 2 + r * z i
      linarith [(abs_le.mp (hzi i)).1]
    · intro i
      change (d : ℝ)⁻¹ / 2 + r * z i ≤ (d : ℝ)⁻¹
      linarith [(abs_le.mp (hzi i)).2]
  obtain ⟨x, hx, he⟩ := hsmall hy
  refine ⟨a • (T x - fun _ => (d : ℝ)⁻¹ / 2), ?_, ?_⟩
  · rw [him]
    exact ⟨x, hx, rfl⟩
  · rw [he]
    ext i
    change 4 * (d : ℝ)^2 * (a * ((d : ℝ)⁻¹ / 2 + r * z i - (d : ℝ)⁻¹ / 2)) =
      widthSum S * z i
    rw [add_sub_cancel_left]
    dsimp [r]
    field_simp

/-- Translating the summands separately realizes a prescribed centre in
the affine image of their sum. -/
private theorem translated_sum (K : Fin n → Body d) (T : Space d ≃ᵃ[ℝ] Space d)
    (a : ℝ) (c : Space d) (hc : c ∈ T '' ((∑ i, K i : Body d) : Set (Space d))) :
    let g : Space d →L[ℝ] Space d := a • T.linear.toContinuousLinearEquiv.toContinuousLinearMap
    ∃ p : Fin n → Space d, (∀ i, p i ∈ K i) ∧
      let L : Fin n → Body d := fun i => mapBody g (translateBody (-p i) (K i))
      (∀ i, (0 : Space d) ∈ L i) ∧
      ((∑ i, L i : Body d) : Set (Space d)) =
        (fun x => a • (T x - c)) '' ((∑ i, K i : Body d) : Set (Space d)) := by
  obtain ⟨z, hz, rfl⟩ := hc
  obtain ⟨p, hp, hsum⟩ := (mem_sum_body K z).mp hz
  let g : Space d →L[ℝ] Space d := a • T.linear.toContinuousLinearEquiv.toContinuousLinearMap
  let M : Fin n → Body d := fun i => translateBody (-p i) (K i)
  have he : ∑ i, M i = translateBody (-z) (∑ i, K i) := by
    simpa only [weightedSum_one, one_smul, Finset.sum_neg_distrib, hsum, M] using
      weightedSum_translate K (fun i => -p i) (fun _ => 1)
  have hmap (x : Space d) : g (x - z) = a • (T x - T z) := by
    have hu := T.map_vadd z (x - z)
    simp only [vadd_eq_add, sub_add_cancel] at hu
    exact congrArg (a • ·) (eq_sub_of_add_eq hu.symm)
  refine ⟨p, hp, ?_, ?_⟩
  · intro i
    have h0 : (0 : Space d) ∈ M i := by
      simpa [M, mem_translateBody] using hp i
    exact ⟨0, h0, map_zero g⟩
  · have hg : (∑ i, mapBody g (M i)) = mapBody g (∑ i, M i) :=
      (map_sum (mapBodyHom g) M Finset.univ).symm
    rw [he] at hg
    change ((∑ i, mapBody g (M i) : Body d) : Set (Space d)) = _
    rw [hg]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change x ∈ translateBody (-z) (∑ i, K i) at hx
      rw [mem_translateBody, sub_neg_eq_add] at hx
      exact ⟨x + z, hx, (hmap (x + z)).symm.trans (by rw [add_sub_cancel_right])⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x - z, ?_, hmap x⟩
      change x - z ∈ translateBody (-z) (∑ i, K i)
      rwa [mem_translateBody, sub_neg_eq_add, sub_add_cancel]

private theorem scale_chart (hd : 0 < d) (K : Body d)
    (T : Space d ≃ᵃ[ℝ] Space d)
    (hs : SimplexCoordinates.simplex d ⊆ T '' (K : Set (Space d))) :
    let f := T.linear.toContinuousLinearEquiv.toContinuousLinearMap
    ∃ a : ℝ, 0 < a ∧ |LinearMap.det (a • f.toLinearMap)| = 1 ∧
      (bodyVolume K = 1 → a ≤ d) := by
  let f := T.linear.toContinuousLinearEquiv.toContinuousLinearMap
  let D := |LinearMap.det f.toLinearMap|
  have hD : 0 < D := abs_pos.mpr T.linear.isUnit_det'.ne_zero
  let a : ℝ := D ^ (-((d : ℝ)⁻¹))
  have ha : 0 < a := Real.rpow_pos_of_pos hD _
  have hapow : a ^ d = D⁻¹ := by
    dsimp [a]
    rw [Real.rpow_neg hD.le, inv_pow, Real.rpow_inv_natCast_pow hD.le hd.ne']
  refine ⟨a, ha, ?_, ?_⟩
  · rw [LinearMap.det_smul, abs_mul, abs_pow, abs_of_pos ha]
    have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
    rw [hdim]
    change a ^ d * D = 1
    rw [hapow, inv_mul_cancel₀ hD.ne']
  · intro hvol
    have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    have hlow : 1 / (d.factorial : ℝ) ≤ D := by
      have hTD : volume.real (T '' (K : Set (Space d))) = D := by
        rw [bodyVolume_affine_image, hvol, mul_one]
        rfl
      rw [← hTD, ← AxisSimplex.simplex_volume]
      exact measureReal_mono hs
        (show volume (T '' (K : Set (Space d))) ≠ ∞ from by
          rw [affine_image_eq_translate_linear_image]
          exact (translateBody (T 0) (mapBody f K)).isCompact.measure_lt_top.ne)
    apply (pow_le_pow_iff_left₀ ha.le (Nat.cast_nonneg _) hd.ne').mp
    rw [hapow]
    calc
      D⁻¹ ≤ (d.factorial : ℝ) := by
        rw [inv_le_iff_one_le_mul₀ hD, mul_comm]
        exact (div_le_iff₀ hf).mp hlow
      _ ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d

/-- Lemma 2.1, equation (2.1), and the width estimate for unit volume.
The sum is full-dimensional. The same volume-preserving map is used on all
summands, and a point of each summand is translated to zero. -/
theorem normalize_width (hd : 0 < d) (K : Fin n → Body d)
    (hfull : affineSpan ℝ ((∑ i, K i : Body d) : Set (Space d)) = ⊤) :
    ∃ (g : Space d →L[ℝ] Space d) (p : Fin n → Space d),
      |LinearMap.det g.toLinearMap| = 1 ∧ (∀ i, p i ∈ K i) ∧
      let L : Fin n → Body d := fun i => mapBody g (translateBody (-p i) (K i))
      let S : Body d := ∑ i, L i
      (∀ i, (0 : Space d) ∈ L i) ∧
        widthSum S • coordinateCube d ≤ (4 * (d : ℝ)^2) • S ∧
        (bodyVolume (∑ i, K i) = 1 → widthSum S ≤ 2 * (d : ℝ)^2) := by
  let A : Body d := ∑ i, K i
  obtain ⟨b, hb, hcoord⟩ := A.isCompact.exists_affineBasis_abs_coord_le_one
    (ι := Fin (d + 1)) hfull (by simp)
  let T := droppedCoordinateEquiv b
  let c : Space d := fun _ => (d : ℝ)⁻¹ / 2
  obtain ⟨a, ha, hdet, hunit⟩ := scale_chart hd A T (coordinate_simplex_subset A b hb)
  let g : Space d →L[ℝ] Space d := a • T.linear.toContinuousLinearEquiv.toContinuousLinearMap
  have hsmall := smallCube_subset_coordinate_image hd A b hb
  have hc : c ∈ Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹) :=
    ⟨fun _ => div_nonneg (by positivity) (by positivity), fun _ => half_le_self (by positivity)⟩
  obtain ⟨p, hp, h0, him⟩ := translated_sum K T a c (hsmall hc)
  let L : Fin n → Body d := fun i => mapBody g (translateBody (-p i) (K i))
  have hW : widthSum (∑ i, L i) ≤ 2 * d * a :=
    chart_width T a ha c him (fun x hx i => hcoord x hx i.succ)
  refine ⟨g, p, hdet, hp, h0, chart_inner_cube hd T a ha hsmall him hW, ?_⟩
  intro hv
  calc
    widthSum (∑ i, L i) ≤ 2 * d * a := hW
    _ ≤ 2 * (d : ℝ) * d := mul_le_mul_of_nonneg_left (hunit hv) (by positivity)
    _ = _ := by ring

/-- The normalization preserves every coefficient, including on the boundary
of the positive orthant in the variables. -/
theorem realizes_normalized_width (hd : 0 < d) {K : Fin n → Body d}
    {c : Coefficients n d} (h : Realizes K c)
    (hfull : affineSpan ℝ ((∑ i, K i : Body d) : Set (Space d)) = ⊤) :
    ∃ L : Fin n → Body d, Realizes L c ∧ (∀ i, (0 : Space d) ∈ L i) ∧
      widthSum (∑ i, L i) • coordinateCube d ≤ (4 * (d : ℝ)^2) • (∑ i, L i) ∧
      (bodyVolume (∑ i, K i) = 1 → widthSum (∑ i, L i) ≤ 2 * (d : ℝ)^2) := by
  obtain ⟨g, p, hg, _, h0, hi, hw⟩ := normalize_width hd K hfull
  refine ⟨fun i => mapBody g (translateBody (-p i) (K i)), ?_, h0, hi, hw⟩
  simpa only [hg, one_smul] using (h.translate (fun i => -p i)).map g

end Papers.HeineShephard

end
