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

public import Papers.HeineShephard.VolumePolynomial.NormalizedThreshold
public import Papers.HeineShephard.VolumePolynomial.TripleMinkowskiFunctional
public import Papers.HeineShephard.VolumePolynomial.FiniteInteractionBody

/-!
# Independent width corrections in §5.6

Translate each of the first two bodies to contain zero. In either plane
the diagonal correction displaces each coordinate by at most ε. Adding
the square of side 2ε then gives both inclusions. The area formula for a
coordinate segment and the corresponding three-dimensional mixed volume
formulas control the changes of the ordinary coefficients.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials MeasureTheory
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarEdges VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarInteraction
open scoped Pointwise

variable {A B C P Q : ConvexBody Plane} {ε t : ℝ}

private def pad (ε : ℝ) : ConvexBody Plane := (2 * ε) • unitX + (2 * ε) • unitY

private theorem mem_pad (he : 0 < ε) {x : Plane} (hx : |x.1| ≤ ε) (hy : |x.2| ≤ ε) :
    x ∈ pad ε := by
  have hd : 0 < 2 * ε := by positivity
  have h {u : ℝ} (hu : |u| ≤ ε) : u / (2 * ε) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    rcases abs_le.mp hu with ⟨hl, hr⟩
    exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩
  refine ⟨(x.1, 0), ⟨(x.1 / (2 * ε)) • ((1, 0) : Plane), ⟨_, h hx, rfl⟩, ?_⟩,
    (0, x.2), ⟨(x.2 / (2 * ε)) • ((0, 1) : Plane), ⟨_, h hy, rfl⟩, ?_⟩, ?_⟩
  · change (2 * ε) • _ = _
    rw [smul_smul, mul_div_cancel₀ _ hd.ne']
    simp
  · change (2 * ε) • _ = _
    rw [smul_smul, mul_div_cancel₀ _ hd.ne']
    simp
  · ext <;> simp

private theorem fit (he : 0 < ε) (hs : ε ≤ 1 / 100) (h0 : 0 ∈ P) (ht : 1 ≤ t)
    (hw : |width P - 1| ≤ ε) (hh : |height P - t| ≤ ε) :
    ∃ Q : ConvexBody Plane, width Q = 1 ∧ height Q = t ∧
      Q ≤ P + pad ε ∧ P ≤ Q + pad ε := by
  have hp : 0 < width P := by linarith [(abs_le.mp hw).1]
  have hq : 0 < height P := by linarith [(abs_le.mp hh).1]
  have ht' : 0 < t := by linarith
  let f := diagonalLinear (1 / width P) (t / height P)
  let g := diagonalLinear (1 / width P) (1 / height P)
  have heq (s : ℝ) (hs : 0 < s) : width (mapBody (diagonalLinear (1 / width P)
      (s / height P)) P) = 1 ∧
      height (mapBody (diagonalLinear (1 / width P) (s / height P)) P) = s := by
    rw [width_map_diagonal, height_map_diagonal, abs_of_pos (by positivity : 0 < 1 / width P),
      abs_of_pos (by positivity : 0 < s / height P), div_mul_cancel₀ _ hp.ne',
      div_mul_cancel₀ _ hq.ne']
    exact ⟨rfl, rfl⟩
  have hbox := body_subset_box_of_widths (mapBody g P) ⟨0, h0, map_zero _⟩
    (heq 1 one_pos).1.le (heq 1 one_pos).2.le
  have hd (x) (hx : x ∈ P) : |(x - f x).1| ≤ ε ∧ |(x - f x).2| ≤ ε := by
    have hu := hbox (show g x ∈ mapBody g P from ⟨x, hx, rfl⟩)
    have h₁ : |(g x).1| ≤ 1 := abs_le.mpr ⟨hu.1.1, hu.2.1⟩
    have h₂ : |(g x).2| ≤ 1 := abs_le.mpr ⟨hu.1.2, hu.2.2⟩
    have h₃ : (x - f x).1 = (width P - 1) * (g x).1 := by
      simp only [f, g, Prod.fst_sub, diagonalLinear_apply]
      field_simp
    have h₄ : (x - f x).2 = (height P - t) * (g x).2 := by
      simp only [f, g, Prod.snd_sub, diagonalLinear_apply]
      field_simp
    rw [h₃, h₄, abs_mul, abs_mul]
    exact ⟨(mul_le_mul hw h₁ (abs_nonneg _) he.le).trans_eq (mul_one ε),
      (mul_le_mul hh h₂ (abs_nonneg _) he.le).trans_eq (mul_one ε)⟩
  refine ⟨mapBody f P, (heq t ht').1, (heq t ht').2, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hm : -(x - f x) ∈ pad ε :=
      mem_pad he (by simpa only [Prod.fst_neg, abs_neg] using (hd x hx).1)
        (by simpa only [Prod.snd_neg, abs_neg] using (hd x hx).2)
    exact ⟨x, hx, -(x - f x), hm, by dsimp only; rw [neg_sub, add_comm, sub_add_cancel]⟩
  · intro x hx
    exact ⟨f x, ⟨x, hx, rfl⟩, x - f x, mem_pad he (hd x hx).1 (hd x hx).2,
      by dsimp only; rw [add_comm, sub_add_cancel]⟩

private theorem area_upper (he : 0 ≤ ε) (hs : ε ≤ 1 / 100)
    (hw : width P ≤ 2) (hh : height P ≤ 3) (hq : Q ≤ P + pad ε) :
    volume.real (Q : Set Plane) - volume.real (P : Set Plane) ≤ 20 * ε := by
  have hr : 0 ≤ 2 * ε := by positivity
  have hm := measureReal_mono (μ := volume)
    (show (Q : Set Plane) ⊆ (P + pad ε : ConvexBody Plane) from hq)
    (P + pad ε).isCompact.measure_lt_top.ne
  rw [pad, ← add_assoc, area_add_scaled_unitY _ hr, area_add_scaled_unitX _ hr,
    width_add, width_smul _ hr, width_unitX, mul_one] at hm
  nlinarith only [hm, he, mul_le_mul_of_nonneg_left hh hr,
    mul_le_mul_of_nonneg_left (show width P + 2 * ε ≤ 3 by linarith) hr]

private theorem triple_middle_mono (A C : ConvexBody Plane) (h : P ≤ Q) :
    triple A P C ≤ triple A Q C := by
  rw [triple, triple, mixed3_swap_first, mixed3_swap_first (mapBody embedXY A)]
  exact mixedVolume_mono_first_all volume ![mapBody embedXY A, mapBody embedXZ C]
    space_finrank (mapBody embedYZ P) (mapBody embedYZ Q) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, h hx, rfl⟩)

private theorem triple_upper (he : 0 ≤ ε) (hA : width A ≤ 2) (hA' : height A ≤ 3)
    (hB : width B ≤ 2) (hB' : height B ≤ 3) (hC : width C = 1) (hC' : height C = 1)
    (hP : P ≤ A + pad ε) (hQ : B ≤ Q + pad ε) :
    6 * triple P B C - 6 * triple A Q C ≤ 20 * ε := by
  have hr : 0 ≤ 2 * ε := by positivity
  have h₁ := triple_mono_first B C hP
  rw [triple_add_first, pad, triple_add_first, triple_smul_first _ _ _ hr,
    triple_smul_first _ _ _ hr] at h₁
  have h₂ := triple_middle_mono A C hQ
  rw [triple_add_middle, pad, triple_add_middle, triple_smul_middle _ _ _ hr,
    triple_smul_middle _ _ _ hr] at h₂
  have h₃ := triple_unitX B C
  have h₄ := triple_unitY B C
  have h₅ := triple_middle_unitX A C
  have h₆ := triple_middle_unitY A C
  simp only [hC, hC', mul_one] at h₃ h₄ h₅ h₆
  nlinarith only [h₁, h₂, he, congrArg (fun x => ε * x) h₃, congrArg (fun x => ε * x) h₄,
    congrArg (fun x => ε * x) h₅, congrArg (fun x => ε * x) h₆, mul_le_mul_of_nonneg_left hA he,
    mul_le_mul_of_nonneg_left hA' he, mul_le_mul_of_nonneg_left hB he,
    mul_le_mul_of_nonneg_left hB' he]

/-- Correct the widths in §5.6 by two independent diagonal maps. The
constant bounds both area errors and the change in the coefficient of xyz. -/
theorem correct_widths {A B C : ConvexBody Plane} {ε : ℝ} (he : 0 ≤ ε) (hs : ε ≤ 1 / 100)
    (h1 : |width A - 1| ≤ ε) (h2 : |height A - 2| ≤ ε) (h3 : width B = 1)
    (h4 : |height B - 1| ≤ ε) (h5 : width C = 1) (h6 : height C = 1) :
    ∃ A' B' : ConvexBody Plane, width A' = 1 ∧ height A' = 2 ∧
      width B' = 1 ∧ height B' = 1 ∧
      |volume.real (A' : Set Plane) - volume.real (A : Set Plane)| ≤ 20 * ε ∧
      |volume.real (B' : Set Plane) - volume.real (B : Set Plane)| ≤ 20 * ε ∧
      |6 * triple A' B' C - 6 * triple A B C| ≤ 20 * ε := by
  rcases he.eq_or_lt with rfl | hp
  · rw [abs_nonpos_iff, sub_eq_zero] at h1 h2 h4
    exact ⟨A, B, h1, h2, h3, h4, by simp⟩
  obtain ⟨a, ha⟩ := A.nonempty
  obtain ⟨b, hb⟩ := B.nonempty
  let U := translateBody (-a) A
  let V := translateBody (-b) B
  have hw : width U = width A := width_translate _ _
  have hh : height U = height A := height_translate _ _
  have hw' : width V = 1 := (width_translate _ _).trans h3
  have hh' : height V = height B := height_translate _ _
  obtain ⟨A', hAw, hAh, ha₁, ha₂⟩ := fit hp hs (zero_mem_translateBody_neg ha)
    (by norm_num : (1 : ℝ) ≤ 2) (hw.symm ▸ h1) (hh.symm ▸ h2)
  obtain ⟨B', hBw, hBh, hb₁, hb₂⟩ := fit hp hs (zero_mem_translateBody_neg hb)
    (le_refl 1) (by rw [hw', sub_self, abs_zero]; exact he) (hh'.symm ▸ h4)
  have hu₁ : width U ≤ 2 := by linarith [(abs_le.mp h1).2]
  have hu₂ : height U ≤ 3 := by linarith [(abs_le.mp h2).2]
  have hv₁ : width V ≤ 2 := by linarith
  have hv₂ : height V ≤ 3 := by linarith [(abs_le.mp h4).2]
  have hA₁ : width A' ≤ 2 := by linarith
  have hA₂ : height A' ≤ 3 := by linarith
  have hB₁ : width B' ≤ 2 := by linarith
  have hB₂ : height B' ≤ 3 := by linarith
  refine ⟨A', B', hAw, hAh, hBw, hBh, ?_, ?_, ?_⟩
  · rw [← area_translate A (-a)]
    exact abs_sub_le_iff.mpr ⟨area_upper he hs hu₁ hu₂ ha₁, area_upper he hs hA₁ hA₂ ha₂⟩
  · rw [← area_translate B (-b)]
    exact abs_sub_le_iff.mpr ⟨area_upper he hs hv₁ hv₂ hb₁, area_upper he hs hB₁ hB₂ hb₂⟩
  · rw [← triple_translate A B C (-a) (-b) 0, translateBody_zero]
    exact abs_sub_le_iff.mpr ⟨triple_upper he hu₁ hu₂ hB₁ hB₂ h5 h6 ha₁ hb₁,
      triple_upper he hA₁ hA₂ hv₁ hv₂ h5 h6 ha₂ hb₂⟩

end Papers.HeineShephard.Comparison

end
