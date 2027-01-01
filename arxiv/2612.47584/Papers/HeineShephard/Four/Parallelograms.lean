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

public import Mathlib.Basic.Real.Sign
public import Papers.HeineShephard.Four.CornerSupport

/-!
# Parallelogram facets in Lemma 4.2

In the product model of space we list z first, then x and y. An edge in
each vertical plane gives a facet precisely when their first components
have the same sign. The normal used here has the magnitude of the cross
product, so its horizontal restriction is the support direction occurring
in `matching_parallelograms`.
-/

@[expose] public section

noncomputable section

open Set Module
open scoped Pointwise

namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarEdges

variable {B C : Set Plane} {b c p q : Plane}

/-- Signed cross product of the two edges, written as a linear functional. -/
def areaNormal (b c : Plane) : Space →L[ℝ] ℝ where
  toFun x := Real.sign b.1 * (b.1 * c.2 * x.2.1 + b.2 * c.1 * x.2.2 - b.1 * c.1 * x.1)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' t x := by simp; ring
  cont := by fun_prop

theorem areaNormal_det (b c : Plane) (x : Space) :
    areaNormal b c x = Real.sign b.1 *
      Matrix.det !![x.2.1, x.2.2, x.1; 0, b.1, b.2; c.1, 0, c.2] := by
  rw [Matrix.det_fin_three]
  change Real.sign b.1 * (b.1 * c.2 * x.2.1 + b.2 * c.1 * x.2.2 - b.1 * c.1 * x.1) =
    Real.sign b.1 * (x.2.1 * b.1 * c.2 - x.2.1 * b.2 * 0 -
      x.2.2 * 0 * c.2 + x.2.2 * b.2 * c.1 + x.1 * 0 * 0 - x.1 * b.1 * c.1)
  ring

theorem areaNormal_horizontal (h : 0 < b.1 * c.1) (r : Plane) :
    areaNormal b c (embedXY r) = normal (interactionEdge b c) r := by
  change Real.sign b.1 * (b.1 * c.2 * r.1 + b.2 * c.1 * r.2 - b.1 * c.1 * 0) = _
  rw [interactionEdge, ite_eq_left h, normal_apply]
  rcases mul_pos_iff.mp h with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · rw [Real.sign_of_pos hb, abs_of_pos hb, abs_of_pos hc]
    ring
  · rw [Real.sign_of_neg hb, abs_of_neg hb, abs_of_neg hc]
    ring

private theorem exposes_image {L : Space →L[ℝ] ℝ} {w : ℝ} (f : Plane →L[ℝ] Space)
    (hw : 0 < w) (hl : ∀ x, L (f x) = w * normal b x) (B : Set Plane) :
    L.toExposed (f '' B) = f '' (normal b).toExposed B := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    refine ⟨y, ⟨hy, fun z hz => ?_⟩, rfl⟩
    simpa only [hl, mul_le_mul_iff_right₀ hw] using h (f z) ⟨z, hz, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [hl, hl]
    exact mul_le_mul_of_nonneg_left (h y hy) hw.le

/-- For matching signs, the area vector exposes exactly the sum of the edges. -/
theorem exposes_parallelogram (h : 0 < b.1 * c.1) (B C : Set Plane) :
    (areaNormal b c).toExposed (embedYZ '' B + embedXZ '' C) =
      embedYZ '' (normal b).toExposed B + embedXZ '' (normal c).toExposed C := by
  have hb (x : Plane) : areaNormal b c (embedYZ x) = |c.1| * normal b x := by
    change Real.sign b.1 * (b.1 * c.2 * 0 + b.2 * c.1 * x.1 - b.1 * c.1 * x.2) = _
    rcases mul_pos_iff.mp h with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [Real.sign_of_pos hb, abs_of_pos hc, normal_apply]
      ring
    · rw [Real.sign_of_neg hb, abs_of_neg hc, normal_apply]
      ring
  have hc (x : Plane) : areaNormal b c (embedXZ x) = |b.1| * normal c x := by
    change Real.sign b.1 * (b.1 * c.2 * x.1 + b.2 * c.1 * 0 - b.1 * c.1 * x.2) = _
    rcases mul_pos_iff.mp h with ⟨hb, -⟩ | ⟨hb, -⟩
    · rw [Real.sign_of_pos hb, abs_of_pos hb, normal_apply]
      ring
    · rw [Real.sign_of_neg hb, abs_of_neg hb, normal_apply]
      ring
  rw [PolytopeFaces.exposed_add, exposes_image _ (abs_pos.mpr (right_ne_zero_of_mul h.ne')) hb,
    exposes_image _ (abs_pos.mpr (left_ne_zero_of_mul h.ne')) hc]

private theorem areaNormal_ne_zero (h : 0 < b.1 * c.1) : areaNormal b c ≠ 0 := by
  intro he
  have hz : Real.sign b.1 * (b.1 * c.2 * 0 + b.2 * c.1 * 0 - b.1 * c.1 * 1) = 0 :=
    DFunLike.congr_fun he (1, 0)
  rw [mul_zero, mul_zero, add_zero, mul_one, zero_sub] at hz
  exact mul_ne_zero (mt Real.sign_eq_zero_iff.mp (left_ne_zero_of_mul h.ne'))
    (neg_ne_zero.mpr h.ne') hz

private theorem strict_point (hB : (interior B).Nonempty) (hb : b.1 ≠ 0)
    (hp : p ∈ (normal b).toExposed B) : ∃ z ∈ B, normal b z < normal b p := by
  by_contra! h
  have he : vectorSpan ℝ B ≤ LinearMap.ker (normal b).toLinearMap := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change normal b (x - y) = 0
    rw [map_sub, le_antisymm (hp.2 x hx) (h x hx), le_antisymm (hp.2 y hy) (h y hy), sub_self]
  have htop : affineSpan ℝ B = ⊤ :=
    top_unique ((isOpen_interior.affineSpan_eq_top hB).symm.le.trans
      (affineSpan_mono _ interior_subset))
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top] at he
  have hz : normal b (0, 1) = 0 := he Submodule.mem_top
  simp [hb] at hz

private theorem restrict_plane {g : Plane →L[ℝ] ℝ} (hg : g b = 0) (z : Plane) :
    b.1 * g z = -g (0, 1) * normal b z := by
  have he : b.1 • z - z.1 • b = (-normal b z) • ((0, 1) : Plane) := by
    ext <;> simp <;> ring
  have h := congrArg g he
  simp only [map_sub, map_smul, smul_eq_mul, hg] at h
  linear_combination h

private theorem vertical_sign {g : Plane →L[ℝ] ℝ} (hg : g b = 0) (hz : g (0, 1) ≠ 0)
    (hB : (interior B).Nonempty) (hb : b.1 ≠ 0) (hp : p ∈ (normal b).toExposed B)
    (hm : ∀ z ∈ B, g z ≤ g p) : 0 < b.1 * -g (0, 1) := by
  obtain ⟨z, hZ, hl⟩ := strict_point hB hb hp
  have hn : 0 < normal b (p - z) := by rwa [map_sub, sub_pos]
  have ha : 0 ≤ g (p - z) := by rw [map_sub]; exact sub_nonneg.mpr (hm z hZ)
  apply lt_of_le_of_ne _ (mul_ne_zero hb (neg_ne_zero.mpr hz)).symm
  apply nonneg_of_mul_nonneg_left _ hn
  rw [mul_assoc, ← restrict_plane hg]
  rw [← mul_assoc, ← sq]
  exact mul_nonneg (sq_nonneg _) ha

private theorem common_sign {L : Space →L[ℝ] ℝ} (hL : L ≠ 0)
    (hB : (interior B).Nonempty) (hC : (interior C).Nonempty)
    (hb : b.1 ≠ 0) (hc : c.1 ≠ 0)
    (hp : p ∈ (normal b).toExposed B) (hq : q ∈ (normal c).toExposed C)
    (hpq : embedYZ p + embedXZ q ∈ L.toExposed (embedYZ '' B + embedXZ '' C))
    (h₁ : L (embedYZ b) = 0) (h₂ : L (embedXZ c) = 0) : 0 < b.1 * c.1 := by
  let g := L.comp embedYZ
  let f := L.comp embedXZ
  have hz : L (1, 0) ≠ 0 := by
    intro he
    have hg (x : Plane) : g x = 0 := by
      apply mul_left_cancel₀ hb
      rw [restrict_plane (g := g) h₁, show g (0, 1) = 0 from he]
      ring
    have hf (x : Plane) : f x = 0 := by
      apply mul_left_cancel₀ hc
      rw [restrict_plane (g := f) h₂, show f (0, 1) = 0 from he]
      ring
    apply hL
    apply DFunLike.ext
    intro x
    have hx : embedYZ (x.2.2, x.1) + embedXZ (x.2.1, 0) = x :=
      Prod.ext (add_zero _) (Prod.ext (zero_add _) (add_zero _))
    exact (congrArg L hx.symm).trans ((map_add L _ _).trans
      ((congrArg₂ (· + ·) (hg _) (hf _)).trans (zero_add _)))
  have hb' : 0 < b.1 * -L (1, 0) := by
    refine vertical_sign (g := g) h₁ hz hB hb hp fun x hx => ?_
    have h := hpq.2 _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨q, hq.1, rfl⟩, rfl⟩
    rwa [map_add, map_add, add_le_add_iff_right] at h
  have hc' : 0 < c.1 * -L (1, 0) := by
    refine vertical_sign (g := f) h₂ hz hC hc hq fun y hy => ?_
    have h := hpq.2 _ ⟨_, ⟨p, hp.1, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    rwa [map_add, map_add, add_le_add_iff_left] at h
  apply pos_of_mul_pos_left (b := (-L (1, 0)) ^ 2) _ (sq_nonneg _)
  convert mul_pos hb' hc' using 1
  ring

private theorem parallelogram_rank {S : Set Space} {z : Space} {L : Space →L[ℝ] ℝ}
    (hL : L ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0)
    (h₀ : z ∈ L.toExposed S) (h₁ : z + embedYZ b ∈ L.toExposed S)
    (h₂ : z + embedXZ c ∈ L.toExposed S) :
    finrank ℝ (vectorSpan ℝ (L.toExposed S)) = 2 := by
  let V := vectorSpan ℝ (L.toExposed S)
  have he : V ≤ LinearMap.ker L.toLinearMap := by
    unfold V
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change L (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (le_antisymm (hy.2 x hx.1) (hx.2 y hy.1))
  have hlt : finrank ℝ V < 3 := by
    rw [← space_finrank]
    apply Submodule.finrank_lt
    intro hv
    rw [hv] at he
    apply hL
    apply DFunLike.ext
    intro x
    exact he Submodule.mem_top
  have hli : LinearIndependent ℝ (![embedYZ b, embedXZ c] : Fin 2 → Space) := by
    apply linearIndependent_fin2.mpr
    refine ⟨fun h => hc (congrArg (fun x : Space => x.2.1) h), ?_⟩
    intro a ha
    have h : a * 0 = b.1 := congrArg (fun x : Space => x.2.2) ha
    exact hb (h.symm.trans (mul_zero _))
  have hle : Submodule.span ℝ (range (![embedYZ b, embedXZ c] : Fin 2 → Space)) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change embedYZ b ∈ vectorSpan ℝ (L.toExposed S)
      simpa only [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ h₁ h₀
    · change embedXZ c ∈ vectorSpan ℝ (L.toExposed S)
      simpa only [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ h₂ h₀
  have hn := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hn
  exact le_antisymm (Nat.le_of_lt_succ hlt) hn

/-- Two directed exposed edges give a parallelogram facet precisely when their
horizontal components have matching signs. Only vertical edges are excluded. -/
theorem parallelogram_facet_iff (hB : (interior B).Nonempty) (hC : (interior C).Nonempty)
    (hb : b.1 ≠ 0) (hc : c.1 ≠ 0)
    (hp : (normal b).toExposed B = segment ℝ p (p + b))
    (hq : (normal c).toExposed C = segment ℝ q (q + c)) :
    (∃ L : Space →L[ℝ] ℝ, L ≠ 0 ∧
      L.toExposed (embedYZ '' B + embedXZ '' C) =
        embedYZ '' segment ℝ p (p + b) + embedXZ '' segment ℝ q (q + c) ∧
      finrank ℝ (vectorSpan ℝ (L.toExposed (embedYZ '' B + embedXZ '' C))) = 2) ↔
      0 < b.1 * c.1 := by
  let S := embedYZ '' B + embedXZ '' C
  let z := embedYZ p + embedXZ q
  have corners (L : Space →L[ℝ] ℝ) (he : L.toExposed S =
      embedYZ '' segment ℝ p (p + b) + embedXZ '' segment ℝ q (q + c)) :
      z ∈ L.toExposed S ∧ z + embedYZ b ∈ L.toExposed S ∧ z + embedXZ c ∈ L.toExposed S := by
    rw [he]
    unfold z
    rw [add_right_comm _ _ (embedYZ b), add_assoc _ _ (embedXZ c), ← map_add, ← map_add]
    exact ⟨add_mem_add (mem_image_of_mem _ (left_mem_segment _ _ _))
        (mem_image_of_mem _ (left_mem_segment _ _ _)),
      add_mem_add (mem_image_of_mem _ (right_mem_segment _ _ _))
        (mem_image_of_mem _ (left_mem_segment _ _ _)),
      add_mem_add (mem_image_of_mem _ (left_mem_segment _ _ _))
        (mem_image_of_mem _ (right_mem_segment _ _ _))⟩
  constructor
  · rintro ⟨L, hL, he, _⟩
    obtain ⟨h₀, h₁, h₂⟩ := corners L he
    have zero {v} (h : z + v ∈ L.toExposed S) : L v = 0 := by
      have ha := le_antisymm (h₀.2 _ h.1) (h.2 _ h₀.1)
      rwa [map_add, add_eq_left] at ha
    exact common_sign hL hB hC hb hc (hp.symm ▸ left_mem_segment _ _ _)
      (hq.symm ▸ left_mem_segment _ _ _) h₀ (zero h₁) (zero h₂)
  · intro hm
    have he := exposes_parallelogram hm B C
    rw [hp, hq] at he
    obtain ⟨h₀, h₁, h₂⟩ := corners _ he
    exact ⟨_, areaNormal_ne_zero hm, he, parallelogram_rank (areaNormal_ne_zero hm) hb hc h₀ h₁ h₂⟩

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
