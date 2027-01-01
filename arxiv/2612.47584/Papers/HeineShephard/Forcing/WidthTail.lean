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

public import Papers.HeineShephard.Reduction.ShiftFrame

/-!
# An affine tail for the directional width of a polygon

Among the finitely many generating points, maximize the slope first and
the intercept second. This gives one point of support for every sufficiently
large parameter, including the case of ties.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open Filter

theorem affine_maximizer (l m : L2) {S : Finset P2} (hS : S.Nonempty) :
    ∃ x ∈ S, (∀ y ∈ S, m y ≤ m x) ∧
      ∀ᶠ t : ℝ in atTop, ∀ y ∈ S, l y + t * m y ≤ l x + t * m x := by
  classical
  obtain ⟨z, hz, hm⟩ := S.exists_max_image m hS
  have hn : (S.filter fun y => m y = m z).Nonempty :=
    ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
  obtain ⟨x, hx, hl⟩ := Finset.exists_max_image _ l hn
  obtain ⟨hxS, he⟩ := Finset.mem_filter.mp hx
  refine ⟨x, hxS, fun y hy => (hm y hy).trans_eq he.symm, ?_⟩
  change ∀ᶠ t : ℝ in atTop, ∀ y ∈ (S : Set P2), l y + t * m y ≤ l x + t * m x
  apply S.finite_toSet.eventually_all.mpr
  intro y hy
  rcases (hm y hy).eq_or_lt with h | h
  · have hy' := hl y (Finset.mem_filter.mpr ⟨hy, h⟩)
    exact Eventually.of_forall fun t => by rw [he, h]; gcongr
  filter_upwards [eventually_ge_atTop ((l y - l x) / (m z - m y))] with t ht
  rw [he]
  linarith [(div_le_iff₀ (sub_pos.mpr h)).mp ht]

theorem support_of_vertices {K : K2} {S : Finset P2}
    (hS : (K : Set P2) = convexHull ℝ (S : Set P2))
    (l : L2) {x : P2} (hx : x ∈ S) (hm : ∀ y ∈ S, l y ≤ l x) : support K l = l x := by
  have h : (K : Set P2) ⊆ {y | l y ≤ l x} := by
    rw [hS]
    exact convexHull_min (fun y hy => hm y hy) (convex_halfSpace_le l.isLinear (l x))
  exact le_antisymm (support_le _ _ h)
    (le_support _ _ (show x ∈ (K : Set P2) by rw [hS]; exact subset_convexHull ℝ _ hx))

theorem support_tail {K : K2} (hK : IsFiniteHull (K : Set P2)) (l m : L2) :
    ∃ a : ℝ, ∀ᶠ t : ℝ in atTop, support K (l + t • m) = a + t * support K m := by
  obtain ⟨S, hS⟩ := hK.exists_finset
  have hn := K.nonempty
  rw [hS, convexHull_nonempty_iff, Finset.coe_nonempty] at hn
  obtain ⟨x, hx, hm, h⟩ := affine_maximizer l m hn
  refine ⟨l x, ?_⟩
  filter_upwards [h] with t ht
  rw [support_of_vertices hS m hx hm, support_of_vertices hS (l + t • m) hx ht]
  rfl

/-- Width in the direction (1,-t). -/
def w (K : K2) (t : ℝ) : ℝ := breadth K (xAxis + t • (-yAxis))

theorem width_tail {K : K2} (hK : IsFiniteHull (K : Set P2)) (hh : ht K = 1) :
    ∃ a b : ℝ, ∀ t : ℝ, a ≤ t → w K t = b + t := by
  obtain ⟨p, hp⟩ := support_tail hK xAxis (-yAxis)
  obtain ⟨q, hq⟩ := support_tail hK (-xAxis) yAxis
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hp.and hq)
  refine ⟨a, p + q, ?_⟩
  intro t ht
  obtain ⟨h, h'⟩ := ha t ht
  rw [w, breadth, neg_add, smul_neg, neg_neg, h']
  rw [smul_neg] at h
  rw [h]
  unfold Arithmetic.ht breadth at hh
  linear_combination t * hh

end Papers.HeineShephard.Arithmetic.Forcing
