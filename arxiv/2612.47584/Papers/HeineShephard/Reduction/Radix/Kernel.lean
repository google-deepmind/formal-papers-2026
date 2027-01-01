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

public import Papers.HeineShephard.Reduction.Radix.ProjectionData

/-!
# Removing translations from the mixed-area kernel

Each planar state can be placed in the closed positive quadrant with the
origin as its lowest point. The seed and each digit image then have zero
support in both negative coordinate directions. Evaluating a relation in
these two directions removes the translation left by Lemma 3.2.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix
open VolumePolynomials VolumePolynomials.BodySupport
open MixedVolume MixedVolume.SeriesSupport
open scoped Pointwise

/-- Two independent support values fixing translation. -/
def Anchored (A : K2) : Prop :=
  ∀ l : L2, l = -xAxis ∨ l = -yAxis → support A l = 0

/-- Place a planar body in the positive quadrant with the origin on it. -/
def InQuadrant (A : K2) : Prop := 0 ∈ A ∧ ∀ x ∈ A, 0 ≤ x.1 ∧ 0 ≤ x.2

theorem InQuadrant.anchored {A : K2} (h : InQuadrant A) : Anchored A := by
  intro l hl
  apply le_antisymm
  · apply support_le
    intro x hx
    rcases hl with rfl | rfl
    · simpa using neg_nonpos.mpr (h.2 x hx).1
    · simpa using neg_nonpos.mpr (h.2 x hx).2
  · simpa using le_support A l h.1

theorem InQuadrant.image {A : K2} (h : InQuadrant A) (a : Digit) :
    InQuadrant (mapBody (R a) A) := by
  refine ⟨⟨0, h.1, map_zero _⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hx₁, hx₂⟩ := h.2 x hx
  simp only [R_apply]
  constructor <;> positivity

theorem seed_anchored : Anchored seed.P := by
  have he (l) : support seed.P l = max (l (0,1)) 0 := by
    simpa [linearSupport, seed] using seed_support l
  rintro l (rfl | rfl) <;> simp [he]

theorem InRange.place {A : K2} (h : InRange A) :
    ∃ x, InQuadrant (translateBody x A) := by
  obtain ⟨_, _, q, hq, _, hc⟩ := h.corners
  refine ⟨-q, ?_⟩
  change (0:P2) ∈ (translateBody (-q) A : Set P2) ∧
    ∀ x ∈ (translateBody (-q) A : Set P2), 0 ≤ x.1 ∧ 0 ≤ x.2
  rw [coe_translateBody]
  refine ⟨⟨q, hq, neg_add_cancel q⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hu, _, hv, _⟩ := hc x hx
  dsimp only
  rw [vadd_eq_add, add_comm, ← sub_eq_add_neg]
  exact ⟨hu, by linarith⟩

/-- A signed linear relation tested against the participating sets and one
positive-area anchor gives an exact relation on support functions. -/
theorem anchored_kernel {ι : Type} [Fintype ι] {A U : K2} (X : ι → K2) (c : ι → ℝ)
    (hu : 0 < area U) (ha : Anchored A) (hx : ∀ i, Anchored (X i))
    (hA : polar A A = ∑ i, c i * polar (X i) A)
    (hX : ∀ j, polar A (X j) = ∑ i, c i * polar (X i) (X j))
    (hU : polar A U = ∑ i, c i * polar (X i) U)
    (l : L2) : support A l = ∑ i, c i * support (X i) l := by
  let P := ∑ i, max (c i) 0 • X i
  let N := ∑ i, max (-c i) 0 • X i
  have hp (B : K2) (h : polar A B = ∑ i, c i * polar (X i) B) :
      polar (A + N) B = polar P B := by
    rw [polar_add_left, ← eq_sub_iff_add_eq]
    simp only [P, N, polar_sum_left, polar_smul_left _ _ (le_max_right _ _),
      ← Finset.sum_sub_distrib, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    exact h
  have h₁ := hp A hA
  have h₂ (j) := hp (X j) (hX j)
  have he (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
      polar (A + N) (∑ i, f i • X i) = polar P (∑ i, f i • X i) := by
    simp only [polar_sum_right, polar_smul_right _ _ (hf _), h₂]
  obtain ⟨v, hv⟩ := polar_rigidity_anchor (K := A + N) (L := P) hu
    (by rw [polar_add_right, polar_add_right, h₁]
        exact congrArg (_ + ·) (he _ fun _ => le_max_right _ _))
    (he _ fun _ => le_max_right _ _) (hp U hU)
  have hz (u : L2) (hu' : u = -xAxis ∨ u = -yAxis) : u v = 0 := by
    have hh := congrArg (fun B => support B u) hv
    simpa only [P, N, support_translate, SeriesSupport.support_add, SeriesSupport.support_sum,
      SeriesSupport.support_smul _ _ (le_max_right _ _), ha u hu', fun i => hx i u hu',
      mul_zero, Finset.sum_const_zero, add_zero, eq_comm] using hh
  have hzero : v = 0 := by
    ext
    · simpa using hz (-xAxis) (.inl rfl)
    · simpa using hz (-yAxis) (.inr rfl)
  rw [hzero, translateBody_zero] at hv
  have hh := congrArg (fun B => support B l) hv.symm
  rw [SeriesSupport.support_add, ← eq_sub_iff_add_eq] at hh
  simpa only [P, N, SeriesSupport.support_sum, SeriesSupport.support_smul _ _ (le_max_right _ _),
    ← Finset.sum_sub_distrib, ← sub_mul, max_zero_sub_max_neg_zero_eq_self] using hh

end Papers.HeineShephard.Arithmetic.Radix

end
