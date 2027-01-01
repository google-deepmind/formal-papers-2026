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

public import Papers.HeineShephard.Four.AdaptedBasis
public import Papers.HeineShephard.Four.LiftDimensions

/-!
# A simultaneous frame for the lifted summands

Choose a complement to the horizontal space inside the span of the first
body. Its horizontal component then lies in one fixed line or plane.
Orthogonality is unnecessary because the common volume factor is retained.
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

theorem simultaneous_frame [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (H V : Submodule ℝ (Space (d + k))) (hHV : H ⊔ V = ⊤)
    (hV : finrank ℝ V ≤ d) (hH : finrank ℝ H ≤ finrank ℝ E + k)
    (hd : finrank ℝ E + finrank ℝ F = d) :
    ∃ T : Space (d + k) ≃L[ℝ] (E × F) × Space k,
      (∀ x ∈ H, (T x).1.2 = 0) ∧ (∀ x ∈ V, (T x).2 = 0) := by
  have hD : finrank ℝ (Space (d + k)) = d + k := by simp [Space]
  obtain ⟨W, hVW, hW⟩ := extend_dimension V hV (by omega)
  have hHW : H ⊔ W = ⊤ := top_unique (hHV ▸ sup_le_sup_left hVW H)
  obtain ⟨U, _, hc, hsplit⟩ := exists_complement_inside H W hHW
  have hU := Submodule.finrank_add_eq_of_isCompl hc
  have hk : finrank ℝ U = k := by omega
  obtain ⟨T, hTW, hT, _, _⟩ := split_axes W U hc
    (show finrank ℝ W = finrank ℝ (Space d) by simpa [Space] using hW)
    (show finrank ℝ U = finrank ℝ (Space k) by simpa [Space] using hk)
  let f := (ContinuousLinearMap.fst ℝ (Space d) (Space k)).comp T.toContinuousLinearMap
  let P := (H ⊓ W : Submodule ℝ (Space (d + k))).map f.toLinearMap
  have hP : finrank ℝ P ≤ finrank ℝ E := by
    refine (Submodule.finrank_map_le _ _).trans ?_
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq H W
    rw [hHW, finrank_top] at hdim
    omega
  obtain ⟨e, he⟩ := flatten P hP
    (show finrank ℝ (Space d) = finrank ℝ E + finrank ℝ F by simp [Space, hd])
  refine ⟨T.trans (e.prodCongr (ContinuousLinearEquiv.refl ℝ (Space k))), ?_, ?_⟩
  · intro x hx
    apply he
    rw [← hsplit] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨a, ha, ?_⟩
    change (T a).1 = (T (a + b)).1
    rw [map_add, Prod.fst_add, hT b hb, add_zero]
  · intro x hx
    exact hTW x (hVW hx)

/-- Insert a zero complementary component into the horizontal space. -/
def insert (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    E × Space k →L[ℝ] (E × F) × Space k :=
  ((ContinuousLinearMap.inl ℝ E F).comp
    (ContinuousLinearMap.fst ℝ E (Space k))).prod (ContinuousLinearMap.snd ℝ E (Space k))

theorem compress (B : ConvexBody ((E × F) × Space k))
    (hB : ∀ x ∈ B, x.1.2 = 0) :
    ∃ C : ConvexBody (E × Space k), mapBody (insert F) C = B := by
  let f := ((ContinuousLinearMap.fst ℝ E F).comp
    (ContinuousLinearMap.fst ℝ (E × F) (Space k))).prod
      (ContinuousLinearMap.snd ℝ (E × F) (Space k))
  have hid (x : (E × F) × Space k) (hx : x ∈ B) : insert F (f x) = x := by
    change ((x.1.1, 0), x.2) = x
    rw [← hB x hx]
  refine ⟨mapBody f B, ?_⟩
  apply ConvexBody.ext
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rwa [hid a ha]
  · intro hx
    exact ⟨f x, ⟨x, hx, rfl⟩, hid x hx⟩

theorem horizontal (B : ConvexBody (E × F)) (hB : ∀ x ∈ B, x.2 = 0) :
    ∃ L : ConvexBody E, embedBody L = B := by
  refine ⟨mapBody (ContinuousLinearMap.fst ℝ E F) B, ?_⟩
  apply ConvexBody.ext
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    change (a.1, (0 : F)) ∈ B
    rwa [← hB a ha, Prod.mk.eta]
  · intro hx
    exact ⟨x.1, ⟨x, hx, rfl⟩, Prod.ext rfl (hB _ hx).symm⟩

theorem projection_insert (C : ConvexBody (E × Space k)) :
    projection (mapBody (insert F) C) = projection C := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨insert F x, ⟨x, hx, rfl⟩, rfl⟩

theorem fiber_insert (C : ConvexBody (E × Space k)) {y : Space k}
    (hy : y ∈ projection C) :
    fiberBody (mapBody (insert F) C) y = embedBody (fiberBody C y) := by
  have hp : y ∈ projection (mapBody (insert F) C) := by rwa [projection_insert]
  apply ConvexBody.ext
  rw [coe_fiberBody _ hp, coe_embedBody, coe_fiberBody _ hy]
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    change ((a, (0 : F)), b) = (x, y) at he
    cases he
    exact ⟨hab, rfl⟩
  · rintro ⟨h, hz⟩
    exact ⟨(x.1, y), h, Prod.ext (Prod.ext rfl (Eq.symm hz)) rfl⟩

/-- If the span has the maximum possible dimension, the compressed body
has interior. In particular its mean fibre area cannot vanish. -/
theorem compressed_full [FiniteDimensional ℝ E]
    (T : Space (d + k) ≃L[ℝ] (E × F) × Space k) (K : Body (d + k))
    (C : ConvexBody (E × Space k))
    (h : mapBody (insert F) C = mapBody T.toContinuousLinearMap K)
    (hdim : finrank ℝ (linearHull K) = finrank ℝ E + k) :
    linearHull C = ⊤ := by
  have he := congrArg linearHull h
  rw [SubspaceCoordinates.linearHull_mapBody, SubspaceCoordinates.linearHull_mapBody] at he
  have hu := Submodule.finrank_map_le (insert (E := E) (k := k) F).toLinearMap (linearHull C)
  rw [he] at hu
  change finrank ℝ ((linearHull K).map T.toLinearEquiv.toLinearMap) ≤ _ at hu
  rw [LinearEquiv.finrank_map_eq, hdim] at hu
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (by simpa [finrank_prod, Space] using hu)

end VolumePolynomials.QuadraticLift

end

end

end Papers.HeineShephard
