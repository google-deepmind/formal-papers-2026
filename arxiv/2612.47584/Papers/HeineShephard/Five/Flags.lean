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

public import Papers.HeineShephard.Five.FixedVariation

/-!
# Descending along a chain of faces

A support direction on a face can be extended to a support direction
on the whole polytope by a small perturbation of its exposing normal.
The same perturbation then works for all tests. We keep the original
normal in the closed cone of every subface chosen in this way.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport PolytopeGeometry
open Set MeasureTheory Module Filter
open scoped Pointwise Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {Q : Fan d}

namespace Fan.Face

/-- The selected face of each test polytope as a convex body. -/
def part (F : Q.Face) (P : Body d) : Body d where
  carrier := F.normal.toExposed (P : Set (Space d))
  convex' := ContinuousLinearMap.toExposed.isExposed.convex P.convex
  isCompact' := ContinuousLinearMap.toExposed.isExposed.isCompact P.isCompact
  nonempty' := exposed_nonempty P F.normal

@[simp] theorem coe_part (F : Q.Face) (P : Body d) :
    (F.part P : Set (Space d)) = F.normal.toExposed (P : Set (Space d)) := rfl

theorem finite_part (F : Q.Face) : IsFiniteHull (F.part Q.body : Set (Space d)) :=
  Q.finite.exposed F.normal

theorem summand_part (F : Q.Face) {P : Body d} (h : Q.IsTest P) :
    IsSummand (F.part Q.body) (F.part P) := by
  obtain ⟨r, A, hr, he⟩ := h.summand (F.j_pos.trans_le F.j_le)
  refine ⟨r, F.part A, hr, ConvexBody.ext ?_⟩
  rw [ConvexBody.coe_smul, coe_part, ← PolytopeFaces.exposed_smul _ _ hr,
    ← ConvexBody.coe_smul, he, ConvexBody.coe_add, PolytopeFaces.exposed_add]
  rfl

private theorem perturb_support (F : Q.Face) (w : Normal d) :
    ∃ t : ℝ, 0 < t ∧ F.normal + t • w ≠ 0 ∧
      (F.normal + t • w).toExposed (Q.body : Set (Space d)) ⊆ F.val := by
  obtain ⟨x, hx, hw⟩ := exists_support (F.part Q.body) w
  have hx' : x ∈ F.val := F.normal_exposes.le hx
  obtain ⟨S, hS, hQ⟩ := Q.finite
  have hb : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ S, 0 < t →
      (F.normal + (2 * t) • w) y ≤ (F.normal + (2 * t) • w) x := by
    refine (eventually_all_finite hS).mpr fun y hy => ?_
    have hq : y ∈ Q.body := by
      change y ∈ (Q.body : Set (Space d))
      rw [hQ]
      exact subset_convexHull ℝ _ hy
    rcases (hx.2 y hq).eq_or_lt with he | hl
    · have hmem : y ∈ F.part Q.body := ⟨hq, fun z hz => (hx.2 z hz).trans_eq he.symm⟩
      have hyw := le_support _ w hmem
      refine Eventually.of_forall fun t ht => ?_
      change F.normal y + 2 * t * w y ≤ F.normal x + 2 * t * w x
      rw [he, hw]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hyw (by positivity)) _
    · have hc : Continuous (fun t : ℝ => (F.normal + (2 * t) • w) x -
          (F.normal + (2 * t) • w) y) := by fun_prop
      have hz : 0 < (F.normal + (2 * (0 : ℝ)) • w) x -
          (F.normal + (2 * (0 : ℝ)) • w) y := by simpa using sub_pos.mpr hl
      filter_upwards [(hc.tendsto 0).eventually (Ioi_mem_nhds hz)] with t ht
      exact fun _ => (sub_pos.mp ht).le
  have hc : Continuous (fun t : ℝ => F.normal + t • w) := by fun_prop
  have ht := hc.tendsto (0 : ℝ)
  simp only [zero_smul, add_zero] at ht
  obtain ⟨t, ht0, hne, hbound⟩ :=
    ((ht.eventually (isOpen_ne.mem_nhds F.normal_ne)).and hb).exists_gt
  refine ⟨t, ht0, hne, fun y hy => ?_⟩
  have hyq := hy.1
  rw [hQ] at hyq
  have he : (F.normal + (2 * t) • w) y ≤ (F.normal + (2 * t) • w) x :=
    convexHull_min (fun z hz => hbound z hz ht0)
      (convex_halfSpace_le (F.normal + (2 * t) • w).toLinearMap.isLinear _) hyq
  have hyx := hy.2 x (F.exposed.isExtreme.subset hx')
  change F.normal y + 2 * t * w y ≤ F.normal x + 2 * t * w x at he
  change F.normal x + t * w x ≤ F.normal y + t * w y at hyx
  exact F.normal_exposes.le ⟨hy.1, fun z hz => (hx.2 z hz).trans (by linarith only [he, hyx])⟩

/-- The subface index depends on the defining polytope and the direction on
the face. It works for all tests, including those with collapsed faces. -/
theorem subface (F : Q.Face) (w : Normal d) :
    ∃ G : Q.Face, G.val ⊆ F.val ∧ ∀ P : Body d, Q.IsTest P →
      (G.part P : Set (Space d)) = w.toExposed (F.part P : Set (Space d)) := by
  obtain ⟨t, ht, hne, hsub⟩ := F.perturb_support w
  let G := Q.face (F.normal + t • w) hne
  refine ⟨G, hsub, fun P hP => ?_⟩
  have hm : (F.normal + t • w).toExposed (P : Set (Space d)) ⊆
      F.normal.toExposed (P : Set (Space d)) :=
    G.exposed_subset hP rfl (hsub.trans F.normal_exposes.ge)
  have heq (x y : Space d) (hx : x ∈ F.part P) (hy : y ∈ F.part P) :
      (F.normal + t • w) x ≤ (F.normal + t • w) y ↔ w x ≤ w y := by
    have hu : F.normal x = F.normal y := le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
    change F.normal x + t * w x ≤ F.normal y + t * w y ↔ _
    rw [hu, add_le_add_iff_left, mul_le_mul_iff_right₀ ht]
  rw [coe_part, ← G.test_face_eq hP (u := F.normal + t • w) rfl]
  ext x
  constructor
  · intro hx
    exact ⟨hm hx, fun y hy => (heq y x hy (hm hx)).mp (hx.2 y hy.1)⟩
  · intro hx
    obtain ⟨y, hy⟩ := exposed_nonempty P (F.normal + t • w)
    exact ⟨hx.1.1, fun z hz => (hy.2 z hz).trans ((heq y x (hm hy) hx.1).mpr (hx.2 y (hm hy)))⟩

/-- Projected test faces in the current space of a flag. -/
def projected (F : Q.Face) (T : Space d →L[ℝ] E) (P : Body d) : ConvexBody E :=
  mapBody T (F.part P)

theorem projected_finite (F : Q.Face) (T : Space d →L[ℝ] E) :
    IsFiniteHull (F.projected T Q.body : Set E) :=
  F.finite_part.linear_image T.toLinearMap

theorem projected_summand (F : Q.Face) (T : Space d →L[ℝ] E) {P : Body d} (hP : Q.IsTest P) :
    IsSummand (F.projected T Q.body) (F.projected T P) :=
  (F.summand_part hP).image T

/-- One step down a flag of exposed faces. On their directions the successive
kernel projections remain injective. -/
theorem descend [FiniteDimensional ℝ E] (F : Q.Face) {T : Space d →L[ℝ] E}
    (hi : Set.InjOn T F.directions) (u : E →L[ℝ] ℝ) (v : E) (hv : u v = 1) :
    ∃ (G : Q.Face) (S : Space d →L[ℝ] LinearMap.ker u.toLinearMap),
      G.val ⊆ F.val ∧ Set.InjOn S G.directions ∧ ∀ P : Body d, Q.IsTest P →
        kernelBody (F.projected T P) u v hv = G.projected S P := by
  obtain ⟨G, hG, he⟩ := F.subface (u.comp T)
  let S := (LinearFrame.kernelPart u v hv).toContinuousLinearMap.comp T
  have hdir : G.directions ≤ F.directions := vectorSpan_mono ℝ hG
  have hk : ∀ x ∈ G.directions, u (T x) = 0 := by
    have hg : G.val = (u.comp T).toExposed F.val := by
      simpa only [coe_part, G.normal_exposes, F.normal_exposes] using he Q.body Q.test_self
    have hh : G.directions ≤ LinearMap.ker (u.comp T).toLinearMap := by
      rw [directions, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [hg] at hx hy
      change (u.comp T) (x - y) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (le_antisymm (hy.2 x hx.1) (hx.2 y hy.1))
    exact fun _ hx => hh hx
  refine ⟨G, S, hG, ?_, fun P hP => ?_⟩
  · intro x hx y hy hxy
    apply hi (hdir hx) (hdir hy)
    have h := congrArg Subtype.val hxy
    change T x - u (T x) • v = T y - u (T y) • v at h
    simpa only [hk x hx, hk y hy, zero_smul, sub_zero] using h
  · apply ConvexBody.ext
    have hs : u.toExposed (T '' (F.part P : Set (Space d))) = T '' (G.part P : Set (Space d)) := by
      rw [he P hP]
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩
        exact ⟨x, ⟨hx, fun y hy => hz _ ⟨y, hy, rfl⟩⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact hx.2 y hy
    change LinearFrame.kernelPart u v hv '' u.toExposed (T '' (F.part P : Set (Space d))) =
      S '' (G.part P : Set (Space d))
    rw [hs, Set.image_image]
    rfl

end Fan.Face

end Papers.HeineShephard.Comparison

end
