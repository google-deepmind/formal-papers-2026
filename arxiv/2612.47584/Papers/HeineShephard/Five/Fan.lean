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

public import Papers.HeineShephard.VolumePolynomial.BerwaldLevelSets
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence

/-!
# The normal fan and its test polytopes

A nonzero cone is indexed by the exposed face at any normal in its relative
interior. Boundary normals are allowed when evaluating the support function.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials
open Set MeasureTheory Finset
open scoped Pointwise ENNReal

variable {n d : ℕ}

open VolumePolynomials.PolytopeGeometry

/-- A normal vector is represented by its real linear functional. -/
abbrev Normal (d : ℕ) := Space d →L[ℝ] ℝ

/-- A full-dimensional polytope defining a normal fan. -/
structure Fan (d : ℕ) where
  /-- The polytope whose support function defines the fan. -/
  body : Body d
  /-- The body is a polytope. -/
  finite : IsFiniteHull (body : Set (Space d))
  /-- No lower-dimensional ambient subspace is needed. -/
  full : (interior (body : Set (Space d))).Nonempty

theorem mem_exposed (P : Body d) (u : Normal d) (x : Space d) :
    x ∈ u.toExposed (P : Set (Space d)) ↔ x ∈ P ∧ u x = BodySupport.support P u := by
  rw [exposed_eq_support_level P.isCompact P.nonempty]
  rfl

theorem exposed_nonempty (P : Body d) (u : Normal d) :
    (u.toExposed (P : Set (Space d))).Nonempty := by
  obtain ⟨x, hx, hu⟩ := BodySupport.exists_support P u
  exact ⟨x, (mem_exposed P u x).mpr ⟨hx, hu⟩⟩

/-- The nonempty proper faces are the indices of the nonzero cones. -/
abbrev Fan.Face (Q : Fan d) :=
  {A : Set (Space d) // ∃ u : Normal d, u ≠ 0 ∧ u.toExposed (Q.body : Set (Space d)) = A}

namespace Fan

variable {Q : Fan d}

/-- Face of `Q` selected by a nonzero normal. -/
def face (Q : Fan d) (u : Normal d) (hu : u ≠ 0) : Q.Face :=
  ⟨u.toExposed (Q.body : Set (Space d)), u, hu, rfl⟩

namespace Face

/-- One normal exposing exactly this face. -/
def normal (F : Q.Face) : Normal d := F.property.choose

theorem normal_ne (F : Q.Face) : F.normal ≠ 0 := F.property.choose_spec.1

theorem normal_exposes (F : Q.Face) :
    F.normal.toExposed (Q.body : Set (Space d)) = F.val := F.property.choose_spec.2

theorem exposed (F : Q.Face) : IsExposed ℝ (Q.body : Set (Space d)) F.val := by
  rw [← F.normal_exposes]
  exact ContinuousLinearMap.toExposed.isExposed

theorem nonempty (F : Q.Face) : F.val.Nonempty := by
  rw [← F.normal_exposes]
  exact exposed_nonempty _ _

/-- All supporting normals maximizing on the face, including boundary directions. -/
def cone (F : Q.Face) : Set (Normal d) :=
  {u | F.val ⊆ u.toExposed (Q.body : Set (Space d))}

theorem mem_cone (F : Q.Face) (u : Normal d) :
    u ∈ F.cone ↔ ∀ x ∈ F.val, ∀ y ∈ Q.body, u y ≤ u x := by
  exact ⟨fun h x hx => (h hx).2, fun h x hx => ⟨F.exposed.isExtreme.subset hx, h x hx⟩⟩

theorem normal_mem (F : Q.Face) : F.normal ∈ F.cone := F.normal_exposes.ge

theorem zero_mem (F : Q.Face) : (0 : Normal d) ∈ F.cone :=
  (F.mem_cone _).mpr (fun _ _ _ _ => le_rfl)

theorem smul_mem (F : Q.Face) {u : Normal d} (hu : u ∈ F.cone) {r : ℝ} (hr : 0 ≤ r) :
    r • u ∈ F.cone :=
  (F.mem_cone _).mpr (fun x hx y hy => mul_le_mul_of_nonneg_left
    ((F.mem_cone _).mp hu x hx y hy) hr)

theorem closed (F : Q.Face) : IsClosed F.cone := by
  have he : F.cone = ⋂ x ∈ F.val, ⋂ y ∈ Q.body, {u : Normal d | u y ≤ u x} := by
    ext u
    simp only [F.mem_cone, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

/-- Direction space of the exposed face. -/
def directions (F : Q.Face) := vectorSpan ℝ F.val

/-- Dimension of its normal cone. -/
def j (F : Q.Face) : ℕ := d - Module.finrank ℝ F.directions

theorem annihilates (F : Q.Face) {u : Normal d} (hu : u ∈ F.cone) :
    u.toLinearMap ∈ F.directions.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  change F.directions ≤ LinearMap.ker u.toLinearMap
  rw [directions, vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change u (x - y) = 0
  rw [map_sub, ((mem_exposed _ u _).mp (hu hx)).2, ((mem_exposed _ u _).mp (hu hy)).2,
    sub_self]

theorem rank_normal (F : Q.Face) : Module.finrank ℝ F.directions.dualAnnihilator = F.j := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq F.directions
  simp only [Module.finrank_pi, Fintype.card_fin] at h
  unfold j
  omega

theorem j_pos (F : Q.Face) : 0 < F.j := by
  rw [← F.rank_normal]
  exact Module.finrank_pos_iff.mpr
    ⟨⟨F.normal.toLinearMap, F.annihilates F.normal_mem⟩, 0,
      fun h => F.normal_ne (by ext x; exact DFunLike.congr_fun (congrArg Subtype.val h) x)⟩

theorem j_le (F : Q.Face) : F.j ≤ d := Nat.sub_le _ _

end Face

/-- Finiteness of the cones follows by taking subsets of the vertex set. -/
instance (Q : Fan d) : Fintype Q.Face := by
  refine Set.Finite.fintype (s := {A : Set (Space d) | ∃ u : Normal d, u ≠ 0 ∧
    u.toExposed (Q.body : Set (Space d)) = A}) ?_
  apply (Q.finite.finite_extremePoints.powerset.image
    (fun s => closure (convexHull ℝ s))).subset
  intro A h
  let F : Q.Face := ⟨A, h⟩
  exact ⟨A.extremePoints ℝ, F.exposed.isExtreme.extremePoints_subset_extremePoints,
    closure_convexHull_extremePoints (F.exposed.isCompact Q.body.isCompact)
      (F.exposed.convex Q.body.convex)⟩

/-- A test polytope has a support function linear on each cone of the fan.
The supporting point can depend on the cone. -/
structure IsTest (Q : Fan d) (P : Body d) : Prop where
  /-- The test polytope may be degenerate. -/
  finite : IsFiniteHull (P : Set (Space d))
  /-- A single linear form gives the support values throughout one cone. -/
  linear : ∀ F : Q.Face, ∃ p : Space d, ∀ u ∈ F.cone, BodySupport.support P u = u p

theorem test_self (Q : Fan d) : Q.IsTest Q.body := by
  refine ⟨Q.finite, fun F => ?_⟩
  obtain ⟨x, hx⟩ := F.nonempty
  exact ⟨x, fun u hu => ((mem_exposed _ u _).mp (hu hx)).2.symm⟩

end Fan

end Papers.HeineShephard.Comparison

end
