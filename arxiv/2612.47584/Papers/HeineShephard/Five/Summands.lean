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

public import Papers.HeineShephard.Five.Lists
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

/-!
# Summands of a homothet

A test polytope is a summand of a sufficiently large multiple of the
polytope defining the fan. This lets us keep the facet list fixed even
when some faces of a test polytope disappear.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport PolytopeGeometry
open Set MeasureTheory Module Filter
open scoped Pointwise Topology

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The second body is a Minkowski summand of a positive homothet of the first. -/
def IsSummand (R P : ConvexBody E) : Prop :=
  ∃ (r : ℝ) (A : ConvexBody E), 0 < r ∧ r • R = P + A

namespace IsSummand

variable {R P B : ConvexBody E}

theorem of_add {A : ConvexBody E} (h : R = P + A) : IsSummand R P :=
  ⟨1, A, one_pos, (one_smul ℝ _).trans h⟩

theorem self (R : ConvexBody E) : IsSummand R R := of_add (add_zero _).symm

theorem zero (R : ConvexBody E) : IsSummand R 0 := of_add (zero_add _).symm

theorem trans (h : IsSummand R P) (h' : IsSummand P B) : IsSummand R B := by
  obtain ⟨r, A, hr, ha⟩ := h
  obtain ⟨s, C, hs, hc⟩ := h'
  refine ⟨s * r, C + s • A, mul_pos hs hr, ?_⟩
  rw [← smul_smul, ha, smul_add, hc, add_assoc]

theorem add (h : IsSummand R P) (h' : IsSummand R B) : IsSummand R (P + B) := by
  obtain ⟨r, A, hr, ha⟩ := h
  obtain ⟨s, C, hs, hc⟩ := h'
  refine ⟨r + s, A + C, add_pos hr hs, ?_⟩
  rw [body_add_smul R hr.le hs.le, ha, hc]
  ac_rfl

theorem smul (h : IsSummand R P) {t : ℝ} (ht : 0 ≤ t) : IsSummand R (t • P) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [body_zero_smul]
    exact zero R
  obtain ⟨r, A, hr, ha⟩ := h
  exact ⟨t * r, t • A, mul_pos ht hr, by rw [← smul_smul, ha, smul_add]⟩

theorem point (R : ConvexBody E) (x : E) : IsSummand R (pointBody x) := by
  apply of_add (A := translateBody (-x) R)
  change R = translateBody x (translateBody (-x) R)
  rw [translateBody_translate, add_neg_cancel, translateBody_zero]

theorem translate (h : IsSummand R P) (x : E) : IsSummand R (translateBody x P) :=
  (point R x).add h

theorem of_translate (h : IsSummand R P) (x : E) : IsSummand (translateBody x R) P :=
  (of_add (A := pointBody x) (show translateBody x R = R + pointBody x from add_comm _ _)).trans h

theorem weighted {n : ℕ} {K : Fin n → ConvexBody E} (h : ∀ i, IsSummand R (K i))
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) : IsSummand R (∑ i, x i • K i) :=
  Finset.sum_induction (fun i => x i • K i) (IsSummand R)
    (fun _ _ ha hb => ha.add hb) (zero R) fun i _ => (h i).smul (hx i)

theorem image (h : IsSummand R P) (T : E →L[ℝ] H) :
    IsSummand (mapBody T R) (mapBody T P) := by
  obtain ⟨r, A, hr, he⟩ := h
  exact ⟨r, mapBody T A, hr, by rw [← mapBody_smul, he, mapBody_add]⟩

/-- A list of inequalities for a polytope also describes each summand,
with the support values of the summand as right hand sides. -/
theorem display (h : IsSummand R P) {ι : Type} {u : ι → E →L[ℝ] ℝ}
    (hu : ∀ x : E, x ∈ R ↔ ∀ i, u i x ≤ support R (u i)) (x : E) :
    x ∈ P ↔ ∀ i, u i x ≤ support P (u i) := by
  obtain ⟨r, A, hr, he⟩ := h
  refine ⟨fun hx i => le_support _ _ hx, fun hx => (mem_iff_le_support P).mpr fun w => ?_⟩
  obtain ⟨y, hy, hw⟩ := exists_support A w
  have hm : r⁻¹ • (x + y) ∈ R := by
    refine (hu _).mpr fun i => ?_
    rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hr, mul_comm,
      ← support_smul _ _ hr.le, he, support_add, map_add]
    exact add_le_add (hx i) (le_support _ _ hy)
  have hz : x + y ∈ P + A := he ▸
    (show x + y ∈ r • R from ⟨_, hm, smul_inv_smul₀ hr.ne' _⟩)
  have hxy := le_support _ w hz
  rw [map_add, hw, support_add] at hxy
  exact le_of_add_le_add_right hxy

end IsSummand

/-- A finite family of polytopes always has a common full-dimensional
reference polytope containing zero in its interior. -/
theorem common_reference [FiniteDimensional ℝ E] {n : ℕ}
    (K : Fin n → ConvexBody E) (P : ConvexBody E)
    (hK : ∀ i, IsFiniteHull (K i : Set E)) (hP : IsFiniteHull (P : Set E)) :
    ∃ R : ConvexBody E, IsFiniteHull (R : Set E) ∧ (0 : E) ∈ interior (R : Set E) ∧
      (∀ i, IsSummand R (K i)) ∧ IsSummand R P := by
  obtain ⟨A, hA, h0⟩ := exists_finiteHull_with_zero_interior (E := E)
  let S := (∑ i, K i) + P
  obtain ⟨x, hx⟩ := S.nonempty
  have hf : IsFiniteHull (S : Set E) := by
    apply IsFiniteHull.add _ hP
    rw [coe_sum_body]
    exact IsFiniteHull.sum _ _ (fun i _ => hK i)
  have hs : IsSummand (translateBody (-x) (S + A)) S :=
    (IsSummand.of_add (A := A) rfl).of_translate _
  refine ⟨translateBody (-x) (S + A), isFiniteHull_translateBody (hf.add hA) _, ?_,
    fun i => hs.trans ?_, hs.trans (IsSummand.of_add (A := ∑ i, K i) (add_comm _ _))⟩
  · refine interior_mono (s := (A : Set E)) ?_ h0
    intro y hy
    refine (mem_translateBody _ _ _).mpr ?_
    exact ⟨x, hx, y, hy, by rw [sub_neg_eq_add, add_comm]⟩
  · refine IsSummand.of_add (A := (∑ j ∈ Finset.univ.erase i, K j) + P) ?_
    rw [← add_assoc, Finset.add_sum_erase _ _ (Finset.mem_univ _)]

variable {n d : ℕ} {Q : Fan d}

private theorem test_differences {P : Body d} (h : Q.IsTest P)
    (D : Rays d) (x y : Q.Face → Space d)
    (hx : ∀ F, x F ∈ intrinsicInterior ℝ F.val)
    (hy : ∀ F, y F ∈ F.normal.toExposed (P : Set (Space d))) :
    ∃ r : ℝ, 0 < r ∧ ∀ F i,
      D.u i (r • x F - y F) + support P (D.u i) ≤ r * support Q.body (D.u i) := by
  have hall : ∀ᶠ r : ℝ in atTop, ∀ F i,
      D.u i (r • x F - y F) + support P (D.u i) ≤ r * support Q.body (D.u i) := by
    refine eventually_all.mpr fun F => eventually_all.mpr fun i => ?_
    have hq := F.exposed.isExtreme.subset (intrinsicInterior_subset (hx F))
    rcases (le_support Q.body (D.u i) hq).eq_or_lt with he | hl
    · have hp := F.exposed_subset h F.normal_exposes (Fan.Face.active (hx F) he) (hy F)
      have hpy := ((mem_exposed P _ _).mp hp).2
      exact Eventually.of_forall fun r => by
        rw [map_sub, map_smul, smul_eq_mul, he, hpy, sub_add_cancel]
    · have hp := sub_pos.mpr hl
      filter_upwards [eventually_ge_atTop ((support P (D.u i) - D.u i (y F)) /
        (support Q.body (D.u i) - D.u i (x F)))] with r hr
      rw [map_sub, map_smul, smul_eq_mul]
      linarith only [(div_le_iff₀ hp).mp hr]
  exact ((eventually_gt_atTop 0).and hall).exists

/-- On a finite fan, linearity of the support function on each cone gives
an actual Minkowski summand after a common dilation of the defining polytope. -/
theorem Fan.IsTest.summand (hd : 0 < d) {P : Body d} (h : Q.IsTest P) :
    IsSummand Q.body P := by
  classical
  obtain ⟨D, hu⟩ := Q.exists_rays
  choose x hx using fun F : Q.Face =>
    (intrinsicInterior_nonempty (F.exposed.convex Q.body.convex)).mpr F.nonempty
  choose y hy using fun F : Q.Face => exposed_nonempty P F.normal
  obtain ⟨r, hr, hb⟩ := test_differences h D x y hx hy
  let z : Q.Face → Space d := fun F => r • x F - y F
  let u : Normal d := ContinuousLinearMap.proj (⟨0, hd⟩ : Fin d)
  have hne : u ≠ 0 := by
    intro h0
    have hc : u (1 : Space d) = 1 := rfl
    rw [h0] at hc
    exact zero_ne_one hc
  let A := finiteHullBody (Set.range z) (Set.finite_range z)
    ⟨_, Set.mem_range_self (Q.face u hne)⟩
  refine ⟨r, A, hr, le_antisymm ?_ ?_⟩
  · intro w hw
    refine (mem_iff_le_support (P + A)).mpr fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    let F := Q.face v hv
    have hxv := (intrinsicInterior_subset (hx F) : x F ∈ F.val)
    have hq : v (x F) = support Q.body v := ((mem_exposed _ _ _).mp hxv).2
    have ha : z F ∈ A := subset_convexHull ℝ _ (Set.mem_range_self _)
    have hw' := le_support _ v hw
    rw [support_smul _ _ hr.le, ← hq] at hw'
    have hsum : y F + z F = r • x F := by unfold z; abel
    exact hw'.trans (by rw [← smul_eq_mul, ← map_smul, ← hsum]
                        exact le_support (P + A) v ⟨y F, (hy F).1, z F, ha, rfl⟩)
  · rintro _ ⟨p, hp, a, ha, rfl⟩
    refine ⟨r⁻¹ • (p + a), (hu _).mpr fun i => ?_, smul_inv_smul₀ hr.ne' _⟩
    have hz : D.u i a ≤ r * support Q.body (D.u i) - support P (D.u i) := by
      refine convexHull_min (s := Set.range z) ?_
        (convex_halfSpace_le (D.u i).toLinearMap.isLinear _) ha
      rintro _ ⟨F, rfl⟩
      exact le_sub_iff_add_le.mpr (hb F i)
    rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hr, map_add]
    linarith only [hz, le_support P (D.u i) hp]

end Papers.HeineShephard.Comparison

end
