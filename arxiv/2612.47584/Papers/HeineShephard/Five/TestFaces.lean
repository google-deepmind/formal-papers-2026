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

public import Papers.HeineShephard.Five.LargeTest

/-!
# Test faces and relative interiors of cones

A normal exposing exactly F can be moved a short distance in either
direction in the annihilator of F. The resulting inequalities identify
the exposed face of any test polytope and put its differences in the
directions of F. We do not require the test to have the same normal fan.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials
open Set MeasureTheory Module
open scoped Pointwise Topology

variable {n d : ℕ} {Q : Fan d}

open BodySupport Filter

namespace Fan.Face

variable (F : Q.Face)

/-- Along the directions of the normal cone, small perturbations keep
every point of F among the maximizers. -/
theorem perturb {u : Normal d} (he : u.toExposed (Q.body : Set (Space d)) = F.val)
    {v : Normal d} (hv : v.toLinearMap ∈ F.directions.dualAnnihilator) :
    ∀ᶠ t : ℝ in 𝓝 0, u + t • v ∈ F.cone := by
  obtain ⟨p, hp⟩ := F.nonempty
  have heq (x : Space d) (hx : x ∈ F.val) (t : ℝ) :
      (u + t • v) x = (u + t • v) p := by
    have hu : u x = u p := le_antisymm ((he.ge hp).2 x ((he.ge hx).1))
      ((he.ge hx).2 p ((he.ge hp).1))
    have hz : v (x - p) = 0 :=
      (Submodule.mem_dualAnnihilator _).mp hv _ (vsub_mem_vectorSpan ℝ hx hp)
    rw [map_sub] at hz
    change u x + t * v x = u p + t * v p
    rw [hu, sub_eq_zero.mp hz]
  obtain ⟨S, hS, hQ⟩ := Q.finite
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ S, (u + t • v) x ≤ (u + t • v) p := by
    apply (eventually_all_finite hS).mpr
    intro x hx
    by_cases h : x ∈ F.val
    · exact Eventually.of_forall fun t => (heq x h t).le
    have hxq : x ∈ (Q.body : Set (Space d)) := by rw [hQ]; exact subset_convexHull ℝ S hx
    have hlt : u x < u p := by
      refine lt_of_le_of_ne ((he.ge hp).2 x hxq) fun he' => h ?_
      apply he.le
      exact ⟨hxq, fun y hy => ((he.ge hp).2 y hy).trans_eq he'.symm⟩
    have hc : Continuous (fun t : ℝ => (u + t • v) p - (u + t • v) x) := by fun_prop
    have h0 : 0 < (u + (0 : ℝ) • v) p - (u + (0 : ℝ) • v) x := by
      simpa only [zero_smul, add_zero] using sub_pos.mpr hlt
    filter_upwards [(hc.tendsto 0).eventually (Ioi_mem_nhds h0)] with t ht
    exact (sub_pos.mp ht).le
  filter_upwards [hsmall] with t ht
  apply (F.mem_cone _).mpr
  intro z hz y hy
  rw [heq z hz]
  have hy' : y ∈ convexHull ℝ S := hQ ▸ (show y ∈ (Q.body : Set (Space d)) from hy)
  exact convexHull_min (fun x hx => ht x hx)
    (convex_halfSpace_le (u + t • v).toLinearMap.isLinear ((u + t • v) p)) hy'

/-- The selected support form agrees with every point of the test face,
on the entire annihilator, including vectors outside the cone. -/
theorem eval_eq {u : Normal d} (he : u.toExposed (Q.body : Set (Space d)) = F.val)
    {P : Body d} {p : Space d} (hp : ∀ v ∈ F.cone, support P v = v p)
    {x : Space d} (hx : x ∈ u.toExposed (P : Set (Space d)))
    {v : Normal d} (hv : v.toLinearMap ∈ F.directions.dualAnnihilator) :
    v x = v p := by
  have hu : u x = u p := ((mem_exposed _ _ _).mp hx).2.trans (hp u he.ge)
  have hlo (w : Normal d) (hw : w.toLinearMap ∈ F.directions.dualAnnihilator) :
      w x ≤ w p := by
    obtain ⟨t, ht, hm⟩ := (F.perturb he hw).exists_gt
    have h := (le_support P (u + t • w) hx.1).trans_eq (hp _ hm)
    change u x + t * w x ≤ u p + t * w p at h
    rw [hu] at h
    exact le_of_mul_le_mul_left (le_of_add_le_add_left h) ht
  exact le_antisymm (hlo v hv) (neg_le_neg_iff.mp
    (hlo (-v) (F.directions.dualAnnihilator.neg_mem hv)))

theorem exposed_subset {P : Body d} (hP : Q.IsTest P)
    {u : Normal d} (he : u.toExposed (Q.body : Set (Space d)) = F.val)
    {v : Normal d} (hv : v ∈ F.cone) :
    u.toExposed (P : Set (Space d)) ⊆ v.toExposed (P : Set (Space d)) := by
  obtain ⟨p, hp⟩ := hP.linear F
  intro x hx
  exact (mem_exposed _ _ _).mpr
    ⟨hx.1, (F.eval_eq he hp hx (F.annihilates hv)).trans (hp _ hv).symm⟩

theorem test_face_eq {P : Body d} (hP : Q.IsTest P)
    {u : Normal d} (he : u.toExposed (Q.body : Set (Space d)) = F.val) :
    u.toExposed (P : Set (Space d)) = F.normal.toExposed (P : Set (Space d)) := by
  exact Set.Subset.antisymm (F.exposed_subset hP he F.normal_mem)
    (F.exposed_subset hP F.normal_exposes he.ge)

/-- The face of P belongs to a translate of the vector space of F. -/
theorem test_directions {P : Body d} (hP : Q.IsTest P)
    {u : Normal d} (he : u.toExposed (Q.body : Set (Space d)) = F.val) :
    vectorSpan ℝ (u.toExposed (P : Set (Space d))) ≤ F.directions := by
  obtain ⟨p, hp⟩ := hP.linear F
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := F.directions)]
  apply (Submodule.mem_dualCoannihilator _).mpr
  intro v hv
  change v (x - y) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr ((F.eval_eq he hp hx (v := v.toContinuousLinearMap) hv).trans
    (F.eval_eq he hp hy (v := v.toContinuousLinearMap) hv).symm)

end Fan.Face

end Papers.HeineShephard.Comparison

end
