/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.ConeSeven.ClosedCone
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The facets of the three-dimensional orthant

A facet is a maximal proper convex face. We use the open-segment
definition of an extreme subset. The relative interior below is the
actual topological interior taken inside the affine span.
-/

open Set Filter Topology

noncomputable section

namespace Cubical.ConeSeven

/-- Maximal proper convex face, without a prior assumption of exposedness. -/
def Facet (K F : Set Triple) : Prop :=
  Convex ℝ F ∧ IsExtreme ℝ K F ∧ F ≠ K ∧
    ∀ G, Convex ℝ G → IsExtreme ℝ K G → G ≠ K → F ⊆ G → G ⊆ F

/-- The part of the nonnegative orthant with coordinate `i` zero. -/
def coordinateFacet (i : Fin 3) : Set Triple := {x | x ∈ orthant ∧ x i = 0}

theorem axis_mem_orthant (i : Fin 3) : axis i ∈ orthant :=
  mem_orthant.mpr fun j => by rw [axis_apply]; split <;> norm_num

@[simp] theorem axis_mem_facet (i j : Fin 3) : axis j ∈ coordinateFacet i ↔ i ≠ j := by
  change (axis j ∈ orthant ∧ axis j i = 0) ↔ _
  rw [and_iff_right (axis_mem_orthant j), axis_apply]
  simp

theorem coordinateFacet_convex (i : Fin 3) : Convex ℝ (coordinateFacet i) := by
  intro x hx y hy a b ha hb he
  refine ⟨orthant.convex hx.1 hy.1 ha hb he, ?_⟩
  simp [hx.2, hy.2]

theorem coordinateFacet_extreme (i : Fin 3) :
    IsExtreme ℝ (orthant : Set Triple) (coordinateFacet i) := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro x hx y hy z hz ⟨a, b, ha, hb, _, rfl⟩
  refine ⟨hx, ?_⟩
  have he : a * x i + b * y i = 0 := hz.2
  have hn := mul_nonneg hb.le ((mem_orthant.mp hy) i)
  apply le_antisymm _ (mem_orthant.mp hx i)
  exact nonpos_of_mul_nonpos_right (by linarith : a * x i ≤ 0) ha

theorem coordinateFacet_proper (i : Fin 3) : coordinateFacet i ≠ (orthant : Set Triple) := by
  intro h
  exact ((axis_mem_facet i i).mp (h.symm.subset (axis_mem_orthant i))) rfl

theorem coordinateFacet_le {i j : Fin 3} (h : coordinateFacet i ⊆ coordinateFacet j) :
    i = j := by
  by_contra hn
  exact ((axis_mem_facet j j).mp (h ((axis_mem_facet i j).mpr hn))) rfl

/-- A face containing an interior point is the whole orthant. -/
private theorem full_of_positive {F : Set Triple}
    (hf : IsExtreme ℝ (orthant : Set Triple) F) {x : Triple} (hx : x ∈ F)
    (hp : ∀ i, 0 < x i) : F = (orthant : Set Triple) := by
  apply Set.Subset.antisymm hf.subset
  intro y hy
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t < 1 ∧ ∀ i, t * y i < x i := by
    refine (gt_mem_nhds one_pos : ∀ᶠ t : ℝ in 𝓝 0, t < 1).and (eventually_all.mpr ?_)
    intro i
    exact (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using hp i)
  obtain ⟨t, ⟨ht, ht'⟩, ht0⟩ := ((hsmall.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  let z := (1 - t)⁻¹ • (x - t • y)
  have hc := sub_pos.mpr ht
  have hz : z ∈ orthant := mem_orthant.mpr fun i =>
    mul_nonneg (inv_nonneg.mpr hc.le) (sub_nonneg.mpr (ht' i).le)
  apply hf.left_mem_of_mem_openSegment hy hz hx
  refine ⟨t, 1 - t, ht0, hc, by ring, ?_⟩
  rw [show z = _ from rfl, smul_inv_smul₀ hc.ne', add_sub_cancel]

/-- Every proper convex face misses at least one coordinate. -/
theorem subset_coordinateFacet {F : Set Triple} (hc : Convex ℝ F)
    (hf : IsExtreme ℝ (orthant : Set Triple) F) (hn : F ≠ (orthant : Set Triple)) :
    ∃ i, F ⊆ coordinateFacet i := by
  by_contra! h
  have he (i : Fin 3) : ∃ x ∈ F, 0 < x i := by
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (h i)
    exact ⟨x, hx, lt_of_le_of_ne (mem_orthant.mp (hf.subset hx) i)
      (fun he => hx' ⟨hf.subset hx, he.symm⟩)⟩
  choose x hx hp using he
  have hmid {a b : Triple} (ha : a ∈ F) (hb : b ∈ F) :
      (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ F :=
    hc ha hb (by norm_num) (by norm_num) (by norm_num)
  apply hn
  apply full_of_positive hf (hmid (hx 0) (hmid (hx 1) (hx 2)))
  intro i
  have hz (j : Fin 3) := mem_orthant.mp (hf.subset (hx j)) i
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
  · linarith [hp 0]
  · linarith [hp 1]
  · linarith [hp 2]

theorem coordinateFacet_facet (i : Fin 3) : Facet orthant (coordinateFacet i) := by
  refine ⟨coordinateFacet_convex _, coordinateFacet_extreme _, coordinateFacet_proper _, ?_⟩
  intro G hc hf hn hs
  obtain ⟨j, hj⟩ := subset_coordinateFacet hc hf hn
  rwa [coordinateFacet_le (hs.trans hj)]

theorem facet_iff_coordinateFacet (F : Set Triple) :
    Facet orthant F ↔ ∃ i, F = coordinateFacet i := by
  constructor
  · rintro ⟨hc, hf, hn, hm⟩
    obtain ⟨i, hi⟩ := subset_coordinateFacet hc hf hn
    exact ⟨i, Set.Subset.antisymm hi (hm _ (coordinateFacet_convex _)
      (coordinateFacet_extreme _) (coordinateFacet_proper _) hi)⟩
  rintro ⟨i, rfl⟩
  exact coordinateFacet_facet i

private theorem span_zero (i : Fin 3) {x : Triple}
    (hx : x ∈ affineSpan ℝ (coordinateFacet i)) : x i = 0 := by
  let L : Triple →ₗ[ℝ] ℝ := LinearMap.proj i
  have he : affineSpan ℝ (coordinateFacet i) ≤ L.ker.toAffineSubspace :=
    affineSpan_le.mpr (fun _ h => h.2)
  exact he hx

private theorem interior_positive {i j : Fin 3} {x : Triple}
    (hx : x ∈ intrinsicInterior ℝ (coordinateFacet i)) (hj : j ≠ i) : 0 < x j := by
  obtain ⟨p, hp, rfl⟩ := mem_intrinsicInterior.mp hx
  let U := affineSpan ℝ (coordinateFacet i)
  have ha : axis j ∈ U := subset_affineSpan ℝ _ ((axis_mem_facet i j).mpr hj.symm)
  have h0 : (0 : Triple) ∈ U :=
    subset_affineSpan ℝ _ (show (0 : Triple) ∈ coordinateFacet i from ⟨orthant.zero_mem, rfl⟩)
  let f (t : ℝ) : U := ⟨t • ((0 : Triple) - axis j) + p.val,
    U.smul_vsub_vadd_mem t h0 ha p.property⟩
  have hc : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have he : f 0 = p := by apply Subtype.ext; simp [f]
  have hs : ∀ᶠ t : ℝ in 𝓝 0, (f t).val ∈ coordinateFacet i := by
    refine hc.continuousAt.eventually_mem (x := 0)
      (s := Subtype.val ⁻¹' coordinateFacet i) ?_
    rw [he]
    exact mem_interior_iff_mem_nhds.mp hp
  obtain ⟨t, ht, ht'⟩ := ((hs.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have hn := mem_orthant.mp ht.1 j
  simp [f] at hn
  linarith [show 0 < t from ht']

/-- The relative interior requires strict positivity in both remaining
coordinates. -/
theorem mem_coordinateFacet_interior {i : Fin 3} {x : Triple} :
    x ∈ intrinsicInterior ℝ (coordinateFacet i) ↔
      x i = 0 ∧ ∀ j, j ≠ i → 0 < x j := by
  constructor
  · intro hx
    exact ⟨(intrinsicInterior_subset hx).2, fun _ hj => interior_positive hx hj⟩
  rintro ⟨hz, hp⟩
  have hx : x ∈ coordinateFacet i := by
    refine ⟨mem_orthant.mpr fun j => ?_, hz⟩
    by_cases hj : j = i
    · exact (hj.symm ▸ hz).ge
    exact (hp j hj).le
  let U := affineSpan ℝ (coordinateFacet i)
  let p : U := ⟨x, subset_affineSpan ℝ _ hx⟩
  refine mem_intrinsicInterior.mpr ⟨p, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
  have he : ∀ᶠ q : U in 𝓝 p, ∀ j, j ≠ i → 0 < q.val j := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have hc : Continuous (fun q : U => q.val j) :=
      (continuous_apply j).comp continuous_subtypeVal
    exact (continuousAt_const.eventually_lt hc.continuousAt (hp j hj)).mono fun _ h _ => h
  filter_upwards [he] with q hq
  have eq := span_zero i q.property
  refine ⟨mem_orthant.mpr fun j => ?_, eq⟩
  by_cases hj : j = i
  · subst j
    exact eq.ge
  exact (hq j hj).le

end Cubical.ConeSeven

end
end Papers.arxiv_2612_40165
