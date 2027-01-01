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

public import Papers.HeineShephard.Five.Grid

/-!
# The cone convention in §5.1

A normal in the relative interior exposes exactly the indexing face.
The entire closed cone is allowed for the support differences, including
normals exposing a larger face. Its dimension equals the codimension of
the indexing face.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Fan.Face

open VolumePolynomials Module Filter
open scoped Topology

variable {d : ℕ} {Q : Fan d} (F : Q.Face)

theorem convex_cone : Convex ℝ F.cone := by
  intro u hu v hv a b ha hb _
  exact (F.mem_cone _).mpr fun x hx y hy => add_le_add
    (mul_le_mul_of_nonneg_left ((F.mem_cone _).mp hu x hx y hy) ha)
    (mul_le_mul_of_nonneg_left ((F.mem_cone _).mp hv x hx y hy) hb)

/-- The span of the normals is the annihilator of the direction space of F. -/
theorem span_cone :
    Submodule.span ℝ ((fun u : Normal d => u.toLinearMap) '' F.cone) =
      F.directions.dualAnnihilator := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact F.annihilates hu
  intro v hv
  let V := Submodule.span ℝ ((fun u : Normal d => u.toLinearMap) '' F.cone)
  have h (u : Normal d) (hu : u ∈ F.cone) : u.toLinearMap ∈ V :=
    Submodule.subset_span ⟨u, hu, rfl⟩
  obtain ⟨t, ht, hm⟩ := (F.perturb F.normal_exposes
    (v := v.toContinuousLinearMap) hv).exists_gt
  have he : F.normal.toLinearMap + t • v ∈ V := h _ hm
  have hh : t • v ∈ V := by
    simpa only [add_sub_cancel_left] using V.sub_mem he (h _ F.normal_mem)
  simpa only [inv_smul_smul₀ ht.ne'] using V.smul_mem t⁻¹ hh

theorem dimension_cone :
    finrank ℝ (Submodule.span ℝ ((fun u : Normal d => u.toLinearMap) '' F.cone)) = F.j := by
  rw [F.span_cone, F.rank_normal]

theorem relative_interior {u : Normal d} :
    u ∈ intrinsicInterior ℝ F.cone ↔ u.toExposed (Q.body : Set (Space d)) = F.val := by
  constructor
  · intro hu
    have hu' := intrinsicInterior_subset hu
    refine Set.Subset.antisymm ?_ hu'
    obtain ⟨z, hz, rfl⟩ := mem_intrinsicInterior.mp hu
    let w (t : ℝ) : affineSpan ℝ F.cone := ⟨z.val + t • (z.val - F.normal), by
      simpa only [vsub_eq_sub, vadd_eq_add, add_comm] using
        (affineSpan ℝ F.cone).smul_vsub_vadd_mem t z.property
          (subset_affineSpan ℝ F.cone F.normal_mem) z.property⟩
    have hw : Continuous w := by unfold w; fun_prop
    have ht := hw.tendsto 0
    rw [show w 0 = z from Subtype.ext (by simp [w])] at ht
    obtain ⟨t, ht, hm⟩ := (ht.eventually (mem_interior_iff_mem_nhds.mp hz)).exists_gt
    obtain ⟨p, hp⟩ := F.nonempty
    intro x hx
    have h₁ := (F.mem_cone _).mp (show (w t).val ∈ F.cone from hm) p hp x hx.1
    have h₂ : z.val p ≤ z.val x := hx.2 p (hu' hp).1
    change z.val x + t * (z.val x - F.normal x) ≤
      z.val p + t * (z.val p - F.normal p) at h₁
    have h₃ : F.normal p ≤ F.normal x := by nlinarith
    exact F.normal_exposes.le ⟨hx.1, fun y hy => ((F.normal_mem hp).2 y hy).trans h₃⟩
  · intro he
    obtain ⟨v, hv⟩ := (intrinsicInterior_nonempty F.convex_cone).mpr ⟨0, F.zero_mem⟩
    have h : (u - v).toLinearMap ∈ F.directions.dualAnnihilator :=
      F.directions.dualAnnihilator.sub_mem (F.annihilates he.ge)
        (F.annihilates (intrinsicInterior_subset hv))
    obtain ⟨t, ht, hm⟩ := (F.perturb he h).exists_gt
    apply F.convex_cone.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hv (subset_intrinsicClosure hm)
    refine ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, ?_, ?_⟩
    · field_simp
      ring
    · ext x
      change t / (1 + t) * v x + 1 / (1 + t) * (u x + t * (u x - v x)) = u x
      field_simp
      ring

end Papers.HeineShephard.Comparison.Fan.Face

namespace Papers.HeineShephard.Comparison

open VolumePolynomials VolumePolynomials.PolytopeFaces
open scoped Pointwise

/-- The cones of the grid zonotope are exactly the closed sign cones of
the hyperplane arrangement. The opposite lattice point accounts for the
nonpositive signs, so signs which start at zero must remain zero. -/
theorem grid_cone_iff {d s : ℕ} (hs : 0 < s) (F : (gridFan d hs).Face) (u : Normal d) :
    u ∈ F.cone ↔ ∀ z : LatticeBox d (2 * s), 0 ≤ F.normal (latticePoint z) →
      0 ≤ u (latticePoint z) := by
  refine ⟨fun hu z hz => lattice_sign hs F z hz hu, fun h => ?_⟩
  have he (z : LatticeBox d (2 * s)) :
      ∃ r : ℝ, 0 ≤ r ∧ u (latticePoint z) = r * F.normal (latticePoint z) := by
    have hl (hz : F.normal (latticePoint z) ≤ 0) : u (latticePoint z) ≤ 0 := by
      let w : LatticeBox d (2 * s) := fun i =>
        ⟨-(z i).val, by obtain ⟨_, _⟩ := (z i).property; constructor <;> omega⟩
      have hw : latticePoint w = -latticePoint z := by ext; simp [w, latticePoint]
      simpa only [hw, map_neg, neg_nonneg] using
        h w (by rw [hw, map_neg, neg_nonneg]; exact hz)
    rcases lt_trichotomy (F.normal (latticePoint z)) 0 with hz | hz | hz
    · exact ⟨_, div_nonneg_of_nonpos (hl hz.le) hz.le, (div_mul_cancel₀ _ hz.ne).symm⟩
    · exact ⟨0, le_rfl, by rw [zero_mul]; exact le_antisymm (hl hz.le) (h _ hz.ge)⟩
    · exact ⟨_, div_nonneg (h _ hz.le) hz.le, (div_mul_cancel₀ _ hz.ne').symm⟩
  have hseg (z : LatticeBox d (2 * s)) :
      F.normal.toExposed (axis d s z : Set (Space d)) ⊆
        u.toExposed (axis d s z : Set (Space d)) := by
    obtain ⟨r, hr, hz⟩ := he z
    have hc (x) (hx : x ∈ axis d s z) : u x = r * F.normal x := by
      rcases hx with ⟨a, b, _, _, _, rfl⟩
      simp only [map_add, map_smul, map_neg, smul_eq_mul, hz]
      ring
    exact fun x hx => ⟨hx.1, fun y hy => by
      rw [hc _ hy, hc _ hx.1]
      exact mul_le_mul_of_nonneg_left (hx.2 y hy) hr⟩
  change F.val ⊆ u.toExposed ((∑ z, axis d s z : Body d) : Set (Space d))
  rw [← F.normal_exposes]
  change F.normal.toExposed ((∑ z, axis d s z : Body d) : Set (Space d)) ⊆ _
  rw [coe_sum_body, exposed_sum, exposed_sum]
  generalize (Finset.univ : Finset (LatticeBox d (2 * s))) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    rw [Finset.sum_insert hz, Finset.sum_insert hz]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hseg z hx, y, ih hy, rfl⟩

end Papers.HeineShephard.Comparison

end
