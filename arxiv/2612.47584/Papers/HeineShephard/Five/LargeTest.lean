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

public import Papers.HeineShephard.Five.Compression

/-!
# A test polytope with all faces of the required dimension

A large homothet of Q contains a prescribed ball about the origin. Its
support dominates a fixed multiple of the dual norm. Every projected face
has positive volume, including a vertex measured in dimension zero.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials
open Set MeasureTheory Module
open scoped Pointwise Topology

variable {n d : ℕ} {Q : Fan d}

open BodySupport PolytopeGeometry Metric

theorem support_point (u : Normal d) (p : Space d) :
    support (pointBody p) u = u p := by
  obtain ⟨x, hx, h⟩ := exists_support (pointBody p) u
  have he : x = p := hx
  exact h.symm.trans (congrArg u he)

theorem Fan.IsTest.translate {P : Body d} (h : Q.IsTest P) (v : Space d) :
    Q.IsTest (translateBody v P) := by
  refine ⟨(IsFiniteHull.singleton v).add h.finite, ?_⟩
  intro F
  obtain ⟨p, hp⟩ := h.linear F
  exact ⟨v + p, fun u hu => by rw [translateBody, support_add, support_point, hp u hu, map_add]⟩

theorem Fan.IsTest.smul {P : Body d} (h : Q.IsTest P) {r : ℝ} (hr : 0 ≤ r) :
    Q.IsTest (r • P) := by
  refine ⟨h.finite.smul r, ?_⟩
  intro F
  obtain ⟨p, hp⟩ := h.linear F
  exact ⟨r • p, fun u hu => by rw [support_smul _ _ hr, hp u hu, map_smul, smul_eq_mul]⟩

theorem Fan.IsTest.add {P S : Body d} (h : Q.IsTest P) (h' : Q.IsTest S) :
    Q.IsTest (P + S) := by
  refine ⟨h.finite.add h'.finite, ?_⟩
  intro F
  obtain ⟨p, hp⟩ := h.linear F
  obtain ⟨q, hq⟩ := h'.linear F
  exact ⟨p + q, fun u hu => by rw [support_add, hp u hu, hq u hu, map_add]⟩

theorem Fan.Face.positive_of_directions (F : Q.Face) {P : Body d}
    (h : vectorSpan ℝ (F.normal.toExposed (P : Set (Space d))) = F.directions) :
    0 < F.faceVolume P := by
  let A := F.normal.toExposed (P : Set (Space d))
  have he : IsExposed ℝ (P : Set (Space d)) A := ContinuousLinearMap.toExposed.isExposed
  have hcv := (he.convex P.convex).linear_image F.chart.toLinearMap
  have hne : (F.chart.toLinearMap '' A).Nonempty :=
    (exposed_nonempty P F.normal).image F.chart.toLinearMap
  have hc : IsCompact (F.chart '' A) := (he.isCompact P.isCompact).image F.chart.continuous
  refine ENNReal.toReal_pos ?_ hc.measure_lt_top.ne
  apply ne_of_gt
  apply (hcv.addHaar_pos_iff_affineSpan_eq_top (μ := volume)).mpr
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne]
  change vectorSpan ℝ (F.chart.toLinearMap.toAffineMap '' A) = ⊤
  rw [← AffineMap.map_vectorSpan, LinearMap.toAffineMap_linear, h]
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := F.chart_bijective.surjective x
  exact ⟨y.val, y.property, rfl⟩

theorem Fan.Face.homothet_pos (F : Q.Face) (v : Space d) {r : ℝ} (hr : 0 < r) :
    0 < F.faceVolume (r • translateBody v Q.body) := by
  apply F.positive_of_directions
  change vectorSpan ℝ (F.normal.toExposed (r • ({v} + (Q.body : Set (Space d))))) = _
  rw [PolytopeFaces.exposed_smul _ _ hr, PolytopeFaces.vectorSpan_smul _ hr.ne',
    PolytopeFaces.exposed_add, PolytopeFaces.exposed_singleton, F.normal_exposes,
    TauCeti.vectorSpan_add (singleton_nonempty v) F.nonempty,
    vectorSpan_singleton, bot_sup_eq]
  rfl

theorem ball_le_support (P : Body d) {R : ℝ} (hR : 0 < R)
    (hP : closedBall (0 : Space d) R ⊆ P) (u : Normal d) :
    ‖u‖ * R ≤ support P u := by
  have hp : 0 ≤ support P u := by
    simpa only [map_zero] using le_support P u (hP (mem_closedBall_self hR.le))
  rw [← le_div_iff₀ hR]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hp hR.le) ?_
  intro x hx
  have h₁ := le_support P u (hP (show R • x ∈ closedBall (0 : Space d) R by
    rw [mem_closedBall, dist_zero_right, norm_smul, hx, mul_one, Real.norm_of_nonneg hR.le]))
  have h₂ := le_support P u (hP (show -(R • x) ∈ closedBall (0 : Space d) R by
    rw [mem_closedBall, dist_zero_right, norm_neg, norm_smul, hx, mul_one,
      Real.norm_of_nonneg hR.le]))
  rw [map_smul, smul_eq_mul] at h₁
  rw [map_neg, map_smul, smul_eq_mul] at h₂
  rw [Real.norm_eq_abs, le_div_iff₀ hR, mul_comm, ← abs_of_pos hR, ← abs_mul, abs_le]
  exact ⟨neg_le.mp h₂, h₁⟩

/-- One test works uniformly for all inputs contained in a fixed ball. -/
theorem Fan.large_test (Q : Fan d) {R : ℝ} (hR : 0 < R) :
    ∃ P : Body d, Q.IsTest P ∧ (∀ F : Q.Face, 0 < F.faceVolume P) ∧
      ∀ u : Normal d, ‖u‖ * R ≤ support P u := by
  obtain ⟨q, hq⟩ := Q.full
  obtain ⟨r, hr, hq'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  let t := R / r
  have ht := div_pos hR hr
  let P := t • translateBody (-q) Q.body
  refine ⟨P, (Q.test_self.translate (-q)).smul ht.le, fun F => F.homothet_pos _ ht,
    ball_le_support P hR ?_⟩
  intro x hx
  rw [mem_closedBall, dist_zero_right] at hx
  refine ⟨(r / R) • x, ?_, ?_⟩
  · apply (mem_translateBody _ _ _).mpr
    apply hq'
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_sub_cancel_right,
      norm_smul, Real.norm_of_nonneg (div_pos hr hR).le]
    exact (mul_le_mul_of_nonneg_left hx (div_pos hr hR).le).trans_eq (div_mul_cancel₀ _ hR.ne')
  · change t • (r / R) • x = x
    rw [smul_smul, show t * (r / R) = 1 by unfold t; field_simp, one_smul]

end Papers.HeineShephard.Comparison

end
