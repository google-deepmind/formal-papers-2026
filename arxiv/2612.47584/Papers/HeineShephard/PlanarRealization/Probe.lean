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

public import Papers.HeineShephard.PlanarRealization.Regroup
public import Papers.HeineShephard.VolumePolynomial.PlanarApproximation
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

namespace Papers.HeineShephard

/-! # Passage from finite representations to arbitrary planar bodies

The finite matrix criterion is closed by the compact windows of normalized
edge codes. We thicken finite hulls by an arbitrarily small full-dimensional
finite hull, then pass from finite hulls to every compact convex tuple.
-/

@[expose] public section Approximation
noncomputable section
open Finset MeasureTheory Filter
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarEdges VolumePolynomials.PolytopeGeometry
open scoped Pointwise Topology
namespace Planar

variable {n : ℕ} {B : Mat n}

/-- No restrictions are needed on the ranks of matrices before passage to the limit. -/
theorem boundary_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {A : α → Mat n}
    (hlim : Tendsto A l (𝓝 B))
    (ha : ∀ᶠ x in l, ∃ s t, Nonempty (Boundary (A x) s t)) :
    ∃ s t, Nonempty (Boundary B s t) := by
  let C := 4 * mass B + 1
  have hm : Tendsto (fun x => 4 * mass (A x)) l (𝓝 (4 * mass B)) :=
    (continuous_mass.continuousAt.tendsto.comp hlim).const_mul _
  apply boundary_of_window (C := C)
  apply (isCompact_window n C).isClosed.mem_of_tendsto hlim
  filter_upwards [ha, hm.eventually (gt_mem_nhds (show 4 * mass B < C by unfold C; linarith))]
    with x hx hc
  obtain ⟨_, _, ⟨P⟩⟩ := hx
  exact P.mem_window hc.le

theorem continuous_mixedMatrix : Continuous (mixedMatrix (n := n)) := by
  apply continuous_matrix
  intro i j
  have hp : Continuous (fun K : Tuple n => (K i, K j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  simp only [mixedMatrix_apply]
  exact Continuous.comp' (f := fun K : Tuple n => (K i, K j))
    (g := fun p : PlanarBody × PlanarBody => mixedArea volume p.1 p.2)
    PlanarInteraction.continuous_mixedArea_pair hp

theorem finiteHull_boundary (K : Tuple n) (hK : ∀ i, IsFiniteHull (K i : Set Point)) :
    ∃ s t, Nonempty (Boundary (mixedMatrix K) s t) := by
  obtain ⟨Q, hQ, hQint⟩ := exists_finiteHull_with_zero_interior (E := Point)
  let P (r : ℝ) : Tuple n := fun i => K i + r • Q
  have hc : Continuous P := continuous_pi fun _ => continuous_const.add
    (continuous_id.smul continuous_const)
  have hzero : P 0 = K := by ext1 i; simp [P]
  have hlim : Tendsto (fun r => mixedMatrix (P r)) (𝓝[>] 0) (𝓝 (mixedMatrix K)) := by
    simpa only [ContinuousWithinAt, Function.comp_def, hzero] using
      (continuous_mixedMatrix.comp hc).continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)
  apply boundary_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrpos : 0 < r := hr
  apply represented_boundary
  intro i
  apply exists_representation_of_interior _ ((hK i).add (hQ.smul r))
  obtain ⟨p, hp⟩ := (K i).nonempty
  have hsub : p +ᵥ (r • (Q : Set Point)) ⊆ (P r i : Set Point) := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩
  refine ⟨p, interior_mono hsub ?_⟩
  rw [interior_vadd, interior_smul₀ hrpos.ne']
  exact ⟨0, ⟨0, hQint, by simp⟩, add_zero _⟩

theorem mixedMatrix_boundary (K : Tuple n) :
    ∃ s t, Nonempty (Boundary (mixedMatrix K) s t) := by
  obtain ⟨P, hP, hlim⟩ := mem_closure_iff_seq_limit.mp
    (dense_finiteHullBodyTuples (E := Point) n K)
  apply boundary_of_tendsto (continuous_mixedMatrix.continuousAt.tendsto.comp hlim)
  exact Eventually.of_forall fun i => finiteHull_boundary (P i) (hP i)

theorem mixedMatrix_gram (K : Tuple n) (hn : 0 < n) :
    OrderedGram (mixedMatrix K) := by
  obtain ⟨_, _, ⟨P⟩⟩ := mixedMatrix_boundary K
  exact P.orderedGram hn

theorem OrderedGram.boundary (h : OrderedGram B) : ∃ s t, s + t ≤ N n ∧
    Nonempty (Boundary B s t) := by
  obtain ⟨k, hk, ⟨D⟩⟩ := h.states
  obtain ⟨s, t, he, P⟩ := D.boundary
  exact ⟨s, t, he.trans_le hk, P⟩

theorem OrderedGram.realize (h : OrderedGram B) : ∃ K : Tuple n, mixedMatrix K = B := by
  obtain ⟨_, _, _, ⟨P⟩⟩ := h.boundary
  obtain ⟨K, _, hK⟩ := P.realize
  exact ⟨K, hK⟩

theorem mixedMatrix_iff_orderedGram (hn : 0 < n) :
    (∃ K : Tuple n, mixedMatrix K = B) ↔ OrderedGram B := by
  refine ⟨?_, OrderedGram.realize⟩
  rintro ⟨K, rfl⟩
  exact mixedMatrix_gram K hn

end Planar

end
end Approximation

/-! # The ordered Gram characterization of mixed-area matrices

All weights are quantified, including zero. We identify ℝ² in its finite
coordinate representation with the product plane by a volume-preserving
linear equivalence. Thus no area scale factor enters the comparison with
the original volume-polynomial locus.
-/

@[expose] public section MixedArea
noncomputable section
open Finset MeasureTheory
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner
open scoped Pointwise
namespace Planar

variable {n : ℕ} {B C : Mat n}

/-- Ordinary quadratic evaluation. Off-diagonal coefficients occur twice. -/
def quad (B : Mat n) (t : Vec n) := ∑ i, ∑ j, t i * B i j * t j

/-- Mixed-area realization by actual nonempty compact convex sets. -/
def IsMixedArea (B : Mat n) : Prop :=
  ∃ K : Fin n → Body 2, ∀ t : Vec n, (∀ i, 0 ≤ t i) → quad B t = volumeFunction K t

/-- Continuous linear identification of two-coordinate functions with ordered real pairs. -/
def coord : Space 2 ≃L[ℝ] Point := ContinuousLinearEquiv.finTwoArrow ℝ ℝ

/-- Convex body mapped from two-coordinate space to the plane of ordered pairs. -/
def toPlane (K : Body 2) := mapBody coord.toContinuousLinearMap K

/-- Planar body expressed in the two-coordinate function model. -/
def fromPlane (P : PlanarBody) := mapBody coord.symm.toContinuousLinearMap P

theorem toPlane_fromPlane (P : PlanarBody) : toPlane (fromPlane P) = P := by
  apply ConvexBody.ext
  simp [toPlane, fromPlane, Set.image_image]

theorem volume_toPlane (K : Body 2) : volume.real (toPlane K : Set Point) = bodyVolume K := by
  have hc : MeasurePreserving coord volume volume := volume_preserving_finTwoArrow ℝ
  have h := hc.measure_preimage (toPlane K).isCompact.measurableSet.nullMeasurableSet
  change volume (coord ⁻¹' (coord '' (K : Set (Space 2)))) = volume (toPlane K : Set Point) at h
  rw [Set.preimage_image_eq _ coord.injective] at h
  exact congrArg ENNReal.toReal h.symm

theorem toPlane_weightedSum (K : Fin n → Body 2) (t : Vec n) :
    toPlane (weightedSum K t) = ∑ i, t i • toPlane (K i) := by
  change mapBodyHom coord.toContinuousLinearMap (∑ i, t i • K i) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => mapBody_smul _ _ _

theorem quad_mixedMatrix (K : Fin n → Body 2) (t : Vec n) (ht : ∀ i, 0 ≤ t i) :
    quad (mixedMatrix (toPlane ∘ K)) t = volumeFunction K t := by
  rw [volumeFunction, ← volume_toPlane, toPlane_weightedSum]
  have he := form_eq_mixedArea volume (toPlane ∘ K) t t ht ht
  rw [form_apply, mixedArea_diagonal volume plane_finrank] at he
  exact he

theorem quad_bilin (B : Mat n) (t : Vec n) :
    quad B t = B.toBilin'Aux t t := (Matrix.toBilin'_apply B t t).symm

theorem eq_of_quad_nonneg (hB : B.IsSymm) (hC : C.IsSymm)
    (h : ∀ t : Vec n, (∀ i, 0 ≤ t i) → quad B t = quad C t) : B = C := by
  classical
  have hu (i : Fin n) (j : Fin n) : 0 ≤ (Pi.single i (1 : ℝ) : Vec n) j := by
    by_cases he : j = i <;> simp [he]
  have hd (i : Fin n) : B i i = C i i := by
    simpa only [quad_bilin, Matrix.toBilin'Aux_single] using h _ (hu i)
  ext i j
  have he := h (Pi.single i 1 + Pi.single j 1) (fun a => add_nonneg (hu i a) (hu j a))
  simp only [quad_bilin, map_add, LinearMap.add_apply, Matrix.toBilin'Aux_single] at he
  have hbij : B j i = B i j := congrFun (congrFun hB i) j
  have hcij : C j i = C i j := congrFun (congrFun hC i) j
  linarith [hd i, hd j]

theorem realize_fromPlane {K : Tuple n} (h : mixedMatrix K = B) :
    ∀ t : Vec n, (∀ i, 0 ≤ t i) → quad B t = volumeFunction (fromPlane ∘ K) t := by
  intro t ht
  rw [← quad_mixedMatrix _ _ ht, ← h]
  have he : toPlane ∘ (fromPlane ∘ K) = K := funext fun i => toPlane_fromPlane (K i)
  rw [he]

theorem isMixedArea_iff_matrix (hB : B.IsSymm) :
    IsMixedArea B ↔ ∃ K : Tuple n, mixedMatrix K = B := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨toPlane ∘ K, eq_of_quad_nonneg (mixedMatrix_symm _) hB ?_⟩
    intro t ht
    exact (quad_mixedMatrix K t ht).trans (hK t ht).symm
  · rintro ⟨K, h⟩
    exact ⟨fromPlane ∘ K, realize_fromPlane h⟩

/-- The ordered Gram characterization of Theorem 3.1. -/
theorem ordered_gram_criterion (hn : 0 < n) (hB : B.IsSymm) :
    IsMixedArea B ↔ OrderedGram B :=
  (isMixedArea_iff_matrix hB).trans (mixedMatrix_iff_orderedGram hn)

theorem OrderedGram.symm (h : OrderedGram B) : B.IsSymm := by
  obtain ⟨K, rfl⟩ := h.realize
  exact mixedMatrix_symm K

/-- The same criterion for a coefficient array whose polynomial is tᵀBt. -/
theorem ordered_gram_locus (hn : 0 < n) (hB : B.IsSymm) (c : Coefficients n 2)
    (hc : ∀ t, evaluate c t = quad B t) :
    c ∈ VolumeLocus n 2 ↔ OrderedGram B := by
  rw [← ordered_gram_criterion hn hB, mem_volumeLocus]
  simp only [IsMixedArea, Realizes, hc]

end Planar

end
end MixedArea

/-! # Detecting oriented exposed edges by triangular probes

The edge representation tests the mixed-area functional. We show directly
that every nontrivial exposed face has one of the represented orientations.
Compare the segment [0,2d] with a triangle obtained by moving its midpoint
slightly outward. If no vector is a positive multiple of d, its finitely many
test values are unchanged. An exposed edge in direction d forces a strict
increase of the mixed-area functional. This argument includes line segments.
-/

@[expose] public section Probe
noncomputable section
open Finset MeasureTheory Filter OAI.Paper092
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarEdges
open scoped Pointwise Topology
namespace Planar

variable {ι : Type*} [Fintype ι] {P : PlanarBody} {e : ι → Point}

/-- Clockwise quarter-turn of a planar displacement. -/
def turn (d : Point) : Point := (d.2, -d.1)

theorem sq_length_pos {d : Point} (h : d ≠ 0) : 0 < d.1 ^ 2 + d.2 ^ 2 := by
  by_cases hx : d.1 = 0
  · have hy : d.2 ≠ 0 := fun he => h (Prod.ext hx he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

theorem same_orientation {d f : Point} (hd : d ≠ 0) (hp : normal f d = 0)
    (hpos : 0 < normal f (turn d)) : ∃ a : ℝ, 0 < a ∧ f = a • d := by
  have h := sq_length_pos hd
  refine ⟨normal f (turn d) / (d.1 ^ 2 + d.2 ^ 2), div_pos hpos h, ?_⟩
  rw [normal_apply] at hp
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, normal_apply, turn]
  · field_simp
    linear_combination -d.2 * hp
  · field_simp
    linear_combination d.1 * hp

theorem normal_turn_inj {d p q : Point} (hd : d ≠ 0)
    (hd' : normal d p = normal d q) (ht : normal (turn d) p = normal (turn d) q) :
    p = q := by
  have h := sq_length_pos hd
  simp only [normal_apply, turn] at hd' ht
  ext
  · apply mul_left_cancel₀ h.ne'
    linear_combination d.2 * hd' - d.1 * ht
  · apply mul_left_cancel₀ h.ne'
    linear_combination -d.1 * hd' - d.2 * ht

omit [Fintype ι] in
theorem thin_triangle [Finite ι] {d : Point} (hd : d ≠ 0)
    (hn : ¬∃ i, ∃ a : ℝ, 0 < a ∧ e i = a • d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε * normal (e i) (turn d) ≤ |normal (e i) d| := by
  let := Fintype.ofFinite ι
  have h : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i, ε * normal (e i) (turn d) ≤ |normal (e i) d| := by
    apply eventually_all.mpr
    intro i
    by_cases hz : normal (e i) d = 0
    · have hnp : normal (e i) (turn d) ≤ 0 := by
        by_contra! hpos
        exact hn ⟨i, same_orientation hd hz hpos⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (show 0 < ε from hε)) hnp).trans
        (abs_nonneg _)
    · have hp : 0 * normal (e i) (turn d) < |normal (e i) d| := by
        rw [zero_mul]; exact abs_pos.mpr hz
      have hc : Continuous (fun ε : ℝ => ε * normal (e i) (turn d)) :=
        continuous_id.mul continuous_const
      filter_upwards [hc.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)
        |>.tendsto.eventually (gt_mem_nhds hp)] with ε hε
      exact hε.le
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem probe_matrix (v w : Point) (h : 0 < determinant v w) :
    2 * mixedArea volume (mapBody (frame v w) unitTriangle) P =
      edgeSupport P (-w) + edgeSupport P v + edgeSupport P (w-v) := by
  have hu : Represents unitTriangle (![(0,-1), (1,0), (-1,1)] : Fin 3 → Point) := by
    intro A
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero, add_assoc] using unitTriangle_mixedArea A
  have ht := represents_frame hu v w h P
  have h₁ : frame v w (0,-1) = -w := by simp [frame_apply]
  have h₂ : frame v w (1,0) = v := by simp [frame_apply]
  have h₃ : frame v w (-1,1) = w-v := by simp [frame_apply, sub_eq_add_neg, add_comm]
  rw [mixedArea_symm]
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, add_assoc, h₁, h₂, h₃, edgeSupport] using ht

private theorem probe_support_le (d f : Point) (ε : ℝ)
    (h : ε * normal f (turn d) ≤ |normal f d|) :
    edgeSupport (mapBody (frame (d + ε • turn d) ((2 : ℝ) • d)) unitTriangle) f ≤
      normal f d + |normal f d| := by
  apply SupportGeometry.support_le (mapBody _ unitTriangle).nonempty
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := (mem_unitTriangle y).mp hy
  rw [frame_apply, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  let M := normal f d + |normal f d|
  have hm : 0 ≤ M := by unfold M; linarith [neg_le_abs (normal f d)]
  have hv : normal f d + ε * normal f (turn d) ≤ M := add_le_add_right h _
  have hw : 2 * normal f d ≤ M := by unfold M; linarith [le_abs_self (normal f d)]
  have hp := add_le_add (mul_le_mul_of_nonneg_left hv h₁) (mul_le_mul_of_nonneg_left hw h₂)
  exact hp.trans (by rw [← add_mul]; exact mul_le_of_le_one_left hm h₃)

private theorem supports_abs_sum (h : Represents P e) (d : Point) :
    (∑ i, |normal (e i) d|) = 2 * (edgeSupport P d + edgeSupport P (-d)) := by
  have hs := h (segmentBody d)
  rw [mixedArea_symm, twice_mixedArea_segment_support] at hs
  simp only [support_segmentBody, ← sum_div] at hs
  unfold edgeSupport
  linarith

private theorem probe_comparison (h : Represents P e) (d : Point) (hd : d ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ i, ε * normal (e i) (turn d) ≤ |normal (e i) d|) :
    edgeSupport P (d + ε • turn d) + edgeSupport P (d - ε • turn d) ≤ 2 * edgeSupport P d := by
  let v := d + ε • turn d
  let w := (2 : ℝ) • d
  have hdet : 0 < determinant v w := by
    have heq : determinant v w = 2 * ε * (d.1 ^ 2 + d.2 ^ 2) := by
      simp only [v, w, turn, determinant, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    rw [heq]
    exact mul_pos (by positivity) (sq_length_pos hd)
  let T := mapBody (frame v w) unitTriangle
  have hsum := sum_le_sum (s := univ) (fun i _ => probe_support_le d (e i) ε (he i))
  have hbal : (∑ i, normal (e i) d) = 0 := by
    simp only [normal_apply, sum_sub_distrib, ← sum_mul, h.balance.1, h.balance.2,
      zero_mul, sub_zero]
  change (∑ i, edgeSupport T (e i)) ≤ _ at hsum
  have ht : (∑ i, edgeSupport T (e i)) =
      edgeSupport P (-w) + edgeSupport P v + edgeSupport P (w-v) :=
    (h T).symm.trans (probe_matrix v w hdet)
  have hw : edgeSupport P (-w) = 2 * edgeSupport P (-d) := by
    unfold edgeSupport w
    rw [← smul_neg, normal_smul, support_smul_functional _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  have hwv : w - v = d - ε • turn d := by
    unfold w v
    rw [two_smul]
    abel
  rw [ht, hw, hwv, sum_add_distrib, hbal, supports_abs_sum h] at hsum
  unfold v at hsum
  linarith

private theorem probe_face_bound {d : Point} {ε : ℝ} (hε : 0 < ε)
    (h : edgeSupport P (d + ε • turn d) + edgeSupport P (d - ε • turn d) ≤
      2 * edgeSupport P d)
    {p q : Point} (hp : p ∈ P) (hq : q ∈ P)
    (hp' : normal d p = edgeSupport P d) (hq' : normal d q = edgeSupport P d) :
    normal (turn d) p ≤ normal (turn d) q := by
  have hl : normal (d + ε • turn d) p ≤ edgeSupport P (d + ε • turn d) :=
    SupportGeometry.le_support P.isCompact _ hp
  have hr : normal (d - ε • turn d) q ≤ edgeSupport P (d - ε • turn d) :=
    SupportGeometry.le_support P.isCompact _ hq
  have he := (add_le_add hl hr).trans h
  apply le_of_mul_le_mul_left _ hε
  simp only [normal_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp' hq' he ⊢
  linarith

theorem represented_direction (h : Represents P e) {d : Point} (hd : d ≠ 0)
    {p q : Point} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q)
    (hface : ∀ x ∈ P, normal d x ≤ normal d p ∧ normal d x ≤ normal d q) :
    ∃ i, ∃ a : ℝ, 0 < a ∧ e i = a • d := by
  by_contra hn
  obtain ⟨ε, hε, he⟩ := thin_triangle hd hn
  have hc := probe_comparison h d hd hε he
  have hp' : normal d p = edgeSupport P d :=
    le_antisymm (SupportGeometry.le_support P.isCompact _ hp)
      (SupportGeometry.support_le P.nonempty _ fun x hx => (hface x hx).1)
  have hq' : normal d q = edgeSupport P d :=
    le_antisymm (SupportGeometry.le_support P.isCompact _ hq)
      (SupportGeometry.support_le P.nonempty _ fun x hx => (hface x hx).2)
  exact hne (normal_turn_inj hd (hp'.trans hq'.symm)
    (le_antisymm (probe_face_bound hε hc hp hq hp' hq') (probe_face_bound hε hc hq hp hq' hp')))

end Planar

end
end Probe

end Papers.HeineShephard
