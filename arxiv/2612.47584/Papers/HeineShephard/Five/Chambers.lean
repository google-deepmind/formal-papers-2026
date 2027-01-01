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

public import Papers.HeineShephard.Five.Identity

/-!
# Assigning support terms to full-dimensional cones

Successively maximize the coordinate projections inside a face until
only one vertex remains. In its normal cone the projected face volume
is one, even for point tests.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport PolytopeGeometry Set MeasureTheory Module
open scoped Pointwise

variable {m n d : ℕ} {Q : Fan d}

private theorem subface_fixed (F : Q.Face) (s : Finset (Fin d)) :
    ∃ G : Q.Face, G.val ⊆ F.val ∧ ∀ x ∈ G.val, ∀ y ∈ G.val, ∀ i ∈ s, x i = y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨F, Subset.rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨G, hg, he⟩ := ih
    obtain ⟨H, hh, he'⟩ := G.subface (ContinuousLinearMap.proj i)
    have h := he' Q.body Q.test_self
    rw [Fan.Face.coe_part, H.normal_exposes] at h
    refine ⟨H, hh.trans hg, fun x hx y hy j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact le_antisymm ((h.le hy).2 x (h.le hx).1) ((h.le hx).2 y (h.le hy).1)
    · exact he x (hh hx) y (hh hy) j hj

/-- Every nonzero normal belongs to a full-dimensional closed cone. -/
theorem Fan.chamber (Q : Fan d) {u : Normal d} (hu : u ≠ 0) :
    ∃ F : Q.Face, u ∈ F.cone ∧ F.j = d := by
  obtain ⟨F, hf, he⟩ := subface_fixed (Q.face u hu) Finset.univ
  obtain ⟨x, hx⟩ := F.nonempty
  have hs : F.val = {x} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨hx, fun y hy => funext fun i => he y hy x hx i (Finset.mem_univ _)⟩
  have hz : F.directions = ⊥ := by
    unfold Face.directions
    rw [hs, vectorSpan_singleton]
  exact ⟨F, hf, by rw [Face.j, hz]; simp⟩

theorem Fan.Face.chamber_volume (F : Q.Face) (hj : F.j = d) (P : Body d) :
    F.faceVolume P = 1 := by
  have hr : finrank ℝ F.directions = 0 := by
    have hd := F.j_pos
    rw [hj] at hd
    rw [Fan.Face.j] at hj
    omega
  have hv (r : ℕ) (h : r = 0) (S : Set (Space r)) (hne : S.Nonempty) :
      volume.real S = 1 := by
    subst r
    obtain ⟨x, hx⟩ := hne
    have hu : S = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    simp [hu, measureReal_def, volume_pi]
  exact hv _ hr _ ((exposed_nonempty P F.normal).image F.chart)

/-- Any homogeneous monomial of degree d − 1 times one support
difference can be assigned to a full-dimensional cone. -/
theorem Generated.top (Q : Fan (m + 1)) (K : Fin n → Body (m + 1)) (u : Normal (m + 1))
    (a : Fin n → ℕ) (ha : (∑ i, a i) = m) :
    Generated Q K (fun x P => power a x * supportGap (weightedSum K x) P u) := by
  by_cases hu : u = 0
  · subst u
    exact Generated.zero.congr fun x _ P _ => by simp [supportGap]
  obtain ⟨F, hf, hj⟩ := Q.chamber hu
  exact (Generated.monomial F (a := a) (by omega) hf).congr fun x _ P _ => by
    rw [F.chamber_volume hj, mul_one]

/-- Every fixed list of d − 1 polytopes gives an admissible support sum. -/
theorem Generated.mixed (Q : Fan (m + 1)) (K : Fin n → Body (m + 1))
    (L : Fin m → Body (m + 1)) (hl : ∀ i, IsFiniteHull (L i : Set (Space (m + 1))))
    (a : Fin n → ℕ) (ha : (∑ i, a i) = m) :
    Generated Q K (fun x P => power a x *
      (mixedVolume volume (Fin.cons (weightedSum K x) L) - mixedVolume volume (Fin.cons P L))) := by
  obtain ⟨R, hr, h0, hs, _⟩ := common_reference L Q.body hl Q.finite
  obtain ⟨D⟩ := frame_exists hr h0
  let c (i : Fin D.facets.count) := D.factor m i *
    mixedVolume (kernelMeasure (D.facets.normal i)) (fun j =>
      kernelBody (L j) (D.facets.normal i) (D.v i) (D.unit i))
  have hc (i) : 0 ≤ c i :=
    mul_nonneg (D.factor_nonneg m i) (mixedVolume_nonnegative _ _)
  let t (i : Fin D.facets.count) (x : Fin n → ℝ) (P : Body (m + 1)) :=
    c i * (power a x * supportGap (weightedSum K x) P (D.facets.normal i))
  have ht (i) : Generated Q K (t i) := (Generated.top Q K _ a ha).scale (hc i)
  refine (Generated.sum Finset.univ t (fun i _ => ht i)).congr ?_
  intro x hx P hp
  rw [D.variation h0 L hs, D.variation h0 L hs, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold t c Frame.factor supportGap
  ring

end Papers.HeineShephard.Comparison

end
