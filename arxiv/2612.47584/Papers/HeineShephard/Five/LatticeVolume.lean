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

public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Papers.HeineShephard.Five.LatticeFrame

/-!
# A dimension-only denominator for lattice polytope volumes

Dilate by d+1 to make the centroid of an inscribed lattice simplex
integral. Pyramids based at this interior point reduce the assertion
to dimension d−1 by `LatticeHull.pyramid`. The bound is uniform
in the number of vertices and in the sizes of their coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

/-- A common denominator for volumes of all lattice polytopes in
a given dimension. The extra factor clears the centroid used below. -/
def latticeDen : ℕ → ℕ
  | 0 => 1
  | d + 1 => latticeDen d * (d + 1) * (d + 2) ^ (d + 1)

theorem latticeDen_pos (d : ℕ) : 0 < latticeDen d := by
  induction d with
  | zero => exact Nat.one_pos
  | succ d ih => rw [latticeDen]; positivity

private theorem lattice_center (h : LatticeHull S) (hi : (interior S).Nonempty) :
    ∃ z, latticeCast d z ∈ interior ((d + 1 : ℝ) • S) := by
  obtain ⟨V, hf, hv, rfl⟩ := h
  obtain ⟨t, ht, b, hb⟩ := AffineBasis.exists_affine_subbasis
    (affineSpan_eq_top_of_nonempty_interior hi)
  let _ := b.setFinite.fintype
  let _ := b.nonempty
  have hc : Fintype.card t = d + 1 := by
    simpa only [finrank_pi, Fintype.card_fin] using b.card_eq_finrank_add_one
  have hsub : range b ⊆ V := by
    rintro _ ⟨i, rfl⟩
    rw [hb]
    exact ht i.property
  have hm := interior_mono (convexHull_mono (𝕜 := ℝ) hsub) b.centroid_mem_interior_convexHull
  have hn : (0 : ℝ) < d + 1 := by positivity
  have he : (d + 1 : ℝ) • Finset.univ.centroid ℝ b = ∑ i, b i := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)]
    simp only [Finset.centroidWeights_apply, Finset.card_univ, hc, Nat.cast_add, Nat.cast_one,
      ← Finset.smul_sum, smul_inv_smul₀ hn.ne']
  choose z hz using fun i => hv (hsub (mem_range_self i))
  refine ⟨∑ i, z i, ?_⟩
  rw [interior_smul₀ hn.ne']
  exact ⟨_, hm, by simpa only [map_sum, hz] using he⟩

private theorem translate_scaled (h : LatticeHull S) (k : ℕ) (z : Fin d → ℤ) :
    LatticeHull ({-latticeCast d z} + (k : ℝ) • S) := by
  obtain ⟨V, hf, hv, rfl⟩ := h
  refine ⟨{-latticeCast d z} + (k : ℝ) • V, (finite_singleton _).add (hf.image _), ?_, ?_⟩
  · rintro _ ⟨_, rfl : _ = -latticeCast d z, _, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, rfl⟩ := hv hx
    refine ⟨-z + (k : ℤ) • y, ?_⟩
    ext i
    simp
  · rw [convexHull_add, convexHull_singleton, convexHull_smul]

private theorem centered_lattice {S : Set (Space (d + 1))} (h : LatticeHull S)
    (hi : 0 ∈ interior S)
    (ih : ∀ {B : Set (Space d)}, LatticeHull B → B.Nonempty →
      ∃ k : ℤ, latticeDen d * volume.real B = k) :
    ∃ k : ℤ, latticeDen d * (d + 1 : ℝ) * volume.real S = k := by
  let A := fun _ : Fin 1 => S
  let t := fun _ : Fin 1 => (1 : ℝ)
  have ht (j) : 0 < t j := zero_lt_one
  have hn : S.Nonempty := ⟨0, interior_subset hi⟩
  have hint : 0 ∈ interior (∑ j, A j) := by simpa [A] using hi
  obtain ⟨D⟩ := exists_fixedFacets A (fun _ => h.finite) (fun _ => hn) ⟨0, hint⟩
  have hh := D.height_pos (fun _ => h.finite.isCompact) (fun _ => interior_subset hi)
    hint t ht
  have hb : HalfspacePyramids.body (D.normalized t) = S := by
    simpa [A, t] using D.normalized_body t ht hh
  have hc : IsCompact (HalfspacePyramids.body (D.normalized t)) := hb.symm ▸ h.finite.isCompact
  have hf (i : Fin D.count) : HalfspacePyramids.face (D.normalized t) i =
      (D.normal i).toExposed S := by
    simpa [A, t] using D.normalized_face (fun _ => h.finite.isCompact) (fun _ => hn) t ht hh i
  have hr (i : Fin D.count) : ∃ k : ℤ, latticeDen d * (d + 1 : ℝ) *
      volume.real (PyramidVolume.radialHull (HalfspacePyramids.face (D.normalized t) i)) = k := by
    have hu : ∀ x ∈ HalfspacePyramids.face (D.normalized t) i, D.normalized t i x = 1 :=
      fun x hx => hx.2
    rw [hf] at hu ⊢
    obtain ⟨B, r, hB, hnB, he⟩ := (h.exposed (D.normal i)).pyramid
      (PolytopeFaces.exposed_nonempty _ h.finite.isCompact hn) _ hu
    obtain ⟨k, hk⟩ := ih hB hnB
    exact ⟨r * k, by rw [mul_assoc, he, mul_left_comm, hk, Int.cast_mul]⟩
  choose k hk using hr
  refine ⟨∑ i, k i, ?_⟩
  rw [← hb, HalfspacePyramids.realVolume_body_eq_sum_radialHull
    (D.normalized t) hc (D.normalized_injective t hh), Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hk i

/-- Uniform height control of projected face volumes in §5.3. -/
theorem LatticeHull.volume_multiple (h : LatticeHull S) (hne : S.Nonempty) :
    ∃ k : ℤ, latticeDen d * volume.real S = k := by
  induction d with
  | zero =>
    have hu : S = Set.univ := by
      obtain ⟨x, hx⟩ := hne
      exact Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    exact ⟨1, by simp [hu, measureReal_def, volume_pi, latticeDen]⟩
  | succ d ih =>
    rcases (interior S).eq_empty_or_nonempty with he | hi
    · exact ⟨0, by rw [measureReal_def, volume_eq_zero_of_empty_interior h.finite.convex he,
        ENNReal.toReal_zero, mul_zero, Int.cast_zero]⟩
    obtain ⟨z, hz⟩ := lattice_center h hi
    let a := (↑(d + 1 + 1) : ℝ)
    have ha : 0 < a := by unfold a; positivity
    have hi' : 0 ∈ interior ({-latticeCast _ z} + a • S) := by
      rw [Set.singleton_add]
      change 0 ∈ interior (Homeomorph.addLeft (-latticeCast _ z) '' (a • S))
      rw [← Homeomorph.image_interior]
      exact ⟨_, by simpa only [a, Nat.cast_add, Nat.cast_one] using hz, neg_add_cancel _⟩
    obtain ⟨k, hk⟩ := centered_lattice (translate_scaled h _ z) hi' ih
    rw [Set.singleton_add, measureReal_def, Set.image_add_left, measure_preimage_add,
      Measure.addHaar_smul_of_nonneg volume ha.le, ENNReal.toReal_mul, finrank_pi,
      Fintype.card_fin, ENNReal.toReal_ofReal (pow_nonneg ha.le _)] at hk
    refine ⟨k, ?_⟩
    rw [latticeDen, measureReal_def]
    unfold a at hk
    push_cast at hk ⊢
    convert hk using 1
    ring

end Papers.HeineShephard.Comparison

end

end
