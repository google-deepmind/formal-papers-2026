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

public import Papers.HeineShephard.Five.GridSize

/-!
# Counting the normal cones

A face is recovered from its affine span by intersection with the
zonotope. An affine basis thus gives a short code.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

variable {H : ℕ} {Q : Fan d}

private theorem face_subset_of_span {F G : Q.Face}
    (h : affineSpan ℝ F.val ≤ affineSpan ℝ G.val) : F.val ⊆ G.val := by
  intro x hx
  obtain ⟨y, hy⟩ := G.nonempty
  have hv := AffineSubspace.vsub_mem_direction (h (subset_affineSpan ℝ _ hx))
    (subset_affineSpan ℝ _ hy)
  rw [direction_affineSpan, vsub_eq_sub] at hv
  have ha := G.annihilates G.normal_mem
  rw [Submodule.mem_dualAnnihilator] at ha
  change G.directions ≤ LinearMap.ker G.normal.toLinearMap at ha
  have hz : G.normal (x - y) = 0 := ha hv
  rw [map_sub, sub_eq_zero] at hz
  rw [← G.normal_exposes, mem_exposed, hz]
  exact ⟨F.exposed.isExtreme.subset hx, ((mem_exposed _ _ _).mp (G.normal_mem hy)).2⟩

private theorem face_code (h : BoundedHull (Q.body : Set (Space d)) H) (F : Q.Face) :
    ∃ c : Fin (d + 1) → LatticeBox d H,
      affineSpan ℝ (range (latticePoint ∘ c)) = affineSpan ℝ F.val := by
  classical
  have hf : BoundedHull F.val H := F.normal_exposes ▸ h.exposed F.normal
  obtain ⟨V, hv, hi, he⟩ := hf.lattice
  obtain ⟨t, ht, he', ha⟩ := exists_affineIndependent ℝ (Space d) V
  have heq : affineSpan ℝ t = affineSpan ℝ F.val := by rw [he, affineSpan_convexHull, he']
  let _ := (hv.subset ht).fintype
  have hn : t.Nonempty := by
    by_contra! hz
    exact F.nonempty.ne_empty ((affineSpan_eq_bot ℝ).mp
      (heq.symm.trans ((affineSpan_eq_bot ℝ).mpr hz)))
  let _ : Nonempty t := hn.to_subtype
  have hc : Fintype.card t ≤ Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_fin]
    refine ha.card_le_finrank_succ.trans (Nat.add_le_add_right ?_ 1)
    simpa only [Space, finrank_pi, Fintype.card_fin] using
      (vectorSpan ℝ (range (Subtype.val : t → Space d))).finrank_le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f := Function.invFun e
  have hf' : Function.Surjective f := (Function.leftInverse_invFun e.injective).surjective
  have hs : V ⊆ F.val := he.symm ▸ subset_convexHull ℝ V
  choose z hz using fun x : t => mem_lattice_box (hi (ht x.property))
    (hf.bound x.val (hs (ht x.property)))
  refine ⟨z ∘ f, ?_⟩
  have hz' : latticePoint ∘ (z ∘ f) = Subtype.val ∘ f := funext fun i => hz (f i)
  rw [hz', hf'.range_comp, Subtype.range_coe, heq]

/-- Every face is determined by at most d + 1 lattice points. -/
theorem face_count (h : BoundedHull (Q.body : Set (Space d)) H) :
    Fintype.card Q.Face ≤ ((2 * H + 1) ^ d) ^ (d + 1) := by
  choose c hc using face_code h
  have hi : Function.Injective c := by
    intro F G he
    have hspan : affineSpan ℝ F.val = affineSpan ℝ G.val := by rw [← hc F, he, hc G]
    exact Subtype.ext (Subset.antisymm (face_subset_of_span hspan.le)
      (face_subset_of_span hspan.ge))
  simpa only [Fintype.card_fun (α := Fin (d + 1)), lattice_card, Fintype.card_fin] using
    Fintype.card_le_of_injective c hi

end Papers.HeineShephard.Comparison

end

end
