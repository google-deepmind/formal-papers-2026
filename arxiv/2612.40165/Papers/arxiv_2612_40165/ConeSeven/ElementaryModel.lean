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

public import Papers.arxiv_2612_40165.ConeSeven.ElementaryPlanes

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Geometry and incidences of the elementary family

The mixed fixed-sign condition is both necessary and sufficient for an
arbitrary box, in every proper rank. Counting its incidences therefore
gives the exact face numbers of the resulting convex polytope.
-/

open Set Cubical.ConeSeven
open PolytopeGeometry

noncomputable section

namespace Cubical.ConeSeven.ElementaryData

variable {d : ℕ} (D : Data d)

open BoxFaces ConvexPolytope

/-- Balance the positive and negative summands by multiplying each group
by the total absolute contribution of the opposite group. -/
theorem balanced {s : Word d} {A : Finset (Index d)} (hs : Fixed D.visible s A) :
    ∃ a : Index d → ℝ, Supporting D a ∧
      box (fun i => signBit (a i)) (zeroCoords a) = box s A := by
  obtain ⟨⟨i, hi, hia, hsi⟩, j, hja, hj⟩ := hs
  let b := boxDirection s A
  let p := ∑ k, max (term D b k) 0
  let q := ∑ k, max (-term D b k) 0
  have hp : 0 < p := by
    refine Finset.sum_pos' (fun k _ => le_max_right _ _) ⟨j, Finset.mem_univ _, ?_⟩
    rcases hj with hj | hj
    · simp [b, term, boxDirection, hja, base, mask, hj]
    by_cases hv : j ∈ D.visible <;> norm_num [b, term, boxDirection, hja, base, mask, hv, hj]
  have hq : 0 < q := by
    refine Finset.sum_pos' (fun k _ => le_max_right _ _) ⟨i, Finset.mem_univ _, ?_⟩
    norm_num [b, term, boxDirection, hia, base, mask, hi, hsi]
  let w (k : Index d) := if term D b k < 0 then p else q
  have hw (k : Index d) : 0 < w k := by unfold w; split <;> assumption
  let a : Index d → ℝ := fun k => w k * b k
  have ht (k : Index d) : term D a k = q * max (term D b k) 0 - p * max (-term D b k) 0 := by
    have he : term D a k = w k * term D b k := by
      unfold term
      rw [show a k = w k * b k from rfl, abs_mul, abs_of_pos (hw k)]
      ring
    rw [he]
    by_cases h : term D b k < 0
    · simp [w, h, max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le)]
    · have h' := le_of_not_gt h
      simp [w, h, max_eq_left h', max_eq_right (neg_nonpos.mpr h')]
  have hm : maximum D a = 0 := by
    change ∑ k, term D a k = 0
    simp_rw [ht]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact sub_eq_zero.mpr (mul_comm q p)
  have he : zeroCoords a = A := by
    ext k
    simp [a, b, boxDirection, (hw k).ne']
  have hs : s ∈ box (fun k => signBit (a k)) A := by
    intro k hk
    have h : a k = w k * signVal (s k) := by simp [a, b, boxDirection, hk]
    change s k = signBit (a k)
    rw [h]
    cases s k <;> simp [signBit, (hw k).le, (hw k).not_ge]
  refine ⟨a, ⟨hm, ?_⟩, ?_⟩
  · intro h
    exact hia (he.subset ((mem_zeroCoords a i).mpr (by rw [h]; rfl)))
  · rw [he]
    exact (box_eq_of_mem hs).symm

theorem expose {s : Word d} {A : Finset (Index d)} (hs : Fixed D.visible s A) :
    ∃ u, winners (point D) u ≠ Set.univ ∧ code D '' winners (point D) u = box s A := by
  obtain ⟨a, ha, he⟩ := balanced D hs
  have him := ha.image.trans he
  have hz := free_eq_of_box_eq he
  exact ⟨projected D a, proper_box him (by rw [← hz]; exact ha.card.trans_le (by omega)), him⟩

/-- All boundary corners are actual vertices of the projected hull. -/
def config : Configuration (Label D) d where
  point := point D
  singleton v := by
    obtain ⟨u, _, he⟩ := expose D v.property
    refine ⟨u, (code D).injective.image_injective ?_⟩
    rw [he, box_empty, Set.image_singleton]
    rfl

theorem dimension : (config D).poly.dim = d := by
  apply (config D).fullDim
  intro u hu
  by_contra hn
  obtain ⟨a, ha, rfl⟩ := exists_supporting D hn
  exact proper_box ha.image (by have := ha.card; omega) hu

theorem boundary : BoxBoundary ((config D).lab (code D)) := by
  apply Configuration.boxBoundary
  intro u hu
  have hn : u ≠ 0 := by
    rintro rfl
    exact hu (Set.eq_univ_of_forall (fun _ _ => by simp))
  obtain ⟨a, ha, rfl⟩ := exists_supporting D hn
  exact ⟨_, _, ha.image, by rw [dimension]; exact ha.card⟩

theorem cubical (hd : 2 ≤ d) : IsCubical (config D).poly :=
  BoxFaces.isCubical _ (boundary D) (by rwa [dimension])

theorem realized {v : Label D} {A : Finset (Index d)} :
    Realized ((config D).lab (code D)) (code D v) A ↔ Fixed D.visible v.val A := by
  rw [Configuration.realized_iff]
  refine ⟨?_, fun h => expose D h⟩
  rintro ⟨u, hu, he⟩
  have hn : u ≠ 0 := by
    rintro rfl
    exact hu (Set.eq_univ_of_forall (fun _ _ => by simp))
  obtain ⟨a, ha, rfl⟩ := exists_supporting D hn
  obtain ⟨i, hi, hia, hsig⟩ := ha.visible_fixed
  obtain ⟨j, hj, hj'⟩ := ha.hidden_fixed
  have hbox := ha.image.symm.trans he
  have hv := hbox.symm.subset (mem_box _ _)
  have hzero := free_eq_of_box_eq hbox
  refine ⟨⟨i, hi, hzero ▸ hia, (hv i hia).trans hsig⟩, j, hzero ▸ hj, ?_⟩
  change j ∉ D.visible ∨ code D v j = false
  rw [hv j hj]
  exact hj'

theorem incidence (hd : 2 ≤ d) (k : ℕ) (hk : k < d) :
    faceNumber (config D).poly k * 2 ^ k =
      ∑ A ∈ (Finset.univ : Finset (Index d)).powersetCard k,
        Fintype.card {v : Label D // Fixed D.visible v.val A} := by
  rw [← (config D).incidence (code D) (boundary D) (by rwa [dimension])
    (by rwa [dimension])]
  simp only [directions, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [realized]
  by_cases h : Fixed D.visible v.val A <;> simp [h]

theorem adjacent (hd : 2 ≤ d) (x y : Label D)
    (h : (polytopeGraph (config D).poly).Adj ((config D).equiv x) ((config D).equiv y)) :
    ∃ i, x.val i ≠ y.val i ∧ ∀ j, j ≠ i → x.val j = y.val j := by
  obtain ⟨hne, F, hF, hr, hx, hy⟩ := h
  let G : FaceType (config D).poly := ⟨F, hF⟩
  have hlt : faceDim G.val < (config D).poly.dim := by
    rw [dimension]
    exact hr.trans_lt hd
  obtain ⟨s, A, ha, _⟩ := boundary D G hlt
  have hc := (rank_eq _ (boundary D) (by rwa [dimension]) G hlt ha).symm.trans hr
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
  have hx' := ha.subset ((mem_labels _ ((config D).equiv x)).mpr hx)
  have hy' := ha.subset ((mem_labels _ ((config D).equiv y)).mpr hy)
  rw [Configuration.lab_equiv] at hx' hy'
  have he (j) (hj : j ≠ i) : x.val j = y.val j :=
    (hx' j (by simp [hj])).trans (hy' j (by simp [hj])).symm
  refine ⟨i, ?_, he⟩
  intro hxy
  apply hne
  apply congrArg (config D).equiv
  apply Subtype.ext
  exact funext fun j => if hj : j = i then hj.symm ▸ hxy else he j hj

end Cubical.ConeSeven.ElementaryData

end
end Papers.arxiv_2612_40165
