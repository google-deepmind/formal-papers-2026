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

public import Papers.arxiv_2612_40165.ConeSeven.FrustumSupport
public import Papers.arxiv_2612_40165.ConeSeven.BoxConfiguration

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Realizing the stacks and classifying their faces

Every layer is supported by a suitable tilt of a nonzero horizontal
functional. At the intermediate tilt both adjacent layers maximize.
The unary labels turn these two alternatives into coordinate boxes.
-/

open Set Cubical.ConeSeven
open PolytopeGeometry
open PolytopeGeometry.BoxFaces

noncomputable section

namespace Cubical.ConeSeven.Frusta

variable {t : ℕ}

private theorem chosen_box (s : Corner) (A : Finset (Fin 6)) :
    box (fun i => signBit (boxDirection s A i)) (zeroCoords (boxDirection s A)) = box s A := by
  ext u
  rw [← score_eq_iff, score_boxDirection_iff]

theorem expose_level (r : Layer t) (s : Corner) (A : Finset (Fin 6)) (ha : A ≠ Finset.univ) :
    ∃ z, winners (point (t := t)) z = {x | x.1 = r ∧ x.2 ∈ box s A} := by
  let u := boxDirection s A
  refine ⟨direction (2 * supportValue u * r.val) u, ?_⟩
  ext x
  rw [winners_iff, peak_single (support_boxDirection_pos s A ha), chosen_box]
  rfl

theorem expose_pair (i : Gap t) (s : Corner) (A : Finset (Fin 6)) (ha : A ≠ Finset.univ) :
    ∃ z, winners (point (t := t)) z =
      {x | (x.1 = i.castSucc ∨ x.1 = i.succ) ∧ x.2 ∈ box s A} := by
  let u := boxDirection s A
  refine ⟨direction (supportValue u * (2 * i.val + 1)) u, ?_⟩
  ext x
  rw [winners_iff, peak_pair (support_boxDirection_pos s A ha), chosen_box]
  rfl

/-- All the listed corners are genuine vertices, including those on
intermediate layers. -/
def stack (t : ℕ) : Configuration (Label t) 7 where
  point := point
  singleton := by
    rintro ⟨r, s⟩
    obtain ⟨u, h⟩ := expose_level r s ∅ (by decide)
    exact ⟨u, h.trans (by ext x; simp [Prod.ext_iff])⟩

theorem dimension (t : ℕ) : (stack t).poly.dim = 7 := by
  apply (stack t).fullDim
  intro z hz
  let h := z 0
  let u : Fin 6 → ℝ := Fin.tail z
  have he : z = direction h u := (Fin.cons_self_tail z).symm
  have hall (x : Label t) := (winners_iff x h u).mp
    (show x ∈ winners point (direction h u) by rw [← he]; exact hz.symm.subset (Set.mem_univ _))
  have hu : u = 0 := by
    ext i
    by_contra hne
    let s : Corner := fun _ => !signBit (u i)
    have hi := (hall (0, s)).2 i (by simpa using hne)
    simp [s] at hi
  have hh : h = 0 := by
    have hzero := (hall (0, fun _ => false)).1
    have hone := (hall (1, fun _ => false)).1
    have hp := le_antisymm (hzero 1) (hone 0)
    simpa [hu, profile, supportValue] using hp
  rw [he, hh, hu]
  ext i
  cases i using Fin.cases <;> simp [direction]

theorem classified (z : Fin 7 → ℝ) (hne : winners (point (t := t)) z ≠ Set.univ) :
    (∃ (r : Layer t) (s : Corner) (A : Finset (Fin 6)),
      winners point z = {x | x.1 = r ∧ x.2 ∈ box s A}) ∨
    (∃ (i : Gap t) (s : Corner) (A : Finset (Fin 6)), A ≠ Finset.univ ∧ winners point z =
      {x | (x.1 = i.castSucc ∨ x.1 = i.succ) ∧ x.2 ∈ box s A}) := by
  let h := z 0
  let u : Fin 6 → ℝ := Fin.tail z
  have he : z = direction h u := (Fin.cons_self_tail z).symm
  have hnon : h ≠ 0 ∨ supportValue u ≠ 0 := by
    by_cases h0 : h = 0
    · right
      have hu : u ≠ 0 := by
        intro hu
        apply hne
        have hz : z = 0 := by
          rw [he, h0, hu]
          ext i
          cases i using Fin.cases <;> simp [direction]
        simp [winners, hz]
      exact (support_pos u hu).ne'
    exact Or.inl h0
  rw [he]
  rcases classify_peak (support_nonneg u) hnon t with ⟨r, hr⟩ | ⟨ha, i, hi⟩
  · left
    refine ⟨r, fun j => signBit (u j), zeroCoords u, ?_⟩
    ext x
    rw [winners_iff, hr]
    rfl
  · right
    refine ⟨i, fun j => signBit (u j), zeroCoords u, ?_, ?_⟩
    · intro heq
      have hu : u = 0 := funext fun j => (mem_zeroCoords u j).mp
        (heq.symm ▸ Finset.mem_univ _)
      simp [hu, supportValue] at ha
    · ext x
      rw [winners_iff, hi]
      rfl

theorem boundary (t : ℕ) : BoxBoundary ((stack t).lab (code t)) := by
  apply Configuration.boxBoundary
  intro z hz
  rw [dimension]
  change ∃ s A, code t '' winners point z = box s A ∧ A.card < 7
  rcases classified z hz with ⟨r, s, A, he⟩ | ⟨i, s, A, ha, he⟩
  · rw [he, image_level]
    refine ⟨_, _, rfl, ?_⟩
    have : A.card ≤ 6 := by simpa using Finset.card_le_univ A
    rw [Finset.card_disjSum, Finset.card_empty]
    omega
  · rw [he, image_pair]
    refine ⟨_, _, rfl, ?_⟩
    have : A.card < 6 := by
      simpa using Finset.card_lt_card ((Finset.subset_univ A).ssubset_of_ne ha)
    rw [Finset.card_disjSum, Finset.card_singleton]
    omega

/-- Every length gives a geometric cubical polytope. -/
theorem cubical (t : ℕ) : IsCubical (stack t).poly :=
  BoxFaces.isCubical _ (boundary t) (by rw [dimension]; decide)

theorem vertices (t : ℕ) : (stack t).poly.vertices.card = (t + 2) * 64 := by
  rw [Configuration.card]
  simp [Label, Corner, Layer, Bits]

end Cubical.ConeSeven.Frusta

end
end Papers.arxiv_2612_40165
