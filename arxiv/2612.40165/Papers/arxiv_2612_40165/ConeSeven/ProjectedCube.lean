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

public import Papers.arxiv_2612_40165.ConeSeven.Weights
public import Papers.arxiv_2612_40165.ConeSeven.BoxConfiguration

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# A cubical seven-polytope from support coordinates

The genericity condition concerns only a finite family of linear forms.
It gives at most six free directions in any proper exposed face. The
geometric box criterion turns that upper bound into cubicality.
-/

open Set Cubical.ConeSeven
open PolytopeGeometry
open PolytopeGeometry.BoxFaces

noncomputable section

namespace Cubical.ConeSeven.AKN

variable {r : ℕ} {P : Params r} {s : Word r} {y : Y} {A : Finset (Index r)}

theorem card_index (r : ℕ) : Fintype.card (Index r) = r + 7 := by
  simp [Index, Chain, Nat.add_assoc]

theorem card_word (r : ℕ) : Fintype.card (Word r) = 2 ^ (r + 7) := by
  simp only [Word, Bits, Fintype.card_fun, Fintype.card_bool, card_index]

/-- At most six coordinates vanish at any nonzero direction in any chamber. -/
def Generic (P : Params r) : Prop :=
  ∀ s y, y ≠ 0 → (zeroCoords (value P s y)).card < 7

/-- Conditions needed for a full-dimensional cubical projected configuration. -/
structure Good (P : Params r) : Prop where
  /-- The recurrence parameter is strictly positive. -/
  pos : 0 < P.1
  /-- Each sign word admits a direction exposing that vertex alone. -/
  strict : ∀ s, Exposes P s ∅
  /-- Seven simultaneous zeros force the support direction to vanish. -/
  generic : Generic P

theorem Exposes.chamber (h : Exposes P s A) (ha : A.card < r + 7) :
    ∃ y, Feasible P s y ∧ zeroCoords (value P s y) = A := by
  obtain ⟨y, hzero, hpos⟩ := h
  have he : zeroCoords (value P s y) = A := by
    ext i
    rw [mem_zeroCoords]
    exact ⟨fun hz => Classical.byContradiction fun hi => (hpos i hi).ne' hz, hzero i⟩
  refine ⟨y, ⟨?_, ?_⟩, he⟩
  · intro hy
    subst y
    have hu : A = Finset.univ := by
      rw [← he]
      ext i
      rw [mem_zeroCoords]
      exact iff_of_true ((form P s i).map_zero) (Finset.mem_univ _)
    rw [hu, Finset.card_univ, card_index] at ha
    exact ha.false
  · intro i
    by_cases hi : i ∈ A
    · exact (hzero i hi).ge
    exact (hpos i hi).le

/-- Changing signs only at zero coordinates leaves the entire recurrence
unchanged. This allows incidence to be read at any one of the winners. -/
theorem value_congr {t : Word r} (h : t ∈ box s (zeroCoords (value P s y))) :
    value P t y = value P s y := by
  ext i
  cases i with
  | inr j => rfl
  | inl i =>
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [value_step, value_step, ih]
      by_cases hi : Sum.inl i.castSucc ∈ zeroCoords (value P s y)
      · simp [(mem_zeroCoords _ _).mp hi]
      rw [h _ hi]

theorem box_ne_univ (s : Word r) (ha : A.card < r + 7) : box s A ≠ Set.univ := by
  have hs : A ⊂ Finset.univ := (Finset.subset_univ A).ssubset_of_ne (by
    intro he
    rw [he, Finset.card_univ, card_index] at ha
    exact ha.false)
  obtain ⟨i, _, hi⟩ := Finset.exists_of_ssubset hs
  intro he
  have hn := he.symm.subset (Set.mem_univ (fun j => !s j)) i hi
  simp at hn

namespace Good

/-- Every sign word is an exposed vertex. -/
def cube (H : Good P) : Configuration (Word r) 7 where
  point := point P
  singleton s := by
    obtain ⟨y, hy, he⟩ := (H.strict s).chamber (by simp)
    exact ⟨normal P s y, by rw [winners_normal H.pos hy, he, box_empty]⟩

theorem nonconstant (H : Good P) {u : Y} (hu : u ≠ 0) :
    winners (point P) u ≠ Set.univ := by
  obtain ⟨s, y, hy, rfl⟩ := exists_chamber H.pos.ne' hu
  rw [winners_normal H.pos hy]
  exact box_ne_univ s ((H.generic s y hy.1).trans_le (by omega))

theorem dimension (H : Good P) : H.cube.poly.dim = 7 :=
  H.cube.fullDim fun _ he => Classical.byContradiction fun hu => H.nonconstant hu he

theorem vertices (H : Good P) : H.cube.poly.vertices.card = 2 ^ (r + 7) :=
  H.cube.card.trans (card_word r)

/-- Encode the labels of the projected configuration by their original signs. -/
def code (r : ℕ) : Word r ↪ Bits (Index r) := Function.Embedding.refl _

@[simp] theorem code_image (S : Set (Word r)) : code r '' S = S := Set.image_id _

theorem boundary (H : Good P) : BoxBoundary (H.cube.lab (code r)) := by
  apply Configuration.boxBoundary
  intro u hu
  have hne : u ≠ 0 := by
    intro he
    exact hu (by simp [he, winners])
  obtain ⟨s, y, hy, rfl⟩ := exists_chamber H.pos.ne' hne
  refine ⟨s, zeroCoords (value P s y), ?_, by rw [H.dimension]; exact H.generic s y hy.1⟩
  rw [code_image]
  exact winners_normal H.pos hy

theorem cubical (H : Good P) : IsCubical H.cube.poly :=
  BoxFaces.isCubical _ H.boundary (by rw [dimension]; decide)

/-- Direction sets of the incident faces of dimension `k`. -/
def atVertex (H : Good P) (s : Word r) (k : ℕ) : Finset (Finset (Index r)) :=
  directions (H.cube.lab (code r)) s k

theorem incidence (H : Good P) {k : ℕ} (hk : k < 7) :
    ∑ s, (H.atVertex s k).card = faceNumber H.cube.poly k * 2 ^ k :=
  H.cube.incidence (code r) H.boundary (by rw [dimension]; decide) (by rwa [dimension])

theorem mem_atVertex (H : Good P) {k : ℕ} (hk : k < 7) :
    A ∈ H.atVertex s k ↔ A.card = k ∧ Exposes P s A := by
  rw [atVertex, mem_directions, Configuration.realized_iff]
  apply and_congr_right
  intro ha
  constructor
  · rintro ⟨u, hu, he⟩
    have hne : u ≠ 0 := by
      intro h
      exact hu (by simp [h, winners])
    obtain ⟨t, y, hy, rfl⟩ := exists_chamber H.pos.ne' hne
    rw [code_image] at he
    change winners (point P) (normal P t y) = _ at he
    rw [winners_normal H.pos hy] at he
    have hv := value_congr (he.symm.subset (mem_box _ _))
    have hz := free_eq_of_box_eq he
    refine ⟨y, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hv, ← mem_zeroCoords, hz]
      exact hi
    rw [hv]
    exact lt_of_le_of_ne (hy.2 _) fun h => hi (hz ▸ (mem_zeroCoords _ _).mpr h.symm)
  · intro h
    obtain ⟨y, hy, hz⟩ := h.chamber (by omega)
    refine ⟨normal P s y, H.nonconstant (normal_ne_zero H.pos.ne' hy.1), ?_⟩
    rw [code_image]
    exact (winners_normal H.pos hy).trans (congrArg (box s) hz)

end Good

end Cubical.ConeSeven.AKN

end
end Papers.arxiv_2612_40165
