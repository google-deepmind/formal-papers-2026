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

public import Papers.arxiv_2612_40165.ConeSeven.BoxFaces

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Counting faces by the free directions at a labelled vertex

The same set of directions cannot give two faces through a given vertex.
Counting over the vertices therefore gives the face number multiplied by
the number of corners of a box.
-/

open Set Cubical.ConeSeven

noncomputable section

namespace PolytopeGeometry.BoxFaces

open ConvexPolytope

variable {n : ℕ} {P : ConvexPolytope n} {I : Type*}
    (lab : VertexType P ↪ Bits I)

/-- This box occurs as the full set of labels of a proper face. -/
def Realized (s : Bits I) (A : Finset I) : Prop :=
  ∃ F : FaceType P, faceDim F.val < P.dim ∧ labels lab F.val = box s A

variable [Fintype I]

open Classical in
/-- The free sets of all proper `k`-faces at `s`. -/
def directions (s : Bits I) (k : ℕ) : Finset (Finset I) :=
  (Finset.univ.powersetCard k).filter (Realized lab s)

@[simp] theorem mem_directions {s : Bits I} {k : ℕ} {A : Finset I} :
    A ∈ directions lab s k ↔ A.card = k ∧ Realized lab s A := by
  simp [directions, Finset.mem_powersetCard]

theorem directions_le (s : Bits I) (k : ℕ) :
    (directions lab s k).card ≤ (Fintype.card I).choose k := by
  classical
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The direction count is exactly the number of incident geometric faces. -/
theorem card_directions (hb : BoxBoundary lab) (hd : 2 ≤ P.dim)
    (v : VertexType P) {k : ℕ} (hk : k < P.dim) :
    (directions lab (lab v) k).card = incidentFaceNumber P v k := by
  have he (F : IncidentFaceType P v k) :
      ∃ A : ↥(directions lab (lab v) k), labels lab F.val.val = box (lab v) A.val := by
    have hlt : faceDim F.val.val < P.dim := F.property.1.trans_lt hk
    obtain ⟨s, A, ha, _⟩ := hb F.val hlt
    have hv := ha.subset ((mem_labels lab v).mpr F.property.2)
    have hbox := ha.trans (box_eq_of_mem hv).symm
    have hcard := (rank_eq lab hb hd F.val hlt ha).symm.trans F.property.1
    exact ⟨⟨A, (mem_directions lab).mpr ⟨hcard, F.val, hlt, hbox⟩⟩, hbox⟩
  choose f hf using he
  have hbij : Function.Bijective f := by
    constructor
    · intro F G h
      have hh := hf F
      rw [h, ← hf G] at hh
      exact Subtype.ext (le_antisymm ((labels_le lab).mp hh.subset)
        ((labels_le lab).mp hh.symm.subset))
    · intro A
      obtain ⟨hcard, F, hlt, heq⟩ := (mem_directions lab).mp A.property
      have hdim := (rank_eq lab hb hd F hlt heq).trans hcard
      have hv := (mem_labels lab v).mp (heq.symm.subset (mem_box _ _))
      let G : IncidentFaceType P v k := ⟨F, hdim, hv⟩
      exact ⟨G, Subtype.ext (free_eq_of_box_eq ((hf G).symm.trans heq))⟩
  exact (Fintype.card_coe _).symm.trans (Fintype.card_congr (Equiv.ofBijective f hbij)).symm

/-- Count a geometric face once for every vertex on that face. -/
theorem sum_directions (hb : BoxBoundary lab) (hd : 2 ≤ P.dim)
    {k : ℕ} (hk : k < P.dim) :
    ∑ v : VertexType P, (directions lab (lab v) k).card = faceNumber P k * 2 ^ k := by
  simp_rw [card_directions lab hb hd _ hk]
  apply sum_incidentFaceNumber_of_uniform_vertices
  intro F
  rw [(isCubical lab hb hd).face_vertices_card P hd F.val.property (F.property.trans_lt hk),
    F.property]

end PolytopeGeometry.BoxFaces

end
end Papers.arxiv_2612_40165
