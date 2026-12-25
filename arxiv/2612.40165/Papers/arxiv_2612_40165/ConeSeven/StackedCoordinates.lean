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

public import Papers.arxiv_2612_40165.ConeSeven.Seven
public import Papers.arxiv_2612_40165.Stacking.Sharpness

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The first axis and the stacked face numbers

Count the vertices added at each gluing of ordinary face posets. The two
remaining entries then vanish by the sharp edge and square counts. This
argument avoids imposing any assumptions on the realization of a stacking.
-/

open Cubical.ConeSeven

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {P : ConvexPolytope n}

/-- The initial cube has 128 vertices and each stacking adds 64. -/
theorem IsStackedCubical.vertices_seven (hs : IsStackedCubical P) :
    P.dim = 7 → ∃ t : ℕ, P.vertices.card = 128 + 64 * t := by
  induction hs with
  | cube P hpos hcube =>
    intro hd
    obtain ⟨e⟩ := hcube
    have hdim := faceOrderIso_dim e
    rw [show (PolytopeGeometry.standardCube _).dim = _ from ipercubo_isFullDim _ hpos, hd] at hdim
    refine ⟨0, ?_⟩
    rw [vertices_card_eq_of_faceOrderIso e, standardCube_vertices_card, hdim]
    rfl
  | stack hs S ih =>
    intro hd
    rw [S.dimension] at hd
    obtain ⟨t, ht⟩ := ih hd
    refine ⟨t + 1, ?_⟩
    rw [S.vertices_increment (hs.isCubical (by omega)) (by omega), ht, hd]
    ring

/-- Independently of how many stackings occur, the only nonzero entry
can be the first. -/
theorem IsStackedCubical.gSeven_axis (hs : IsStackedCubical P) (hd : P.dim = 7) :
    gSeven P = ((P.vertices.card : ℝ) - 128) • axis 0 := by
  have he := hs.edge_equality (by omega)
  have hf := hs.face_equality (by omega) 2 (by omega) (by omega)
  norm_num [hd, Nat.choose] at he hf
  have he' : (8 : ℝ) * P.vertices.card = 2 * faceNumber P 1 + 128 := by exact_mod_cast he
  have hf' : (27 : ℝ) * P.vertices.card = 4 * faceNumber P 2 + 768 := by exact_mod_cast hf
  ext i
  fin_cases i <;> simp [axis_apply] <;> linarith

/-- Stacked cubical seven-polytopes give only multiples of 64. -/
theorem IsStackedCubical.gSeven_multiple (hs : IsStackedCubical P) (hd : P.dim = 7) :
    ∃ t : ℕ, gSeven P = ((64 : ℝ) * t) • axis 0 := by
  obtain ⟨t, ht⟩ := hs.vertices_seven hd
  refine ⟨t, ?_⟩
  rw [hs.gSeven_axis hd, ht]
  push_cast
  ring_nf

/-- No generator lies in the relative interior of the first facet. -/
theorem IsCubical.gSeven_eq_zero_of_first_zero (hc : IsCubical P) (hd : P.dim = 7)
    (h : gSeven P 0 = 0) : gSeven P = 0 := by
  have hs : IsStackedCubical P := .cube P (by decide : 1 ≤ 7) (hc.cube_of_first_zero hd h)
  rw [gSeven_first] at h
  rw [hs.gSeven_axis hd, h, zero_smul]

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
