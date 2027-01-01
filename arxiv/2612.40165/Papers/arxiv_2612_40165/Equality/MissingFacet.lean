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

public import Papers.arxiv_2612_40165.Equality.CutCounts

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Lemma 4.4, the actual cut and additivity

The affine hull of the labelled boundary meets the original polytope
in exactly the separating cube. The formula for the second cubical
g-number is an identity of integers before any lower bound is used.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n k : ℕ} {P : ConvexPolytope n}

/-- Adin's second cubical g-number. -/
def secondCubicalG (P : ConvexPolytope n) : ℤ :=
  2 * faceNumber P 1 - ((P.dim : ℤ) + 1) * P.vertices.card + 2 ^ P.dim

namespace CubeFrame

variable {B : CubeFrame n k} {H : CutPlane n}

theorem Section.affine_cut (h : Section P B H) :
    P.toSet ∩ (affineSpan ℝ B.body : Set (E n)) = B.body := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter h.boundary.body_subset
    (subset_affineSpan ℝ B.body))
  rintro y ⟨hy, hya⟩
  have hx := B.mem_body ∅
  have hxa := subset_affineSpan ℝ _ hx
  have hu := AffineSubspace.vsub_mem_direction hya hxa
  rw [direction_affineSpan] at hu
  have hker := vectorSpan_le_ker_of_constant hx H.f
    (fun _ hz => (h.on_body hz).trans (h.on_body hx).symm)
  have he : H.f (y - B.x ∅) = 0 := LinearMap.mem_ker.mp (hker hu)
  rw [map_sub, h.on_body hx, sub_eq_zero] at he
  exact (h.eq _ hy).mpr he

theorem Section.additive (h : Section P B H) (hm : B.Missing P) (hk : 2 ≤ k) :
    secondCubicalG P = secondCubicalG h.piece + secondCubicalG h.flip.piece := by
  have hv := h.cut_count hm 0 (by omega)
  have he := h.cut_count hm 1 (by omega)
  simp only [faceNumber_zero, Nat.sub_zero, Nat.choose_zero_right, mul_one] at hv
  rw [Nat.choose_one_right] at he
  have hp : (2 : ℤ) ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  unfold secondCubicalG
  rw [h.full_dim hm, h.flip.full_dim hm]
  symm
  calc
    _ = 2 * ((faceNumber h.piece 1 : ℤ) + faceNumber h.flip.piece 1) -
        ((P.dim : ℤ) + 1) * (h.piece.vertices.card + (h.flip.piece.vertices.card : ℤ)) +
        2 * 2 ^ P.dim := by ring
    _ = _ := by
      rw [← Nat.cast_add, ← Nat.cast_add, he, hv, ← h.codim]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
        pow_succ, hp]
      ring

/-- Lemma 4.4, without an equality hypothesis on the initial polytope. -/
theorem Missing.cut (hm : B.Missing P) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) (hk : k + 1 = P.dim) :
    ∃ (H : CutPlane n) (h : Section P B H),
      P.toSet ∩ (affineSpan ℝ B.body : Set (E n)) = B.body ∧
      CombinatoriallyEquivalent h.middle (standardCube k) ∧
      h.piece.toSet ∪ h.flip.piece.toSet = P.toSet ∧
      h.piece.toSet ∩ h.flip.piece.toSet = B.body ∧
      h.piece.IsFace B.body ∧ h.flip.piece.IsFace B.body ∧
      h.piece.dim = P.dim ∧ h.flip.piece.dim = P.dim ∧
      h.piece.vertices.card < P.vertices.card ∧ h.flip.piece.vertices.card < P.vertices.card ∧
      IsCubical h.piece ∧ IsCubical h.flip.piece ∧
      secondCubicalG P = secondCubicalG h.piece + secondCubicalG h.flip.piece := by
  obtain ⟨H, h⟩ := hm.1.flat_section (by omega) hk
  exact ⟨H, h, h.affine_cut, h.middle_cube (by omega),
    Set.Subset.antisymm (Set.union_subset h.subset h.flip.subset) (fun _ hx => h.pieces_cover hx),
    h.inter_eq, h.exposed, h.flip.exposed, h.full_dim hm, h.flip.full_dim hm,
    h.smaller hm, h.flip.smaller hm, h.cubical hc hm (by omega), h.flip.cubical hc hm (by omega),
    h.additive hm (by omega)⟩

end CubeFrame
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
