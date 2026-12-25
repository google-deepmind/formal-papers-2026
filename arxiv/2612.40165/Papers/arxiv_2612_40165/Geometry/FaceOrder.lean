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
   Registered source snapshot at caiusfolkerts/cubical_lower_bound,
   99eebcc7ea45b1bc2638160db1100941a4ff77a9.
-/

public import Papers.arxiv_2612_40165.Geometry.Graph
public import Papers.arxiv_2612_40165.Geometry.GlobalConnectivity
public import Mathlib.Order.Interval.Set.Monotone

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Combinatorial equivalences preserve geometric face dimension

An order isomorphism of nonempty geometric face posets already preserves
dimension. The proof uses complete flags and strict growth of affine
dimension along a proper inclusion of exposed faces. Thus no separate rank
preservation assumption is needed in the definition of a cubical polytope.
-/

open Set

namespace PolytopeGeometry

open ConvexPolytope

variable {n m : ℕ} {P : ConvexPolytope n} {Q : ConvexPolytope m}

theorem faceOrderIso_dimension_le (φ : FaceType P ≃o FaceType Q)
    (F : FaceType P) : faceDim F.val ≤ faceDim (φ F).val := by
  classical
  let d := faceDim F.val
  obtain ⟨c, hcd, hcface, hcmono⟩ := chain_ending_at_face P F.property (d := d) rfl
  let C (k : ℕ) : FaceType P :=
    if hk : k ≤ d then ⟨c k, (hcface k hk).1⟩ else F
  have hC (k : ℕ) (hk : k ≤ d) : (C k).val = c k := by
    simp only [C, dite_eq_left hk]
  have hCd : C d = F := by
    apply Subtype.ext
    exact (hC d le_rfl).trans hcd
  have hstrict : StrictMonoOn (fun k => faceDim (φ (C k)).val) (Iic d) := by
    intro i hi j hj hij
    apply faceDim_lt_of_ssubset Q (φ (C i)).property (φ (C j)).property
    have hCij : C i < C j := by
      change (C i).val ⊂ (C j).val
      rw [hC i hi, hC j hj]
      exact hcmono i j hij hj
    exact φ.strictMono hCij
  have hbound := hstrict.Iic_id_le d le_rfl
  simpa only [hCd, d] using hbound

/-- Combinatorial equivalence of ordinary face posets preserves dimension. -/
theorem faceOrderIso_dimension (φ : FaceType P ≃o FaceType Q)
    (F : FaceType P) : faceDim (φ F).val = faceDim F.val := by
  apply le_antisymm
  · simpa using faceOrderIso_dimension_le φ.symm (φ F)
  · exact faceOrderIso_dimension_le φ F

end PolytopeGeometry

end Papers.arxiv_2612_40165
