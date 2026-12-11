module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Geometry.StretchedClippedPatch
public import Papers.arxiv_2610_02983.Spatial.BoxAllowedComparison

/-! A mesh-independent weight comparison on a clipped physical radius-one patch. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

variable {d : ℕ} (G : TensorGrid d)

/-- Every signed allowed weight, with arbitrary real power, is uniformly comparable at two
arbitrary points of the clipped patch when the mesh times the time weight is at most one. -/
theorem clippedPatch_weight_compare (b : ∀ j, Fin (G.count j)) (h : ℝ) (hh : 0 < h)
    (hup : ∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h)
    (ρ : SpatialProfile (volume.restrict G.domain)) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x - ρ.value y| ≤ L * dist x y)
    (w : TimeWeight) (τ t η : ℝ) (hη : |η| = 1) (hm : h * w.q t ≤ 1)
    {x y : SpatialCoordinates d} (hx : x ∈ G.clippedPatch b) (hy : y ∈ G.clippedPatch b) :
    |((ρ.scaled η).multiplier w τ t).value x| ≤
        Real.exp (L * (d : ℝ) * 3) * ((ρ.scaled η).multiplier w τ t).value y ∧
      ((ρ.scaled η).multiplier w τ t).value y ≤
        Real.exp (L * (d : ℝ) * 3) * |((ρ.scaled η).multiplier w τ t).value x| :=
  allowedWeight_box_comparison ρ L 3 hL (by norm_num) hLip
    (G.patchLower b) (G.patchUpper b) (G.patch_pos b) (G.clippedPatch_subset_domain b) h hh
    (G.patch_width_upper b h hh.le hup) w τ t η hη hm hx hy

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
