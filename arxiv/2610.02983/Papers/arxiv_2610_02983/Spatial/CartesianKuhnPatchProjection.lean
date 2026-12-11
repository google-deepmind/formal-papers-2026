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

public import Papers.arxiv_2610_02983.Geometry.CartesianClippedPatch
public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnProjection

/-! The original Q_h acts only on a concrete clipped rectangular patch,
and its local L² bound holds for every original L² state. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem cartesianKuhnHat_support_subset_clippedPatch (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (i : CartesianCellIndex N) (a : CartesianInteriorIndex N)
    (ha : cartesianInteriorPoint o δ N a ∈ Set.range (cartesianFiniteSimplex o δ hδ N i).points) :
    Function.support (cartesianKuhnHat o δ hδ N (cartesianInteriorLatticeIndex N a)) ⊆
      cartesianClippedPatch o δ N i := by
  intro x hx
  constructor
  · by_contra hn
    exact hx (cartesianKuhnHat_zero_compl o δ hδ N _ (cartesianInteriorPoint_mem o δ hδ N a) hn)
  · exact cartesianKuhnStarPatch_subset_patch o δ hδ _ _
      (cartesianKuhnHat_tsupport_subset_cellStar o δ hδ N _ i ha (subset_closure hx))

theorem cartesianKuhnProjection_patch_sq_bound (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ)
    (u : Lp ℝ 2 (volume.restrict (openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j))))
    (i : CartesianCellIndex N) :
    (∫ x in simplicialCell (cartesianFiniteSimplex o δ hδ N i).points,
      (cartesianKuhnProjection o δ hδ N u x)^2) ≤ ∫ x in cartesianClippedPatch o δ N i, (u x)^2 :=
  cartesianKuhnProjection_local_sq_bound o δ hδ N u i _
    (cartesianClippedPatch_subset_domain o δ N i)
      (fun a => cartesianKuhnHat_support_subset_clippedPatch o δ hδ N i a)

theorem cartesianKuhnProjection_patch_norm_bound (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ)
    (u : Lp ℝ 2 (volume.restrict (openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j))))
    (i : CartesianCellIndex N) :
    bochnerL2Norm (volume.restrict (simplicialCell (cartesianFiniteSimplex o δ hδ N i).points))
      (cartesianKuhnProjection o δ hδ N u) ≤
        bochnerL2Norm (volume.restrict (cartesianClippedPatch o δ N i)) u :=
  cartesianKuhnProjection_local_norm_bound o δ hδ N u i _
    (cartesianClippedPatch_subset_domain o δ N i)
      (fun a => cartesianKuhnHat_support_subset_clippedPatch o δ hδ N i a)

theorem cartesianKuhnProjection_patch_congr (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ)
    (u v : Lp ℝ 2 (volume.restrict (openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j))))
    (i : CartesianCellIndex N) (he : u =ᵐ[volume.restrict (cartesianClippedPatch o δ N i)] v)
    {x : SpatialCoordinates d} (hx : x ∈ simplicialCell (cartesianFiniteSimplex o δ hδ N i).points)
      :
    cartesianKuhnProjection o δ hδ N u x=cartesianKuhnProjection o δ hδ N v x :=
  cartesianKuhnProjection_local_congr o δ hδ N u v i _
    (cartesianClippedPatch_subset_domain o δ N i)
      (fun a => cartesianKuhnHat_support_subset_clippedPatch o δ hδ N i a) he hx

end Papers.arxiv_2610_02983
