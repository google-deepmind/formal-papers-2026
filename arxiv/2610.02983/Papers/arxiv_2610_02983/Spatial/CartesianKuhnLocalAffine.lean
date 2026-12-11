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

public import Papers.arxiv_2610_02983.Geometry.CartesianClippedBoundary
public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnAffineProjection
public import Papers.arxiv_2610_02983.Spatial.DirichletLocalAffine

/-! The original H²∩H¹₀ state supplies a physical-boundary-compatible
local affine approximant which the actual moment reconstruction reproduces. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983

theorem cartesianKuhnProjection_physical_affine {d : ℕ}
    (o δ : Fin (d + 1) → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin (d + 1) → ℕ)
    (i : CartesianCellIndex N) (p : SpatialCoordinates (d + 1) →ᵃ[ℝ] ℝ)
    (hp : ∀ f ∈ cartesianClippedPhysicalFaces o δ N i, ∀ y ∈
      coordinateClosedFace f.1 (cartesianClippedPatchLower o δ N i)
        (cartesianClippedPatchUpper o δ N i) f.2, p y = 0)
    {x : SpatialCoordinates (d + 1)}
      (hx : x ∈ simplicialCell (cartesianFiniteSimplex o δ hδ N i).points) :
    cartesianKuhnProjection o δ hδ N
      (boundedAffineLp (openCoordinateBox_isBounded o (fun j => o j+(N j:ℝ)*δ j)) p) x=p x :=
  cartesianKuhnProjection_affine_on_cell o δ hδ N i p
    (fun k hk => cartesianPhysicalFace_zero_on_boundaryCell o δ hδ N i p hp
      (subset_convexHull ℝ _ (Set.mem_range_self k)) hk) hx

theorem cartesianKuhn_h2_local_reproduced_affine (d : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C > 0, ∀ (o δ : Fin (d+1) → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin (d+1) → ℕ)
      (i : CartesianCellIndex N) (h : ℝ),
      0 < h → (∀ j, h/κ ≤ δ j) → (∀ j, δ j ≤ h) →
      ∀ u : WeakSobolevJet (d+1) 2
        (volume.restrict (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)))
        (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)),
      WeakSobolevJet.value u ∈ dirichletSubspace (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)) →
      let a := cartesianClippedPatchLower o δ N i
      let b := cartesianClippedPatchUpper o δ N i
      ∃ (p : SpatialCoordinates (d+1) →ᵃ[ℝ] ℝ)
        (r : WeakSobolevJet (d+1) 1 (volume.restrict (openCoordinateBox a b))
          (openCoordinateBox a b)),
        (∀ f ∈ cartesianClippedPhysicalFaces o δ N i, ∀ y ∈ coordinateClosedFace f.1 a b f.2,
          p y=0) ∧
        (∀ x ∈ simplicialCell (cartesianFiniteSimplex o δ hδ N i).points,
          cartesianKuhnProjection o δ hδ N
            (boundedAffineLp (openCoordinateBox_isBounded o (fun j => o j+(N j:ℝ)*δ j)) p) x=p x) ∧
        (WeakSobolevJet.value r =ᵐ[volume.restrict (openCoordinateBox a b)]
          (fun x => WeakSobolevJet.value u x-p x)) ∧
        ‖WeakSobolevJet.value r‖+h*‖WeakSobolevJet.field 1 r‖ ≤
          C*h^2*bochnerL2Norm (volume.restrict (cartesianClippedPatch o δ N i))
            (WeakSobolevJet.field 2 u) := by
  have bound := dirichlet_h2_local_boundary_affine d (5*κ) (by linarith)
  refine ⟨bound.choose, bound.choose_spec.1, ?_⟩
  intro o δ hδ N i h hh hlower hupper u hu
  dsimp only
  let a := cartesianClippedPatchLower o δ N i
  let b := cartesianClippedPatchUpper o δ N i
  have hpos (j : Fin (d+1)) : a j < b j := by
    have hb := (cartesianClippedPatch_width_bounds o δ hδ N i j).1
    change δ j ≤ b j-a j at hb
    linarith [hδ j]
  have hBS : openCoordinateBox a b ⊆ openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j) := by
    rw [← cartesianClippedPatch_eq_box]
    exact cartesianClippedPatch_subset_domain o δ N i
  have hl (j : Fin (d+1)) : h/(5*κ) ≤ b j-a j := by
    have hk : 0 < κ := by linarith
    have hd : h/(5*κ) ≤ h/κ :=
      div_le_div_of_nonneg_left hh.le hk (by linarith)
    exact hd.trans ((hlower j).trans (cartesianClippedPatch_width_bounds o δ hδ N i j).1)
  have hupp (j : Fin (d+1)) : b j-a j ≤ (5*κ)*h := by
    have hb := (cartesianClippedPatch_width_bounds o δ hδ N i j).2
    change b j-a j ≤ 5*δ j at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left (hupper j) (by norm_num : (0 : ℝ) ≤ 5)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hh.le))
  have approx := bound.choose_spec.2 _ (openCoordinateBox_isOpen _ _) a b hpos hBS h hh hl hupp
    (cartesianClippedPhysicalFaces o δ N i)
    (fun f hf => cartesianClippedPhysicalFaces_frontier o δ hδ N i f hf) u hu
  let p := approx.choose
  let r := approx.choose_spec.choose
  have props := approx.choose_spec.choose_spec
  refine ⟨p, r, props.1, fun x hx => cartesianKuhnProjection_physical_affine o δ hδ N i p
    props.1 hx, props.2.1, ?_⟩
  let H := WeakSobolevJet.field 2 u
  have he := subdomainLp_norm_eq_bochner hBS H
  have hs := congrArg (fun T => bochnerL2Norm (volume.restrict T) H)
    (cartesianClippedPatch_eq_box o δ N i)
  exact props.2.2.trans_eq (congrArg (fun z => bound.choose * h^2 * z) (he.trans hs.symm))

end Papers.arxiv_2610_02983
