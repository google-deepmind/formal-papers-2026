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

public import Papers.arxiv_2610_02983.Spatial.WeightedLocalBoundaryAffine
public import Papers.arxiv_2610_02983.Spatial.BoxAllowedComparison

/-! The paper's actual allowed weight family supplies every local comparison
internally. Every original H²∩H¹₀ state has the uniform weighted local affine
approximation, for both weight signs and arbitrary powers, whenever hq≤1. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates (d + 1))}

theorem allowed_weight_dirichlet_h2_local_boundary_affine
    (hS : IsOpen S) (hc : Convex ℝ S) (hcompact : IsCompact (closure S))
    (ρ : SpatialProfile (volume.restrict S)) (hρ : ContDiffOn ℝ 1 ρ.value (closure S))
    (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C > 0, ∀ (a b : Fin (d+1) → ℝ) (_hpos : ∀ i, a i < b i)
      (hBS : openCoordinateBox a b ⊆ S) (h : ℝ),
      0 < h → (∀ i, h/κ ≤ b i-a i) → (∀ i, b i-a i ≤ κ*h) →
      ∀ J : Finset (Fin (d+1) × Bool),
      (∀ f ∈ J, coordinateClosedFace f.1 a b f.2 ⊆ frontier S) →
      ∀ (w : TimeWeight) (τ t η : ℝ), |η|=1 → h*w.q t ≤ 1 →
      ∀ u : WeakSobolevJet (d+1) 2 (volume.restrict S) S,
      WeakSobolevJet.value u ∈ dirichletSubspace S →
      ∃ (p : SpatialCoordinates (d+1) →ᵃ[ℝ] ℝ)
        (r : WeakSobolevJet (d+1) 1 (volume.restrict (openCoordinateBox a b))
          (openCoordinateBox a b)),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 a b f.2, p y=0) ∧
        (WeakSobolevJet.value r =ᵐ[volume.restrict (openCoordinateBox a b)]
          (fun x => WeakSobolevJet.value u x-p x)) ∧
        (((ρ.scaled η).multiplier w τ t).onSubdomain hBS).seminorm (WeakSobolevJet.value r)+
          h*(((ρ.scaled η).multiplier w τ t).onSubdomain hBS).seminorm (WeakSobolevJet.field 1 r) ≤
          C*h^2*‖subdomainLp hBS (((ρ.scaled η).multiplier w τ t).map
              (WeakSobolevJet.field 2 u))‖ := by
  have lipschitz := smooth_profile_lipschitz hS hc hcompact hρ
  let L := lipschitz.choose
  have hL := lipschitz.choose_spec.1
  have hLip := lipschitz.choose_spec.2
  have bound := weighted_dirichlet_h2_local_boundary_affine d κ
    (Real.exp (L*(d+1:ℕ)*κ)) hκ (Real.exp_pos _)
  refine ⟨bound.choose,bound.choose_spec.1,?_⟩
  intro a b hpos hBS h hh hlower hupper J hfaces w τ t η hη hm u hu
  have box := openCoordinateBox_nonempty a b hpos
  let y := box.choose
  have hy := box.choose_spec
  apply bound.choose_spec.2 S hS a b hpos hBS h hh hlower hupper J hfaces
    ((ρ.scaled η).multiplier w τ t) (((ρ.scaled η).multiplier w τ t).value y)
    (ρ.scaled_multiplier_pos η w τ t y) ?_ u hu
  filter_upwards [ae_restrict_mem (openCoordinateBox_isOpen a b).measurableSet] with x hx
  exact allowedWeight_box_comparison ρ L κ (by linarith only [hL]) (by linarith only [hκ]) hLip
    a b hpos hBS h hh hupper w τ t η hη hm hx hy

end Papers.arxiv_2610_02983
