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

public import Papers.arxiv_2610_02983.Spatial.DirichletLocalAffine
public import Papers.arxiv_2610_02983.Spatial.LocalWeightedNorm

/-! Local weighted boundary approximation for every original H²∩H¹₀ state.
Only the actual positive local weight comparison enters; the anchor cancels. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983

private theorem weightedAffineResidual_bound {W s h B v v' g g' H H' : ℝ}
    (hW : 0 < W) (hs : 0 < s) (hh : 0 ≤ h) (hB : 0 ≤ B)
    (hv : v' ≤ W * s * v) (hg : g' ≤ W * s * g) (he : v + h * g ≤ B * h ^ 2 * H)
    (hH : H ≤ (W / s) * H') : v'+h*g' ≤ W^2*B*h^2*H' := by
  calc
    v'+h*g' ≤ W*s*(v+h*g) := by
      nlinarith only [hv, mul_le_mul_of_nonneg_left hg hh]
    _ ≤ W*s*(B*h^2*H) := mul_le_mul_of_nonneg_left he (mul_pos hW hs).le
    _ ≤ W*s*(B*h^2*((W/s)*H')) := by gcongr
    _ = _ := by field_simp

theorem weighted_dirichlet_h2_local_boundary_affine (d : ℕ) (κ W : ℝ) (hκ : 1 ≤ κ) (hW : 0 < W) :
    ∃ C > 0, ∀ (S : Set (SpatialCoordinates (d+1))), IsOpen S →
      ∀ (a b : Fin (d+1) → ℝ) (_hpos : ∀ i, a i < b i) (hBS : openCoordinateBox a b ⊆ S) (h : ℝ),
      0 < h → (∀ i, h/κ ≤ b i-a i) → (∀ i, b i-a i ≤ κ*h) →
      ∀ J : Finset (Fin (d+1) × Bool),
      (∀ f ∈ J, coordinateClosedFace f.1 a b f.2 ⊆ frontier S) →
      ∀ (w : BoundedMultiplier (volume.restrict S)) (s : ℝ), 0 < s →
      (∀ᵐ x ∂volume.restrict (openCoordinateBox a b), |w.value x| ≤ W*s ∧ s ≤ W*|w.value x|) →
      ∀ u : WeakSobolevJet (d+1) 2 (volume.restrict S) S,
      WeakSobolevJet.value u ∈ dirichletSubspace S →
      ∃ (p : SpatialCoordinates (d+1) →ᵃ[ℝ] ℝ)
        (r : WeakSobolevJet (d+1) 1 (volume.restrict (openCoordinateBox a b))
          (openCoordinateBox a b)),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 a b f.2, p y=0) ∧
        (WeakSobolevJet.value r =ᵐ[volume.restrict (openCoordinateBox a b)]
          (fun x => WeakSobolevJet.value u x-p x)) ∧
        (w.onSubdomain hBS).seminorm (WeakSobolevJet.value r)+
          h*(w.onSubdomain hBS).seminorm (WeakSobolevJet.field 1 r) ≤
          C*h^2*‖subdomainLp hBS (w.map (WeakSobolevJet.field 2 u))‖ := by
  have bound := dirichlet_h2_local_boundary_affine d κ hκ
  refine ⟨W^2*bound.choose,mul_pos (sq_pos_of_pos hW) bound.choose_spec.1,?_⟩
  intro S hS a b hpos hBS h hh hlower hupper J hfaces w s hs hw u hu
  have box := bound.choose_spec.2 S hS a b hpos hBS h hh hlower hupper J hfaces u hu
  let r := box.choose_spec.choose
  have residual := box.choose_spec.choose_spec
  refine ⟨box.choose,r,residual.1,residual.2.1,?_⟩
  have hw1 : ∀ᵐ x ∂volume.restrict (openCoordinateBox a b), |(w.onSubdomain hBS).value x| ≤ W*s :=
    hw.mono fun _ hx => hx.1
  have hw2 : ∀ᵐ x ∂volume.restrict (openCoordinateBox a b), s ≤ W*|(w.onSubdomain hBS).value x| :=
    hw.mono fun _ hx => hx.2
  have hv := (w.onSubdomain hBS).seminorm_le_anchor W s hw1 (WeakSobolevJet.value r)
  have hg := (w.onSubdomain hBS).seminorm_le_anchor W s hw1 (WeakSobolevJet.field 1 r)
  have hH := (w.onSubdomain hBS).norm_le_seminorm_anchor W s hs hw2
    (subdomainLp hBS (WeakSobolevJet.field 2 u))
  rw [BoundedMultiplier.onSubdomain_seminorm] at hH
  exact weightedAffineResidual_bound hW hs hh.le bound.choose_spec.1.le hv hg residual.2.2 hH

end Papers.arxiv_2610_02983
