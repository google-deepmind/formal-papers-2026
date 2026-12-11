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

public import Papers.arxiv_2610_02983.Spatial.DirichletBoxFace
public import Papers.arxiv_2610_02983.Spatial.BoundaryAffineLemma

/-! Apply the genuine boundary-affine lemma to every global H²∩H¹₀ state
on local physical boxes. Local boundary traces are discharged from the global
Dirichlet closure, and the Hessian norm is the actual local restriction. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983

theorem WeakSobolevJet.restrictSubdomain_truncate {d m n : ℕ}
    {S T : Set (SpatialCoordinates d)} (hTS : T ⊆ S) (hmn : m ≤ n)
    (u : WeakSobolevJet d n (volume.restrict S) S) :
    restrictSubdomain hTS (truncate hmn u)=truncate hmn (restrictSubdomain hTS u) := rfl

private theorem restrictedBoxTrace_zero {d : ℕ} {S : Set (SpatialCoordinates (d + 1))}
    (hS : IsOpen S) (a b : Fin (d + 1) → ℝ) (hpos : ∀ i, a i < b i)
    (hBS : openCoordinateBox a b ⊆ S) (J : Finset (Fin (d + 1) × Bool))
    (hfaces : ∀ f ∈ J, coordinateClosedFace f.1 a b f.2 ⊆ frontier S)
    (u : WeakSobolevJet (d + 1) 2 (volume.restrict S) S)
    (hu : WeakSobolevJet.value u ∈ dirichletSubspace S) :
    ∀ f ∈ J, weakJetBoxFaceLinearMap f.1 a b (hpos f.1) f.2
      (WeakSobolevJet.truncate (by decide : 1 ≤ 2) (WeakSobolevJet.restrictSubdomain hBS u))=0 := by
  have hu1 : WeakSobolevJet.truncate (by decide : 1 ≤ 2) u ∈ dirichletJetSpace S := by
    apply (mem_dirichletJetSpace_iff S hS _).mpr
    exact hu
  intro f hf
  have hz := dirichlet_subdomain_box_face_zero f.1 a b (hpos f.1) f.2 hBS
      (fun x hx => Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hS) (hfaces f hf hx))
      (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u) hu1
  rwa [WeakSobolevJet.restrictSubdomain_truncate] at hz

private theorem subdomainAffineValue_ae {d n : ℕ} {S T : Set (SpatialCoordinates d)}
    (hTS : T ⊆ S) (u : WeakSobolevJet d n (volume.restrict S) S)
    (p : SpatialCoordinates d →ᵃ[ℝ] ℝ) :
    (fun x => WeakSobolevJet.value (WeakSobolevJet.restrictSubdomain hTS u) x-p x)
      =ᵐ[volume.restrict T] (fun x => WeakSobolevJet.value u x-p x) := by
  rw [WeakSobolevJet.restrictSubdomain_value]
  filter_upwards [subdomainLp_ae hTS (WeakSobolevJet.value u)] with x hx
  rw [hx]

theorem dirichlet_h2_local_boundary_affine (d : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C > 0, ∀ (S : Set (SpatialCoordinates (d+1))), IsOpen S →
      ∀ (a b : Fin (d+1) → ℝ) (_hpos : ∀ i, a i < b i) (hBS : openCoordinateBox a b ⊆ S) (h : ℝ),
      0 < h → (∀ i, h/κ ≤ b i-a i) → (∀ i, b i-a i ≤ κ*h) →
      ∀ J : Finset (Fin (d+1) × Bool),
      (∀ f ∈ J, coordinateClosedFace f.1 a b f.2 ⊆ frontier S) →
      ∀ u : WeakSobolevJet (d+1) 2 (volume.restrict S) S,
      WeakSobolevJet.value u ∈ dirichletSubspace S →
      ∃ (p : SpatialCoordinates (d+1) →ᵃ[ℝ] ℝ)
        (r : WeakSobolevJet (d+1) 1 (volume.restrict (openCoordinateBox a b))
          (openCoordinateBox a b)),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 a b f.2, p y=0) ∧
        (WeakSobolevJet.value r =ᵐ[volume.restrict (openCoordinateBox a b)]
          (fun x => WeakSobolevJet.value u x-p x)) ∧
        ‖WeakSobolevJet.value r‖+h*‖WeakSobolevJet.field 1 r‖ ≤
          C*h^2*‖subdomainLp hBS (WeakSobolevJet.field 2 u)‖ := by
  have bound := OriginalForm.boundary_affine_lemma d κ hκ
  refine ⟨bound.choose,bound.choose_spec.1,?_⟩
  intro S hS a b hpos hBS h hh hlower hupper J hfaces u hu
  have htrace := restrictedBoxTrace_zero hS a b hpos hBS J hfaces u hu
  have box := bound.choose_spec.2 a b hpos h hh hlower hupper J
    (WeakSobolevJet.restrictSubdomain hBS u) htrace
  have residual := box.choose_spec.choose_spec
  exact ⟨box.choose,box.choose_spec.choose,residual.1,
    residual.2.1.trans (subdomainAffineValue_ae hBS u box.choose),residual.2.2⟩

end Papers.arxiv_2610_02983
