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

public import Papers.arxiv_2610_02983.Spatial.PhysicalBoxBoundaryAffine

/-! Appendix B, Lemma B.1: all weak H² states on an arbitrary coordinate
box, with actual zero traces on any selected physical faces. The h² constant
is chosen before the box, mesh size, face set, and state. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.OriginalForm

theorem boundary_affine_lemma (d : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C > 0, ∀ (a b : Fin (d+1) → ℝ) (hpos : ∀ i, a i < b i) (h : ℝ),
      0 < h → (∀ i, h/κ ≤ b i-a i) → (∀ i, b i-a i ≤ κ*h) →
      ∀ J : Finset (Fin (d+1) × Bool),
      ∀ u : WeakSobolevJet (d+1) 2 (volume.restrict (openCoordinateBox a b))
        (openCoordinateBox a b),
      (∀ f ∈ J, weakJetBoxFaceLinearMap f.1 a b (hpos f.1) f.2
        (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u)=0) →
      ∃ (p : SpatialCoordinates (d+1) →ᵃ[ℝ] ℝ)
        (r : WeakSobolevJet (d+1) 1 (volume.restrict (openCoordinateBox a b))
          (openCoordinateBox a b)),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 a b f.2, p y=0) ∧
        (WeakSobolevJet.value r =ᵐ[volume.restrict (openCoordinateBox a b)]
          (fun x => WeakSobolevJet.value u x-p x)) ∧
        ‖WeakSobolevJet.value r‖+h*‖WeakSobolevJet.field 1 r‖ ≤
          C*h^2*‖WeakSobolevJet.field 2 u‖ := by
  obtain ⟨C,hC,hbound⟩ := physicalBox_h2_boundary_affine_actual d κ hκ
  refine ⟨C,hC,?_⟩
  intro a b hpos h hh hlower hupper
  let ℓ : Fin (d+1) → ℝ := fun i => b i-a i
  have hb : b=(fun i => a i+ℓ i) := by funext i; dsimp [ℓ]; ring
  have hℓ : ∀ i, 0 < ℓ i := fun i => sub_pos.mpr (hpos i)
  have hl : ∀ i, h/κ ≤ ℓ i := hlower
  have hu : ∀ i, ℓ i ≤ κ*h := hupper
  clear_value ℓ
  subst b
  exact hbound a ℓ hℓ h hh hl hu

end Papers.arxiv_2610_02983.OriginalForm
