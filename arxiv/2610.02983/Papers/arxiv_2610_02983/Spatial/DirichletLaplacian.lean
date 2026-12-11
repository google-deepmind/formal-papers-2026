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

public import Papers.arxiv_2610_02983.Spatial.WeakLaplacian

/-! The genuine Dirichlet form operator acts as the actual negative
Laplacian on H² ∩ H¹₀. The converse H² regularity is not assumed or claimed. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

/-- The Dirichlet energy state obtained by truncating a second-order jet with Dirichlet value to
first order. -/
@[expose]
def dirichletH2Energy (u : WeakSobolevJet d 2 (volume.restrict S) S)
    (hu : WeakSobolevJet.value u ∈ dirichletSubspace S) : DirichletEnergy S :=
  ⟨SobolevHilbert.ofJet (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u),hu⟩

theorem dirichletH2Energy_value (u : WeakSobolevJet d 2 (volume.restrict S) S)
    (hu : WeakSobolevJet.value u ∈ dirichletSubspace S) :
    conformingEmbed (m := 1) (S := S) (dirichletSubspace S) (dirichletH2Energy u hu) =
      WeakSobolevJet.value u := rfl

theorem dirichletH2Energy_green (hS : IsOpen S)
    (u : WeakSobolevJet d 2 (volume.restrict S) S)
    (hu : WeakSobolevJet.value u ∈ dirichletSubspace S) (v : DirichletEnergy S) :
    dirichletForm S (dirichletH2Energy u hu) v =
      inner ℝ (negativeLaplacian u) (conformingEmbed (m := 1) (S :=
        S) (dirichletSubspace S) v) := by
  exact negativeLaplacian_dirichlet hS u (SobolevHilbert.toJet v.val)
    ((mem_dirichletJetSpace_iff S hS _).mpr v.property)

/-- The Dirichlet operator-domain element represented by the second-order jet, with its negative
Laplacian as operator value. -/
@[expose]
def dirichletH2DomainElement (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S)
    (u : WeakSobolevJet d 2 (volume.restrict S) S)
    (hu : WeakSobolevJet.value u ∈ dirichletSubspace S) :
    (boundedDirichletOriginalForm hS hd hb).model.domain :=
  (boundedDirichletOriginalForm hS hd hb).model.domainElement
    (dirichletH2Energy u hu) (negativeLaplacian u) (dirichletH2Energy_green hS u hu)

theorem dirichletH2DomainElement_value (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S)
    (u : WeakSobolevJet d 2 (volume.restrict S) S)
    (hu : WeakSobolevJet.value u ∈ dirichletSubspace S) :
    (dirichletH2DomainElement hS hd hb u hu : Lp ℝ 2 (volume.restrict S)) =
      WeakSobolevJet.value u := rfl

theorem dirichletH2DomainElement_operator (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S)
    (u : WeakSobolevJet d 2 (volume.restrict S) S)
    (hu : WeakSobolevJet.value u ∈ dirichletSubspace S) :
    (boundedDirichletOriginalForm hS hd hb).model.operator (dirichletH2DomainElement hS hd hb u hu)
        =
      negativeLaplacian u :=
  (boundedDirichletOriginalForm hS hd hb).model.operator_domainElement _ _ _

theorem h2_dirichlet_le_domain (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S) :
    sobolevSubspace d 2 (volume.restrict S) S ⊓ dirichletSubspace S ≤
      (boundedDirichletOriginalForm hS hd hb).model.domain := by
  rintro _ ⟨⟨u,rfl⟩,hu⟩
  exact (dirichletH2DomainElement hS hd hb u hu).property

end Papers.arxiv_2610_02983
