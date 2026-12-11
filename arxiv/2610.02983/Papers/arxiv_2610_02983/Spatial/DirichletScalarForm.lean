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

public import Papers.arxiv_2610_02983.Spatial.WeakWeightedForm
public import Papers.arxiv_2610_02983.Spatial.ShiftedFormBounds

/-! Identification of the original scalar Dirichlet form with the actual
weak gradient pairing; no alternative energy or domain is introduced. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem dirichlet_scalarForm_eq (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S)
    (u v : dirichletSubspace S) (U V : WeakSobolevJet d 1 (volume.restrict S) S)
    (hU : WeakSobolevJet.value U = (u : Lp ℝ 2 (volume.restrict S)))
    (hV : WeakSobolevJet.value V = (v : Lp ℝ 2 (volume.restrict S))) :
    (boundedDirichletOriginalForm hS hd hb).scalarForm u v=weakGradientPairing U V := by
  let a := boundedDirichletOriginalForm hS hd hb
  have hu : U ∈ dirichletJetSpace S := (mem_dirichletJetSpace_iff S hS U).mpr (hU ▸ u.property)
  have hv : V ∈ dirichletJetSpace S := (mem_dirichletJetSpace_iff S hS V).mpr (hV ▸ v.property)
  have heU : a.valueEquiv (dirichletJetEnergy U hu)=u := Subtype.ext hU
  have heV : a.valueEquiv (dirichletJetEnergy V hv)=v := Subtype.ext hV
  change a.scalarForm u v= _
  rw [← heU,← heV]
  exact a.scalarForm_value (dirichletJetEnergy U hu) (dirichletJetEnergy V hv)

theorem dirichlet_scalarForm_canonical (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S)
    (u v : dirichletSubspace S) :
    (boundedDirichletOriginalForm hS hd hb).scalarForm u v=
      weakGradientPairing
        (domainSobolevJet hS (ae_restrict_mem hS.measurableSet) (dirichletSubspace_sobolev S) u)
        (domainSobolevJet hS (ae_restrict_mem hS.measurableSet) (dirichletSubspace_sobolev S) v) :=
  dirichlet_scalarForm_eq hS hd hb u v _ _ (domainSobolevJet_value _ _ _ _)
    (domainSobolevJet_value _ _ _ _)

end Papers.arxiv_2610_02983
