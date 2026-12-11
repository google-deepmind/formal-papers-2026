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

public import Papers.arxiv_2610_02983.Spatial.HigherAllowedData
public import Papers.arxiv_2610_02983.Continuous.FormSelfAdjoint
public import Papers.arxiv_2610_02983.Section3.OriginalWeights

/-! General coefficient spatial analytic realization. Original elliptic graph regularity
remains an explicit manuscript hypothesis. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
namespace Papers.arxiv_2610_02983
variable {d m : ℕ} {S : Set (SpatialCoordinates d)}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem higherCoefficient_analytic_realization
    (hΩ : IsBoundedLipschitzDomain S F)
    (a : MultiDerivativeIndex d m → MultiDerivativeIndex d m → BoundedWeakCoefficient S (2 * m))
    (hsym : ∀ α β,
      ((a α β).derivative []).value =ᵐ[volume.restrict S] ((a β α).derivative []).value)
    (hcoer : ∃ c > (0 : ℝ), ∀ v : HigherDirichletEnergy S m,
      c * ‖v‖ * ‖v‖ ≤ higherCoefficientForm S m (fun α β => (a α β).derivative []) v v)
    (hD : (higherCoefficientOriginalForm hΩ.isOpen (fun α β => (a α β).derivative
        []) hsym hcoer).model.domain ≤
      sobolevSubspace d (2 * m) (volume.restrict S) S)
    {Creg : ℝ} (_hCreg : 0 < Creg)
    (hgraph : ∀ z : (higherCoefficientOriginalForm hΩ.isOpen (fun α β => (a α β).derivative
        []) hsym hcoer).model.domain,
      ‖SobolevHilbert.ofJet (domainSobolevJet hΩ.isOpen
          (ae_restrict_mem hΩ.isOpen.measurableSet) hD z)‖ ≤
        Creg * ‖(higherCoefficientOriginalForm hΩ.isOpen (fun α β => (a α β).derivative
            []) hsym hcoer).model.operator z‖)
    (r : SpatialCoordinates d → ℝ) (hr : SmoothOnClosure r S) :
    let f := higherCoefficientOriginalForm hΩ.isOpen (fun α β => (a α β).derivative []) hsym hcoer
    f.model.domain=higherDirichletSubspace S m ⊓ sobolevSubspace d (2*m) (volume.restrict S) S ∧
    Dense (f.model.domain : Set (Lp ℝ 2 (volume.restrict S))) ∧
    IsClosed (f.model.operatorGraph : Set (Lp ℝ 2 (volume.restrict S) × Lp ℝ 2
        (volume.restrict S))) ∧
    (∀ z : f.model.domain, 0 ≤ inner ℝ (f.model.operator z) (z : Lp ℝ 2 (volume.restrict S))) ∧
    (∀ y g : Lp ℝ 2 (volume.restrict S),
      (∀ z : f.model.domain,
        inner ℝ (f.model.operator z) y=inner ℝ (z : Lp ℝ 2 (volume.restrict S)) g) ↔
        ∃ z : f.model.domain, (z : Lp ℝ 2 (volume.restrict S))=y ∧ f.model.operator z=g) ∧
    (∀ z : f.model.domain,
      ‖domainSobolevJet hΩ.isOpen (ae_restrict_mem hΩ.isOpen.measurableSet) hD z‖ ≤
        Creg*‖f.model.operator z‖) ∧
    ∃ ρ : SpatialProfile (volume.restrict S), ρ.value=r ∧
      ∃ c > (0:ℝ), ∃ C Ccomm : ℝ, 0 < C ∧ 0 < Ccomm ∧
        ∀ (w : TimeWeight) (τStar : ℝ),
        Section3.AllowedFamily hΩ.isOpen (ae_restrict_mem hΩ.isOpen.measurableSet)
          (higherDirichletSubspace_sobolev S m) hD f.scalarForm f.model.operator
          ρ w c C Ccomm τStar := by
  let : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (hΩ.isBounded.measure_lt_top (μ := volume))⟩
  dsimp only
  let f := higherCoefficientOriginalForm hΩ.isOpen (fun α β => (a α β).derivative []) hsym hcoer
  refine ⟨higherCoefficient_operator_domain_eq hΩ.isOpen a hsym hcoer hD,
    f.model.domain_dense,f.model.operatorGraph_isClosed,f.model.operator_nonneg,
    f.model.operator_adjoint_graph_iff,?_,?_⟩
  · intro z
    exact (SobolevHilbert.toJet_norm_le (SobolevHilbert.ofJet
      (domainSobolevJet hΩ.isOpen (ae_restrict_mem hΩ.isOpen.measurableSet) hD z))).trans (hgraph z)
  · have profile := exists_profile_of_smooth hΩ.isOpen hΩ.isBounded r hr
    have smooth : SmoothOnClosure profile.choose.value S := by rwa [profile.choose_spec]
    have weights := higherCoefficient_allowed_family_uniform hΩ a hsym hcoer profile.choose smooth
    have upper := weights.choose_spec.2
    have comm := upper.choose_spec
    have bounds := comm.choose_spec
    exact ⟨profile.choose,profile.choose_spec,weights.choose,weights.choose_spec.1,upper.choose,
      comm.choose,bounds.1,bounds.2.1,bounds.2.2 hD⟩

end Papers.arxiv_2610_02983
