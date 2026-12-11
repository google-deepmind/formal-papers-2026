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

public import Papers.arxiv_2610_02983.Spatial.FirstGradientAssembly

/-! Assemble a genuine H1 jet from all actual scalar weak gradient components. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {ν : Measure (SpatialCoordinates d)} [IsFiniteMeasureOnCompacts ν]
  {S : Set (SpatialCoordinates d)}

/-- The order-zero and order-one fields assembled from a scalar L² function and its coordinate
gradient data. -/
@[expose]
def firstComponentFields (u : Lp ℝ 2 ν) (g : Fin d → Lp ℝ 2 ν) : JetFields d 1 ν :=
  Fin.cases ((OperatorMultiplier.const scalarZeroFiber).map u) (fun j => by
    have hj : j=0 := Fin.eq_zero j
    subst j
    exact firstGradientAssembly g)

/-- The first-order weak Sobolev jet obtained when the supplied coordinate fields are weak
derivatives of u. -/
@[expose]
def firstComponentJet (u : Lp ℝ 2 ν) (g : Fin d → Lp ℝ 2 ν)
    (hg : ∀ i, IsWeakSpatialDerivative ν S (EuclideanSpace.basisFun (Fin d) ℝ i) u (g i)) :
    WeakSobolevJet d 1 ν S := by
  refine ⟨firstComponentFields u g,?_⟩
  intro k α i
  have hk : k=0 := Fin.eq_zero k
  subst k
  have hα : α=Sym.nil := Sym.eq_nil_of_card_zero α
  subst α
  change IsWeakSpatialDerivative ν S _
    (derivativeComponent Sym.nil ((OperatorMultiplier.const scalarZeroFiber).map u))
    (derivativeComponent (Sym.cons i Sym.nil) (firstGradientAssembly g))
  rw [scalarZeroFiber_component,firstGradientAssembly_component]
  exact hg i

theorem firstComponentJet_value (u : Lp ℝ 2 ν) (g : Fin d → Lp ℝ 2 ν)
    (hg : ∀ i, IsWeakSpatialDerivative ν S (EuclideanSpace.basisFun (Fin d) ℝ i) u (g i)) :
    WeakSobolevJet.value (firstComponentJet u g hg)=u := scalarZeroFiber_component u Sym.nil

theorem firstComponentJet_gradient (u : Lp ℝ 2 ν) (g : Fin d → Lp ℝ 2 ν)
    (hg : ∀ i, IsWeakSpatialDerivative ν S (EuclideanSpace.basisFun (Fin d) ℝ i) u (g i))
      (i : Fin d) :
    derivativeComponent (Sym.cons i Sym.nil)
      (WeakSobolevJet.field 1 (firstComponentJet u g hg))=g i :=
  firstGradientAssembly_component g i

omit [IsFiniteMeasureOnCompacts ν] in
theorem firstGradientAssembly_norm_sq (g : Fin d → Lp ℝ 2 ν) :
    ‖firstGradientAssembly g‖^2=∑ i, ‖g i‖^2 := by
  rw [derivativeField_norm_sq,← (Sym.oneEquiv : Fin d ≃ Sym (Fin d) 1).sum_comp]
  change (∑ i, ‖derivativeComponent (Sym.cons i Sym.nil) (firstGradientAssembly g)‖^2)=_
  simp only [firstGradientAssembly_component]

end Papers.arxiv_2610_02983
