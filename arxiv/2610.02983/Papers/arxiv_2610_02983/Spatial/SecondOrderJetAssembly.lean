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

public import Papers.arxiv_2610_02983.Spatial.DerivativeFieldAssembly
public import Papers.arxiv_2610_02983.Spatial.SobolevTruncation

/-! A genuine H¹ jet and proved second coordinate derivative identities
assemble the original symmetric H² jet, preserving its original first jet. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {ν : Measure (SpatialCoordinates d)} [IsFiniteMeasureOnCompacts ν]
  {S : Set (SpatialCoordinates d)}

/-- The order-zero, order-one and proposed order-two fields assembled into one family. -/
@[expose]
def secondOrderFields (u : WeakSobolevJet d 1 ν S) (A : Lp (DerivativeFiber d 2) 2 ν) :
    JetFields d 2 ν :=
  Fin.cases (WeakSobolevJet.field (m := 1) 0 u) (Fin.cases (WeakSobolevJet.field (m :=
    1) 1 u) (fun j => by
    have hj : j=0 := Fin.eq_zero j
    subst j
    exact A))

/-- The second-order weak jet obtained by adjoining a compatible field of second derivatives. -/
@[expose]
def secondOrderJet (u : WeakSobolevJet d 1 ν S) (A : Lp (DerivativeFiber d 2) 2 ν)
    (hA : ∀ i j : Fin d, IsWeakSpatialDerivative ν S (EuclideanSpace.basisFun (Fin d) ℝ j)
      (derivativeComponent (Sym.cons i Sym.nil) (WeakSobolevJet.field (m := 1) 1 u))
      (derivativeComponent (Sym.cons j (Sym.cons i Sym.nil)) A)) : WeakSobolevJet d 2 ν S := by
  refine ⟨secondOrderFields u A,?_⟩
  intro k α j
  fin_cases k
  · exact u.property 0 α j
  · obtain ⟨i,β,hβ⟩ := Sym.exists_eq_cons_of_succ α
    have he := Sym.eq_nil_of_card_zero β
    subst β
    subst α
    exact hA i j

theorem secondOrderJet_truncate (u : WeakSobolevJet d 1 ν S) (A : Lp (DerivativeFiber d 2) 2 ν)
    (hA : ∀ i j : Fin d, IsWeakSpatialDerivative ν S (EuclideanSpace.basisFun (Fin d) ℝ j)
      (derivativeComponent (Sym.cons i Sym.nil) (WeakSobolevJet.field (m := 1) 1 u))
      (derivativeComponent (Sym.cons j (Sym.cons i Sym.nil)) A)) :
    WeakSobolevJet.truncate (by omega : 1 ≤ 2) (secondOrderJet u A hA) = u := by
  apply Subtype.ext
  funext k
  fin_cases k <;> rfl

theorem secondOrderJet_hessian (u : WeakSobolevJet d 1 ν S) (A : Lp (DerivativeFiber d 2) 2 ν)
    (hA : ∀ i j : Fin d, IsWeakSpatialDerivative ν S (EuclideanSpace.basisFun (Fin d) ℝ j)
      (derivativeComponent (Sym.cons i Sym.nil) (WeakSobolevJet.field (m := 1) 1 u))
      (derivativeComponent (Sym.cons j (Sym.cons i Sym.nil)) A)) :
    WeakSobolevJet.field 2 (secondOrderJet u A hA) = A := rfl

end Papers.arxiv_2610_02983
