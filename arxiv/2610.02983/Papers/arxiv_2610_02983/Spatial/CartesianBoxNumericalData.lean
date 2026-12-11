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

public import Papers.arxiv_2610_02983.Spatial.CartesianNumericalData
public import Papers.arxiv_2610_02983.Spatial.BoxDirichletRegularity
public import Papers.arxiv_2610_02983.Spatial.CartesianFullWeightInterface

/-! Original Cartesian numerical assumptions with the Dirichlet H2 domain
inclusion discharged on the actual fixed positive box. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
attribute [local instance] Classical.propDecidable

theorem cartesian_numericalData_of_box {d : ℕ} {S : Set (SpatialCoordinates (d + 1))}
    (hS : IsOpen S) (hc : Convex ℝ S) (hcompact : IsCompact (closure S))
    (lo hi : Fin (d + 1) → ℝ) (hpos : ∀ i, lo i < hi i)
    (hbox : openCoordinateBox lo hi = S)
    (ρ : SpatialProfile (volume.restrict S)) (hρ : ContDiffOn ℝ 2 ρ.value (closure S))
    (κ β τStar : ℝ) (hκ : 1 ≤ κ) (hβ : 0 < β) (hτStar : 0 ≤ τStar)
    (ω₀ ω : Set (SpatialCoordinates (d + 1))) (hω₀ : MeasurableSet ω₀)
    (hcompact₀ : IsCompact (closure ω₀)) (hω : IsOpen ω) (hinc : closure ω₀ ⊆ ω) :
    let a := boundedDirichletOriginalForm hS (Nat.succ_pos d)
      (hcompact.isBounded.subset subset_closure)
    ∃ hD : a.model.domain ≤ sobolevSubspace (d+1) (2*1) (volume.restrict S) S,
    ∃ ε > (0:ℝ), ε ≤ 1 ∧ ∃ Ctime > (0:ℝ), ∃ Csuper > (0:ℝ),
      ∃ (Capp : ℝ) (hCa : 0 < Capp), ∃ Cnum > (0:ℝ),
    ∀ (o δ : Fin (d+1) → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin (d+1) → ℕ)
      (hdom : openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)=S) (h : ℝ) (hh : 0 < h),
      (∀ j, h/κ ≤ δ j) → (∀ j, δ j ≤ h) →
    ∀ (w : TimeWeight) (g : TimeGrid) (_H : TimeWeightRegularity w g β), h*w.max ≤ ε →
    Nonempty (Section5.NumericalData a hD
      (show Reconstruction (dirichletSubspace S) (CartesianPhysicalState δ hδ N) from
        hdom ▸ cartesianReconstruction o δ hδ N)
      (cartesianPhysicalLaplacian o δ hδ N).toLinearMap 0
      (by cases hdom; exact cartesianLoadInterface o δ hδ N)
      (cartesianPhysicalControlExtension o δ hδ N ω).adjoint.toLinearMap
      g w ρ ω₀ hω₀
      (fun t => cartesianStateSeminorm o δ hδ N (ρ.multiplier w 0 t).value)
      (fun t => cartesianStateSeminorm o δ hδ N (ρ.multiplier w 0 t).value)
      (fun t => cartesianControlSeminorm o δ hδ N ω (ρ.multiplier w 0 t).value)
      τStar Ctime Csuper Cnum h (cartesianErrorScales Capp h hCa.le hh.le)) := by
  dsimp only
  have hD : (boundedDirichletOriginalForm hS (Nat.succ_pos d)
      (hcompact.isBounded.subset subset_closure)).model.domain ≤
      sobolevSubspace (d+1) (2*1) (volume.restrict S) S := by
    subst S
    exact box_dirichlet_domain_le_h2 (Nat.succ_pos d) lo hi hpos
  refine ⟨hD,?_⟩
  obtain ⟨ε,hε,he1,Ctime,hCt,Csuper,hCs,Capp,hCa,Cnum,hCn,hnum⟩ :=
    cartesian_numericalData hS hc hcompact ρ hρ κ β τStar hκ hβ hτStar ω₀ ω hω₀ hcompact₀ hω hinc
  refine ⟨ε,hε,he1,Ctime,hCt,Csuper,hCs,Capp,hCa,Cnum,hCn,?_⟩
  intro o δ hδ N hdom h hh hlower hupper w g H hsmall
  cases hdom
  exact hnum o δ hδ N rfl h hh hlower hupper hD w g H hsmall

end Papers.arxiv_2610_02983
