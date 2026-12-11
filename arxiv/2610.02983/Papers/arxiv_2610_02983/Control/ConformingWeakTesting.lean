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

public import Papers.arxiv_2610_02983.Control.ConformingDirichletState
public import Papers.arxiv_2610_02983.Control.ConformingRegionControl
public import Papers.arxiv_2610_02983.Control.PhysicalWeakTesting
public import Papers.arxiv_2610_02983.Control.TimeWeakTesting

/-! Every term of the original conforming equation in the actual time reconstruction spaces. -/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem conforming_forward_reconstructed_weak_identity
    (hS : IsOpen S) (hd : 0 < d) (hSb : Bornology.IsBounded S)
    (X : Submodule ℝ (Lp ℝ 2 (volume.restrict S))) [FiniteDimensional ℝ X]
    (hX : X ≤ dirichletSubspace S)
    (ω : Set (SpatialCoordinates d)) (g : TimeGrid)
    (b : Fin g.steps → BoundedMultiplier (volume.restrict S))
    (u : Fin g.steps → Lp ℝ 2 ((volume.restrict S).restrict ω))
    (y φ : Fin (g.steps + 1) → X)
    (hy : Physical.ForwardEquation g.dt
      (fun i => Physical.galerkinStiffness (boundedDirichletOriginalForm hS hd hSb) X hX +
        Physical.conformingPotential X (b i)) (Physical.conformingRegionControl X ω) u y) :
    let E := X.subtypeₗᵢ;
    let G := (dirichletStateGradient S).comp (dirichletGalerkinState hS hd hSb X hX);
    let K := (Physical.restrictRegionCLM (E := ℝ) (ν := volume.restrict S) ω).adjoint;
    -inner ℝ (timeCellReconstruction g (fun i => E (y i.succ)))
        (timeCellReconstruction g (fun i => E (g.dt⁻¹ • (φ i.succ-φ i.castSucc))))+
      inner ℝ (timeCellReconstruction g (fun i => G (y i.succ)))
        (timeCellReconstruction g (fun i => G (φ i.castSucc)))+
      inner ℝ (timeCellReconstruction g (fun i => (b i).map (E (y i.succ))))
        (timeCellReconstruction g (fun i => E (φ i.castSucc)))=
      inner ℝ (E (y 0)) (E (φ 0))+
        inner ℝ (timeCellReconstruction g (fun i => K (u i)))
          (timeCellReconstruction g (fun i => E (φ i.castSucc)))-
        inner ℝ (E (y (Fin.last g.steps))) (E (φ (Fin.last g.steps))) := by
  dsimp only
  rw [timeCellReconstruction_difference_inner]
  simp only [timeCellReconstruction_inner,LinearIsometry.inner_map_map,
      ContinuousLinearMap.comp_apply,
    ← dirichletGalerkinState_stiffness]
  have hpot i : inner ℝ ((b i).map (X.subtypeₗᵢ (y i.succ))) (X.subtypeₗᵢ (φ i.castSucc))=
      inner ℝ (Physical.conformingPotential X (b i) (y i.succ)) (φ i.castSucc) := by
    exact (X.inner_orthogonalProjectionOnto_eq_of_mem_right (φ i.castSucc)
      ((b i).map (X.subtypeₗᵢ (y i.succ)))).symm
  have hcontrol i : inner ℝ ((Physical.restrictRegionCLM (E := ℝ) (ν :=
    volume.restrict S) ω).adjoint (u i))
      (X.subtypeₗᵢ (φ i.castSucc))=inner ℝ (Physical.conformingRegionControl X ω (u i))
        (φ i.castSucc) := by
    exact (X.inner_orthogonalProjectionOnto_eq_of_mem_right (φ i.castSucc)
      ((Physical.restrictRegionCLM (E := ℝ) (ν := volume.restrict S) ω).adjoint (u i))).symm
  simp only [hpot,hcontrol]
  have hw := Physical.forward_equation_weak_identity g.dt_pos.ne'
    (fun i => Physical.galerkinStiffness (boundedDirichletOriginalForm hS hd hSb) X hX+
      Physical.conformingPotential X (b i)) (Physical.conformingRegionControl X ω) u y φ hy
  simp only [add_apply,inner_add_left,Finset.sum_add_distrib,mul_add] at hw
  linarith only [hw]

theorem conforming_fixed_forward_reconstructed_weak_identity
    (hS : IsOpen S) (hd : 0 < d) (hSb : Bornology.IsBounded S)
    (X : Submodule ℝ (Lp ℝ 2 (volume.restrict S))) [FiniteDimensional ℝ X]
    (hX : X ≤ dirichletSubspace S)
    (T : ℝ) (ω : Set (SpatialCoordinates d)) (g : TimeGrid) (hT : g.period = T)
    (b : Fin g.steps → BoundedMultiplier (volume.restrict S))
    (u : Fin g.steps → Lp ℝ 2 ((volume.restrict S).restrict ω))
    (y φ : Fin (g.steps + 1) → X)
    (hy : Physical.ForwardEquation g.dt
      (fun i => Physical.galerkinStiffness (boundedDirichletOriginalForm hS hd hSb) X hX +
        Physical.conformingPotential X (b i)) (Physical.conformingRegionControl X ω) u y) :
    let E := X.subtypeₗᵢ;
    let G := (dirichletStateGradient S).comp (dirichletGalerkinState hS hd hSb X hX);
    let K := (Physical.restrictRegionCLM (E := ℝ) (ν := volume.restrict S) ω).adjoint;
    -inner ℝ (fixedTimeCellReconstruction T g hT (fun i => E (y i.succ)))
        (fixedTimeCellReconstruction T g hT (fun i => E (g.dt⁻¹ • (φ i.succ-φ i.castSucc))))+
      inner ℝ (fixedTimeCellReconstruction T g hT (fun i => G (y i.succ)))
        (fixedTimeCellReconstruction T g hT (fun i => G (φ i.castSucc)))+
      inner ℝ (fixedTimeCellReconstruction T g hT (fun i => (b i).map (E (y i.succ))))
        (fixedTimeCellReconstruction T g hT (fun i => E (φ i.castSucc)))=
      inner ℝ (E (y 0)) (E (φ 0))+
        inner ℝ (fixedTimeCellReconstruction T g hT (fun i => K (u i)))
          (fixedTimeCellReconstruction T g hT (fun i => E (φ i.castSucc)))-
        inner ℝ (E (y (Fin.last g.steps))) (E (φ (Fin.last g.steps))) := by
  subst T
  exact conforming_forward_reconstructed_weak_identity hS hd hSb X hX ω g b u y φ hy

end Papers.arxiv_2610_02983
