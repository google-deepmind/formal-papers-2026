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

public import Papers.arxiv_2610_02983.Control.MassRegularizedPaths
public import Papers.arxiv_2610_02983.Control.DirichletMassRegularization
public import Papers.arxiv_2610_02983.Control.DirichletMassWeakDerivative

/-! The same original control state and load are strongly approximated by genuine continuous energy
   paths. -/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Papers.arxiv_2610_02983
theorem FiniteDirichletControlIdentity.regularized_time_paths
    {d : ℕ} {S : Set (SpatialCoordinates d)} {T : ℝ}
    (hS : IsOpen S) [IsFiniteMeasure (volume.restrict S)]
    {b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict S))}
    {y0 : Lp ℝ 2 (volume.restrict S)}
    {Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T))}
    {U : Lp (Lp ℝ 2 (volume.restrict S)) 2 (volume.restrict (Ioc 0 T))}
    (hid : FiniteDirichletControlIdentity T S b y0 Y U)
    (g : TimeGrid) (hT : g.period = T)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    ∃ u du : ℕ → ℝ → DirichletEnergyState S,
    ∃ hu : ∀ n, MemLp (u n) 2 (volume.restrict (Ioc 0 T)),
    ∃ hd : ∀ n, MemLp (du n) 2 (volume.restrict (Ioc 0 T)),
      (∀ n, ContinuousOn (u n) (Icc 0 T)) ∧
      (∀ n, HasWeakTimeDerivative g (u n) (du n)) ∧
      (∀ n, u n =ᵐ[volume.restrict (Ioc 0 T)]
        (fun t => dirichletMassRegularizer S hS (ε n) (hε n) (Y t))) ∧
      (∀ n, (fun t => dirichletTimeMass S hS (du n t)) =ᵐ[volume.restrict (Ioc 0 T)]
        (fun t => dirichletMassRegularizer S hS (ε n) (hε n) (dirichletTimeLoad T hS b Y U t))) ∧
      Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 Y) ∧
      Tendsto (fun n => ((hd n).continuousLinearMap_comp (dirichletTimeMass S hS)).toLp
        (fun t => dirichletTimeMass S hS (du n t))) atTop (𝓝 (dirichletTimeLoad T hS b Y U)) := by
  subst T
  let := dirichletEnergyState_complete hS
  have hμ : g.timeMeasure=volume.restrict (Ioc 0 g.period) := by
    rw [TimeGrid.timeMeasure,restrict_Ioo_eq_restrict_Ioc]
  have hex := mass_regularized_time_paths (V :=
    DirichletEnergyState S) (dirichletTimeMass S hS) (dirichletTimeMass_nonneg hS)
    (dirichletTimeMass_dense hS) hμ Y (dirichletTimeLoad g.period hS b Y U)
    (hid.mass_weak_time_derivative hS g rfl) ε hε hlim
  simpa only [dirichletMassRegularizer] using hex

end Papers.arxiv_2610_02983
