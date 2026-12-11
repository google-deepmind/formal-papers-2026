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

public import Papers.arxiv_2610_02983.Control.MassRegularizerStrong
public import Papers.arxiv_2610_02983.Control.DirichletTimeLoad

/-! The true Dirichlet pivot mass has contractive regularizers converging in the full energy and
   Bochner norms. -/
public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem dirichletTimeMass_nonneg (hS : IsOpen S) (v : DirichletEnergyState S) :
    0 ≤ inner ℝ (dirichletTimeMass S hS v) v := by
  let := dirichletEnergyState_complete hS
  change 0 ≤ inner ℝ ((dirichletStateValue S).adjoint (dirichletStateValue S v)) v
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact real_inner_self_nonneg

theorem dirichletTimeMass_dense (hS : IsOpen S) : DenseRange (dirichletTimeMass S hS) := by
  let := dirichletEnergyState_complete hS
  apply adjoint_mass_denseRange (dirichletStateValue S)
  exact conformingEmbed_injective (dirichletSubspace S) hS (ae_restrict_mem hS.measurableSet)

/-- The regularization of the Dirichlet energy state given by the time mass operator composed
with its ε-shifted inverse. -/
@[expose] def dirichletMassRegularizer (S : Set (SpatialCoordinates d)) (hS : IsOpen S)
    (ε : ℝ) (hε : 0 < ε) : DirichletEnergyState S →L[ℝ] DirichletEnergyState S := by
  letI := dirichletEnergyState_complete hS
  exact positiveMassRegularizer (dirichletTimeMass S hS) (dirichletTimeMass_nonneg hS) ε hε

theorem dirichletMassRegularizer_norm (hS : IsOpen S) (ε : ℝ) (hε : 0 < ε)
    (v : DirichletEnergyState S) : ‖dirichletMassRegularizer S hS ε hε v‖ ≤ ‖v‖ := by
  let := dirichletEnergyState_complete hS
  exact positiveMassRegularizer_norm (dirichletTimeMass S hS) (dirichletTimeMass_nonneg hS) ε hε v

theorem dirichletMassRegularizer_strong (hS : IsOpen S) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) (v : DirichletEnergyState S) :
    Tendsto (fun n => dirichletMassRegularizer S hS (ε n) (hε n) v) atTop (𝓝 v) := by
  let := dirichletEnergyState_complete hS
  exact positiveMassRegularizer_strong (dirichletTimeMass S hS) (dirichletTimeMass_nonneg hS)
    (dirichletTimeMass_dense hS) ε hε hlim v


theorem dirichletMassRegularizer_bochner_strong (hS : IsOpen S) (T : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T))) :
    Tendsto (fun n => (dirichletMassRegularizer S hS (ε n) (hε n)).compLpL 2
      (volume.restrict (Ioc 0 T)) Y) atTop (𝓝 Y) := by
  let := dirichletEnergyState_complete hS
  exact compLpL_strong_of_contractions (volume.restrict (Ioc 0 T))
    (fun n => dirichletMassRegularizer S hS (ε n) (hε n))
    (fun n => dirichletMassRegularizer_norm hS (ε n) (hε n))
    (dirichletMassRegularizer_strong hS ε hε hlim) Y

end Papers.arxiv_2610_02983
