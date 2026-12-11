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

public import Papers.arxiv_2610_02983.Control.SpectralFilterRayleigh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The effective frequency cutoff for autonomous systems in Remark 7.5. -/

public noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2610_02983.Physical

/-- The cutoff parameter obtained from the physical mesh width and the time step. -/
def effectiveSpectralMesh (β h dt : ℝ) : ℝ := max h (dt ^ β⁻¹)

/-- Reducing the usable frequency range makes the autonomous time-step condition hold
with temporal prefactor one. -/
theorem effectiveSpectralMesh_bounds {β h dt : ℝ} (hβ : 0 < β) (hh : 0 < h) (hdt : 0 ≤ dt) :
    (effectiveSpectralMesh β h dt) ^ (-β) ≤ h ^ (-β) ∧
      dt ≤ (effectiveSpectralMesh β h dt) ^ β := by
  refine ⟨Real.rpow_le_rpow_of_nonpos hh (le_max_left _ _) (neg_nonpos.mpr hβ.le), ?_⟩
  calc
    dt = (dt ^ β⁻¹) ^ β := (Real.rpow_inv_rpow hdt hβ.ne').symm
    _ ≤ (effectiveSpectralMesh β h dt) ^ β :=
      Real.rpow_le_rpow (Real.rpow_nonneg hdt _) (le_max_right _ _) hβ.le

/-- Independent refinement of the two positive discretization steps sends the effective
parameter to zero and the admissible frequency scale to infinity. -/
theorem effectiveSpectralMesh_refinement {ι : Type*} {l : Filter ι} {h dt : ι → ℝ} {β : ℝ}
    (hβ : 0 < β) (hh : Tendsto h l (𝓝 0)) (hdt : Tendsto dt l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < h i) :
    Tendsto (fun i => effectiveSpectralMesh β (h i) (dt i)) l (𝓝 0) ∧
      Tendsto (fun i => (effectiveSpectralMesh β (h i) (dt i)) ^ (-β)) l atTop := by
  have hpow : Tendsto (fun i => (dt i) ^ β⁻¹) l (𝓝 0) :=
    hdt.rpow_const_nhds_zero (inv_pos.mpr hβ)
  have ht : Tendsto (fun i => effectiveSpectralMesh β (h i) (dt i)) l (𝓝 0) := by
    simpa [effectiveSpectralMesh] using hh.max hpow
  refine ⟨ht, tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hβ) |>.comp ?_⟩
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨ht, hpos.mono (fun i hi => hi.trans_le (le_max_left _ _))⟩

/-- A partial spectral inequality holds with the same observation map, eigenspaces and
frequency-dependent factor when restricted to the effective cutoff. -/
theorem partial_spectral_bound_at_effective_cutoff {X U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup U]
    [NormedSpace ℝ U] (A : X →L[ℝ] X) (observe : X →L[ℝ] U) (factor : ℝ → ℝ)
    {β κ h dt : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) (hh : 0 < h) (hdt : 0 ≤ dt)
    (hs : ∀ cutoff ∈ Icc 0 (κ * h ^ (-β)), ∀ x ∈ spectralFilterSpace A cutoff,
      ‖x‖ ≤ factor cutoff * ‖observe x‖) :
    dt ≤ (effectiveSpectralMesh β h dt) ^ β ∧
      ∀ cutoff ∈ Icc 0 (κ * (effectiveSpectralMesh β h dt) ^ (-β)),
        ∀ x ∈ spectralFilterSpace A cutoff, ‖x‖ ≤ factor cutoff * ‖observe x‖ := by
  obtain ⟨hrange, hstep⟩ := effectiveSpectralMesh_bounds hβ hh hdt
  refine ⟨hstep, ?_⟩
  intro cutoff hcutoff
  exact hs cutoff ⟨hcutoff.1, hcutoff.2.trans (mul_le_mul_of_nonneg_left hrange hκ)⟩

end Papers.arxiv_2610_02983.Physical
