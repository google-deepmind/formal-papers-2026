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

public import Papers.arxiv_2610_02983.Control.ObservedRegionLp

/-! Actual a.e. spatial support as a closed Hilbert subspace, and recovery by zero extension. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.Physical
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} (ω : Set Ω)

/-- The subspace of real `L²` functions whose restriction to the complement of `ω` vanishes. -/
@[expose]
def supportedRegionSpace : Submodule ℝ (Lp ℝ 2 ν) := (restrictRegionCLM (ν := ν) ωᶜ).ker

theorem supportedRegionSpace_closed : IsClosed (supportedRegionSpace (ν := ν) ω : Set (Lp ℝ 2 ν)) :=
  (restrictRegionCLM (ν := ν) ωᶜ).isClosed_ker

theorem mem_supportedRegionSpace_iff (hω : MeasurableSet ω) (u : Lp ℝ 2 ν) :
    u ∈ supportedRegionSpace ω ↔ ∀ᵐ x ∂ν, x ∉ ω → u x = 0 := by
  change restrictRegionLp ωᶜ u = 0 ↔ _
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have he := restrictRegionLp_ae ωᶜ u
  constructor
  · intro hz
    apply (ae_restrict_iff' hω.compl).mp
    filter_upwards [he,hz] with x hx hz
    exact hx.symm.trans hz
  · intro hz
    have hh := (ae_restrict_iff' hω.compl).mpr hz
    exact he.trans hh

theorem zeroExtend_restrict_of_supported (hω : MeasurableSet ω) (u : Lp ℝ 2 ν)
    (hu : u ∈ supportedRegionSpace ω) : zeroExtendLp hω (restrictRegionLp ω u) = u := by
  have hz := (mem_supportedRegionSpace_iff ω hω u).mp hu
  apply Lp.ext
  filter_upwards [zeroExtendLp_ae hω (restrictRegionLp ω u),
    (ae_restrict_iff' hω).mp (restrictRegionLp_ae ω u),hz] with x he hr hh
  rw [he]
  by_cases hx : x ∈ ω
  · rw [indicator_of_mem hx,hr hx]
  · rw [indicator_of_notMem hx,hh hx]

end Papers.arxiv_2610_02983.Physical
