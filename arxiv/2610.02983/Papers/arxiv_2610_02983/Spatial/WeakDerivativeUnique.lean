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

public import Papers.arxiv_2610_02983.Spatial.WeakDerivative
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Uniqueness of the genuine spatial weak derivative on an open domain. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S : Set E}

/-- An L² class supported on the open domain is determined by all its smooth
compactly supported tests. Restricting volume to S supplies hν. -/
theorem spatial_eq_zero_of_tests (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    (v : Lp ℝ 2 ν) (h : ∀ φ : SpatialTest S, inner ℝ v (φ.toLp ν) = 0) : v = 0 := by
  have ha := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp v).locallyIntegrable (by norm_num)).locallyIntegrableOn S)
    (fun φ hφ hc hs => by
      let ψ : SpatialTest S := ⟨φ, hφ, hc, hs⟩
      have hp := h ψ
      rw [L2.inner_def] at hp
      convert hp using 1
      apply integral_congr_ae
      filter_upwards [ψ.toLp_ae ν] with x hx
      simp only [hx, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rfl)
  apply Lp.ext
  filter_upwards [ha, hν, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := ν)] with x hx hxs hz
  exact (hx hxs).trans hz.symm

namespace IsWeakSpatialDerivative
variable {e : E} {u v v' : Lp ℝ 2 ν}

theorem unique (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    (h : IsWeakSpatialDerivative ν S e u v) (h' : IsWeakSpatialDerivative ν S e u v') :
    v = v' := by
  apply sub_eq_zero.mp
  apply spatial_eq_zero_of_tests hS hν
  intro φ
  rw [inner_sub_left]
  have hh := h φ
  have hh' := h' φ
  linarith

/-- There are no nonzero weak derivatives of the zero class. -/
theorem of_zero (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    (h : IsWeakSpatialDerivative ν S e 0 v) : v = 0 :=
  h.unique hS hν zero
end IsWeakSpatialDerivative
end Papers.arxiv_2610_02983
