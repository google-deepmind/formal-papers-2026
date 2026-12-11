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

public import Papers.arxiv_2610_02983.Control.ConformingHeatControl
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Pointwise parabolic scaling in Remarks 7.1 and 7.3 of the public first version. -/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2610_02983.Physical

/-- An upper parabolic step bound controls the physical mesh scale from both sides.
The constants depend only on the prefactor and the parabolic step bound. -/
theorem physicalMeshScale_parabolic_bounds {κ c h dt : ℝ}
    (hκ : 0 ≤ κ) (hc : 0 < c) (hh : 0 < h) (hdt : 0 < dt) (hstep : dt ≤ c * h ^ 2) :
    (κ * min 1 (c ^ (-(2 / 5 : ℝ)))) * h ^ (-(4 / 5 : ℝ)) ≤ physicalMeshScale κ h dt ∧
      physicalMeshScale κ h dt ≤ κ * h ^ (-(4 / 5 : ℝ)) := by
  have hpow : (h ^ (2 : ℕ)) ^ (-(2 / 5 : ℝ)) = h ^ (-(4 / 5 : ℝ)) := by
    rw [← Real.rpow_natCast_mul hh.le]
    norm_num
  have htime : c ^ (-(2 / 5 : ℝ)) * h ^ (-(4 / 5 : ℝ)) ≤ dt ^ (-(2 / 5 : ℝ)) := by
    simpa only [Real.mul_rpow hc.le (sq_nonneg h), hpow] using
      Real.rpow_le_rpow_of_nonpos hdt hstep (by norm_num : -(2 / 5 : ℝ) ≤ 0)
  have hspace : 0 ≤ h ^ (-(4 / 5 : ℝ)) := Real.rpow_nonneg hh.le _
  constructor
  · rw [mul_assoc, physicalMeshScale]
    apply mul_le_mul_of_nonneg_left _ hκ
    apply le_min
    · simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (min_le_left 1 (c ^ (-(2 / 5 : ℝ)))) hspace
    · exact (mul_le_mul_of_nonneg_right (min_le_right 1 _) hspace).trans htime
  · exact mul_le_mul_of_nonneg_left (min_le_left _ _) hκ

/-- In the parabolic regime the physical mesh scale is comparable to the spatial power,
uniformly over both mesh sizes. -/
theorem physicalMeshScale_parabolic_comparable {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∀ h dt : ℝ, 0 < h → 0 < dt → dt ≤ c * h ^ 2 →
      A * h ^ (-(4 / 5 : ℝ)) ≤ physicalMeshScale κ h dt ∧
        physicalMeshScale κ h dt ≤ B * h ^ (-(4 / 5 : ℝ)) := by
  refine ⟨κ * min 1 (c ^ (-(2 / 5 : ℝ))),
    mul_pos hκ (lt_min zero_lt_one (Real.rpow_pos_of_pos hc _)), κ, hκ, ?_⟩
  intro h dt hh hdt hstep
  exact physicalMeshScale_parabolic_bounds hκ.le hc hh hdt hstep

/-- The terminal factor in the parabolic scaling of Remark 7.1 decays at spatial power
four fifths, with a positive rate independent of the mesh sizes. -/
theorem physicalMeshScale_parabolic_terminal_factor {κ T d₀ : ℝ} (hκ : 0 < κ)
    (hT : 0 < T) (hd₀ : 0 < d₀) :
    ∃ rate > (0 : ℝ), ∀ h dt : ℝ, 0 < h → 0 < dt → dt ≤ (T ^ 2)⁻¹ * h ^ 2 →
      Real.exp (-d₀ * physicalMeshScale κ h dt) ≤ Real.exp (-rate * h ^ (-(4 / 5 : ℝ))) := by
  obtain ⟨A, hA, _, _, hb⟩ :=
    physicalMeshScale_parabolic_comparable hκ (inv_pos.mpr (sq_pos_of_pos hT))
  refine ⟨d₀ * A, mul_pos hd₀ hA, ?_⟩
  intro h dt hh hdt hstep
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul, mul_assoc, neg_le_neg_iff] using
    mul_le_mul_of_nonneg_left (hb h dt hh hdt hstep).1 hd₀.le

/-- The spatial exponent in the parabolic estimate strictly exceeds the half-power
appearing in the comparison in Remark 7.1. -/
theorem parabolic_spatial_power_ratio :
    Tendsto (fun h : ℝ ↦ h ^ (-(4 / 5 : ℝ)) / h ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop := by
  refine (tendsto_rpow_neg_nhdsGT_zero (y := -(3 / 10 : ℝ)) (by norm_num)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  rw [← Real.rpow_sub hh]
  norm_num

end Papers.arxiv_2610_02983.Physical
