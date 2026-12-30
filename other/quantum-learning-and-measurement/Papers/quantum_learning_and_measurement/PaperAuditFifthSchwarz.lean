/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.PaperAuditFifthCubic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Keeping the cubic correction at the physical bias
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Metric


/-- The odd projection keeps the two focal distances bounded in sum. -/
theorem ellipse_odd (z w : ℂ)
    (hz : ‖z + 1‖ + ‖z - 1‖ ≤ 2 * Real.sqrt (12 / 5))
    (hw : ‖w + 1‖ + ‖w - 1‖ ≤ 2 * Real.sqrt (12 / 5)) :
    ‖(z - w) / 2 + 1‖ + ‖(z - w) / 2 - 1‖ ≤ 2 * Real.sqrt (12/5) := by
  rw [show (z - w) / 2 + 1 = ((z + 1) - (w - 1)) / 2 by ring,
    show (z - w) / 2 - 1 = ((z - 1) - (w + 1)) / 2 by ring,
    norm_div, norm_div, Complex.norm_ofNat]
  linarith [norm_sub_le (z + 1) (w - 1), norm_sub_le (z - 1) (w + 1)]

/-- Apply Schwarz's lemma to the cubic of a holomorphic map vanishing at zero. -/
theorem ellipse_schwarz (g : ℂ → ℂ) (dg : Differentiable ℂ g) (hg : g 0 = 0)
    (hell : ∀ z, ‖z‖ < 1 → ‖g z + 1‖ + ‖g z - 1‖ ≤ 2 * Real.sqrt (12 / 5))
    {w : ℂ} (hw : ‖w‖ < 1) :
    ‖g w‖ * (1 - ‖g w‖ ^ 2 / 18) ≤ 271/200 * ‖w‖ := by
  have hd : Differentiable ℂ (fun z => flatten (g z)) :=
    dg.sub ((dg.pow 3).div_const 18)
  have hzero : flatten (g 0) = 0 := by simp [hg, flatten]
  have hmaps : Set.MapsTo (fun z => flatten (g z)) (ball 0 1)
      (closedBall (flatten (g 0)) (271/200)) := by
    rw [hzero]
    exact fun z hz => mem_closedBall_zero_iff.mpr
      (flatten_ellipse _ (hell z (mem_ball_zero_iff.mp hz)))
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hmaps
    (mem_ball_zero_iff.mpr hw)
  simp only [hzero, dist_zero_right, div_one] at hh
  have h := norm_sub_norm_le (g w) (g w ^ 3 / 18)
  rw [norm_div, norm_pow, Complex.norm_ofNat] at h
  unfold flatten at hh
  linarith only [hh, h]

/-- A holomorphic signed test at opposite arguments. The normalization of the
physical endpoint bias is the only condition needed beyond the disk estimate. -/
theorem signed_bound (p : ℂ → ℂ) (dp : Differentiable ℂ p)
    (hell : ∀ z, ‖z‖ < 1 → ‖p z + 1‖ + ‖p z - 1‖ ≤ 2 * Real.sqrt (12 / 5))
    (κ : ℝ) (hk : 0 ≤ κ)
    (hunit : ‖(p ((κ : ℂ) / 2) - p (-((κ : ℂ) / 2))) / 2‖ ≤ 1) :
    ‖(p ((κ : ℂ) / 2) - p (-((κ : ℂ) / 2))) / 2‖ *
      (1 - ‖(p ((κ : ℂ) / 2) - p (-((κ : ℂ) / 2))) / 2‖ ^ 2 / 18) ≤ 271/400 * κ := by
  by_cases he : κ < 2
  · let g := fun z : ℂ => (p z - p (-z)) / 2
    have dg : Differentiable ℂ g := (dp.sub (dp.comp differentiable_id.neg)).div_const 2
    have hg : g 0 = 0 := by simp [g]
    have hh : ∀ z, ‖z‖ < 1 → ‖g z + 1‖ + ‖g z - 1‖ ≤ 2 * Real.sqrt (12/5) :=
      fun z hz => ellipse_odd _ _ (hell z hz) (hell (-z) (by simpa))
    have hn : ‖(κ : ℂ) / 2‖ = κ / 2 := by
      rw [norm_div, Complex.norm_of_nonneg hk, Complex.norm_ofNat]
    have hw : ‖(κ : ℂ) / 2‖ < 1 := by rw [hn]; linarith
    have hr := ellipse_schwarz g dg hg hh hw
    rw [hn] at hr
    exact hr.trans_eq (by ring)
  · have ht := norm_nonneg ((p ((κ : ℂ) / 2) - p (-((κ : ℂ) / 2))) / 2)
    linarith only [he, hunit, pow_nonneg ht 3]

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
