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

public import Papers.arxiv_2610_02983.Spatial.WeightedTime
public import Papers.arxiv_2610_02983.Control.PhysicalPotentialLoad
public import Papers.arxiv_2610_02983.Transfer.FiniteHalfspaceHeatContinuous

/-! Absorption of a bounded potential by the cubically weighted state term. -/

public section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- A sufficient lower bound for absorbing the potential is independent of the time grid. -/
theorem heat_potential_cube_threshold {C M q : ℝ} (hC : 0 ≤ C)
    (hq : 1 + 4 * C * M ^ 2 ≤ q) : 4 * C * M ^ 2 ≤ q ^ 3 := by
  have hterm : 0 ≤ 4 * C * M ^ 2 := by positivity
  have h : 1 ≤ q := by linarith
  exact (by linarith : 4 * C * M ^ 2 ≤ q).trans
    (by simpa using (le_self_pow₀ h (by decide : 3 ≠ 0)))

/-- Multiplication by a fixed bounded spatial potential is absorbed by the cubically weighted
zeroth-order term when the time weight is sufficiently large. -/
theorem heat_potential_weighted_cube {C : ℝ} (hC : 0 ≤ C) (g : TimeGrid) (w : TimeWeight)
    (ρ : SpatialProfile ν) (b : BoundedMultiplier ν) (hq : AEStronglyMeasurable w.q g.timeMeasure)
    (hmin : ∀ᵐ t ∂g.timeMeasure, 4 * C * b.bound ^ 2 ≤ (w.q t) ^ 3)
    (u : ℝ → Lp ℝ 2 ν) (hu : MemLp u 2 g.timeMeasure) :
    4 * C * timeSq g w.q 0 (fun t ↦ (ρ.multiplier w 0 t).seminorm) (fun t ↦ b.map (u t)) ≤
      timeSq g w.q 3 (fun t ↦ (ρ.multiplier w 0 t).seminorm) u := by
  have hbu := (b.continuousLinearMap (E := ℝ)).lipschitzWith.comp_memLp (map_zero _) hu
  have hi := ρ.timeSquareIntegrable_of_memLp g w 0 0 hq hbu
  have hj := ρ.timeSquareIntegrable_of_memLp g w 0 3 hq hu
  unfold timeSq
  rw [← integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) hj
  filter_upwards [hmin] with t ht
  let p := (ρ.multiplier w 0 t).seminorm (E := ℝ)
  have hpoint := Physical.weighted_potential_bound (ρ.multiplier w 0 t) b b.bound le_rfl (u t)
  have hp : (p (b.map (u t))) ^ 2 ≤ b.bound ^ 2 * (p (u t)) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg _ _) hpoint 2
  simp only [timeDensity, Real.rpow_zero, one_mul, Real.rpow_ofNat]
  calc
    _ ≤ 4 * C * (b.bound ^ 2 * (p (u t)) ^ 2) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (4 * C * b.bound ^ 2) * (p (u t)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (sq_nonneg _)

/-- Absorbs the original potential residual in the same weighted heat estimate. The gradient
quantity and the observation quantity are preserved, with a factor four in the estimate. -/
theorem heat_potential_cube_absorb {C G O : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hO : 0 ≤ O)
    (g : TimeGrid) (w : TimeWeight) (ρ : SpatialProfile ν) (b : BoundedMultiplier ν)
    (hq : AEStronglyMeasurable w.q g.timeMeasure)
    (hmin : ∀ᵐ t ∂g.timeMeasure, 4 * C * b.bound ^ 2 ≤ (w.q t) ^ 3)
    (u r : ℝ → Lp ℝ 2 ν) (hu : MemLp u 2 g.timeMeasure) (hr : MemLp r 2 g.timeMeasure)
    (hce : timeSq g w.q 3 (fun t ↦ (ρ.multiplier w 0 t).seminorm) u + G ≤
      C * (timeSq g w.q 0 (fun t ↦ (ρ.multiplier w 0 t).seminorm) r + O)) :
    timeSq g w.q 3 (fun t ↦ (ρ.multiplier w 0 t).seminorm) u + G ≤
      4 * C * (timeSq g w.q 0 (fun t ↦ (ρ.multiplier w 0 t).seminorm)
        (fun t ↦ r t + b.map (u t)) + O) := by
  let p := fun t ↦ (ρ.multiplier w 0 t).seminorm (E := ℝ)
  let v := fun t ↦ b.map (u t)
  have hv : MemLp v 2 g.timeMeasure :=
    (b.continuousLinearMap (E := ℝ)).lipschitzWith.comp_memLp (map_zero _) hu
  have htri := timeSq_sub_le g w.q w.nonneg 0 p (r + v) v
    (ρ.timeSquareIntegrable_of_memLp g w 0 0 hq (hr.add hv))
    (ρ.timeSquareIntegrable_of_memLp g w 0 0 hq hv)
  rw [add_sub_cancel_right] at htri
  have hp := heat_potential_weighted_cube hC g w ρ b hq hmin u hu
  change 4 * C * timeSq g w.q 0 p v ≤ timeSq g w.q 3 p u at hp
  change timeSq g w.q 3 p u + G ≤ C * (timeSq g w.q 0 p r + O) at hce
  change timeSq g w.q 3 p u + G ≤ 4 * C * (timeSq g w.q 0 p (r + v) + O)
  nlinarith only [hce, mul_le_mul_of_nonneg_left htri hC, hp, hG, mul_nonneg hC hO]

end Papers.arxiv_2610_02983
