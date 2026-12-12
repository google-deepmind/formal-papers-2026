/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.UniformAncillaDilution
public import Papers.arxiv_2611_30220.UniformProductSpectrum
public import Papers.arxiv_2611_30220.UniformSplitAverage
public import Papers.arxiv_2611_30220.UniformSplitLimit
public import Papers.arxiv_2611_30220.CalibratedDiscrimination

/-! Corollary 26: the right slope and optimality of the finite-error coefficient 1/k. -/
public section
noncomputable section
open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2611_30220.Ancilla
open Representations
open Papers.arxiv_2611_30220.ClassicalCurve
open Papers.arxiv_2611_30220.ConditionalContinuity (splitSlope)
open ConditionalContinuity (uniformMatrix uniformMatrix_density)

/-- For e at most one ancillary atom, the gain from splitting that atom is a lower
bound on the gain from spreading the same total mass uniformly over the other labels. -/
theorem maximallyMixed_split_lower (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (m : ℕ) (i : C) {e : ℝ} (he : e ∈ Icc 0 (1 / (Fintype.card C : ℝ))) :
    e * splitSlope (fun _ : C ↦ 1 / (Fintype.card C : ℝ)) i e ≤
      calibratedPhi (uniformMatrix C) m e := by
  let w := fun _ : C ↦ 1 / (Fintype.card C : ℝ)
  let Q := fun s ↦ classicalSubentropy
    (fun z : C × Option (Fin (m + 1)) ↦ extremalVector m s z.2 * w z.1)
  have hval (s : ℝ) : calibratedPhi (uniformMatrix C) m s = Q s - classicalSubentropy w :=
    maximallyMixed_calibratedSubentropy_eq_classical C (extremalVector m s)
  have hzero : Q 0 = classicalSubentropy w :=
    sub_eq_zero.mp ((hval 0).symm.trans (calibratedPhi_zero _ (uniformMatrix_density C).1 m))
  have hl := uniform_split_le_product C m i he
  change e * splitSlope w i e ≤ Q e - Q 0 at hl
  rwa [hzero, ← hval e] at hl

private theorem error_endpoint_pos (m : ℕ) : 0 < uniformError m := by
  have hn : (1 : ℝ) < (m + 2 : ℕ) := by exact_mod_cast (by omega : 1 < m + 2)
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hn)

/-- For each fixed n=m+2 and k=card C, the quotient Φ(e)/e tends to 1/k from the right. -/
theorem maximallyMixed_calibratedPhi_div_error_tendsto (C : Type*)
    [Fintype C] [DecidableEq C] [Nonempty C] (m : ℕ) :
    Tendsto (fun e : ℝ ↦ calibratedPhi (uniformMatrix C) m e / e) (𝓝[>] 0)
      (𝓝 (1 / (Fintype.card C : ℝ))) := by
  let i : C := Classical.choice inferInstance
  have hpos : 0 < 1 / (Fintype.card C : ℝ) := by positivity
  have hnear : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 (min (1 / (Fintype.card C : ℝ)) (uniformError m)) :=
    Ioo_mem_nhdsGT_of_mem ⟨le_rfl, lt_min hpos (error_endpoint_pos m)⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (uniform_splitSlope_tendsto C i)
    tendsto_const_nhds
  · filter_upwards [hnear] with e he
    apply (le_div_iff₀ he.1).mpr
    simpa only [mul_comm e] using
      maximallyMixed_split_lower C m i ⟨he.1.le, (lt_min_iff.mp he.2).1.le⟩
  · filter_upwards [hnear] with e he
    apply (div_le_iff₀ he.1).mpr
    simpa only [div_eq_mul_inv, one_mul, mul_comm e] using
      maximallyMixed_calibratedPhi_le C m ⟨he.1.le, (lt_min_iff.mp he.2).2.le⟩

/-- The calibrated curve has right derivative 1/k at zero. -/
theorem maximallyMixed_calibratedPhi_right_derivative (C : Type*)
    [Fintype C] [DecidableEq C] [Nonempty C] (m : ℕ) :
    HasDerivWithinAt (calibratedPhi (uniformMatrix C) m) (1 / (Fintype.card C : ℝ)) (Ioi 0) 0 := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl _)).mpr
  simpa only [slope_fun_def_field, calibratedPhi_zero _ (uniformMatrix_density C).1, sub_zero] using
    maximallyMixed_calibratedPhi_div_error_tendsto C m

end Papers.arxiv_2611_30220.Ancilla
