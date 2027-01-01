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

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

theorem reflection (w z : ℂ) :
    ‖1 - conj z * w‖^2 - ‖w - z‖^2 = (1 - ‖w‖^2) * (1 - ‖z‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_conj,Complex.normSq_one,map_mul,starRingEnd_self_apply,
    one_mul,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem reflected_nonneg (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ log ‖Complex.canonicalFactor 1 z w‖ := by
  by_cases he : w = z
  · simp [he]
  rw [Complex.canonicalFactor_apply,Complex.ofReal_one,one_pow,one_mul,norm_div]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  apply Real.log_nonneg
  rw [le_div_iff₀ hp,one_mul,← sq_le_sq₀ hp.le (norm_nonneg _),← sub_nonneg,reflection]
  rw [mem_ball,dist_zero_right] at hw hz
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hw.le))
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hz.le))

/-- Analyticity on a neighborhood of the closed unit disk. -/
def inside (f : ℂ → ℂ) := AnalyticOnNhd ℂ f (closedBall 0 1)

/-- Poisson-weighted circular average of the log modulus. -/
def logMean (f : ℂ → ℂ) (w : ℂ) :=
  circleAverage (poissonKernel 0 w • (fun z => Real.log ‖f z‖)) 0 1

theorem formula (hf : inside f) (hw : w ∈ ball (0 : ℂ) 1) (hn : f w ≠ 0) :
    log ‖f w‖ = logMean f w - ∑ᶠ z : ℂ,
      (MeromorphicOn.divisor f (ball 0 1) z : ℝ) * log ‖Complex.canonicalFactor 1 z w‖ := by
  unfold inside at hf
  have ha := hf w (ball_subset_closedBall hw)
  have ht := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt hw
    (ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn) hf.meromorphicOn
  simpa only [ha.meromorphicTrailingCoeffAt_of_ne_zero hn,sub_zero,logMean] using ht

theorem jensen (hf : inside f) (hw : w ∈ ball (0 : ℂ) 1) (hn : f w ≠ 0) :
    log ‖f w‖ ≤ logMean f w := by
  rw [formula hf hw hn]
  apply sub_le_self
  apply finsum_nonneg
  intro z
  by_cases hz : z ∈ ball (0:ℂ) 1
  · have hd : 0 ≤ MeromorphicOn.divisor f (ball 0 1) z :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg (AnalyticOnNhd.mono hf ball_subset_closedBall) z
    exact mul_nonneg (by exact_mod_cast hd) (reflected_nonneg hw hz)
  rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz,Int.cast_zero,zero_mul]

theorem root_free (hf : inside f) (hw : w ∈ ball (0 : ℂ) 1)
    (hn : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) : log ‖f w‖ = logMean f w := by
  rw [formula hf hw (hn _ hw)]
  suffices ∀ z : ℂ, MeromorphicOn.divisor f (ball 0 1) z = 0 by simp [this]
  intro z
  by_cases hz : z ∈ ball (0:ℂ) 1
  · have ha := hf z (ball_subset_closedBall hz)
    rw [MeromorphicOn.divisor_apply
      (AnalyticOnNhd.mono hf ball_subset_closedBall).meromorphicOn hz,
      ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hn _ hz)]
    simp
  exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
