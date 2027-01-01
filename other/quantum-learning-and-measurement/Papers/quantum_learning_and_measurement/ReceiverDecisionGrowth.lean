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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionBias
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Distance between evolutions from a one-sided radial derivative bound
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem integrated_distance {f v : ℝ → H} {b : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hb : Continuous b)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (v t) t)
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (h : ∀ t ∈ Icc 0 T, ⟪f t, v t⟫ ≤ ‖f t‖ * b t) :
    ‖f T‖ ≤ ‖f 0‖ + ∫ t in (0:ℝ)..T, b t := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let g := fun t => Real.sqrt (‖f t‖^2 + ε^2)
  let q := fun t => g t - ∫ s in (0:ℝ)..t, b s
  let d := fun t => (2*⟪f t,v t⟫)/(2*g t) - b t
  have low (t : ℝ) : ‖f t‖ ≤ g t :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have diff (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt q (d t) t := by
    have hg := (((hd t ht).norm_sq).add_const (ε^2)).sqrt
      (show ‖f t‖^2 + ε^2 ≠ 0 by positivity)
    exact hg.sub (intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
      (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt)
  have dec : AntitoneOn q (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (diff t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' : t ∈ Icc 0 T := interior_subset ht
    have hgt : 0 < g t := by unfold g; positivity
    apply sub_nonpos.mpr
    apply (div_le_iff₀ (by positivity : 0 < 2*g t)).mpr
    nlinarith only [h t ht',mul_le_mul_of_nonneg_right (low t) (hp t ht')]
  have hh := dec (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hg0 : g 0 ≤ ‖f 0‖ + ε := by
    unfold g
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith [mul_nonneg (norm_nonneg (f 0)) hε.le]⟩
  simp only [q,intervalIntegral.integral_same,sub_zero] at hh
  linarith only [low T,hg0,hh]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
