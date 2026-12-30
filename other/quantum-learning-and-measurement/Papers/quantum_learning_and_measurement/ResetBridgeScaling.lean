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

public import Papers.quantum_learning_and_measurement.ResetBridgeChoice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp limiting signal and energy for the repeated phase
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Finset ResetInventory StopTail
namespace Endpoint

variable {m : Menu} {s : Schedule} {γ : Angle}


open Filter Topology
variable {n : ℕ} {z : ℝ} {S : ResetInventory.Sequence}


theorem rate_limit (S : ResetInventory.Sequence) (hz : 0 ≤ z) :
    Tendsto (fun n => rate (S.schedule n) (angle z n (S.schedule n))) atTop (𝓝 (1/2)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (((angle_limit S hz).pow 2).div_const 6)
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub (burst_limit S hz)
  simpa only [slope,rate,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero,one_pow,mul_one]
    using ((h.pow 2).mul h').div_const 2

theorem scale_limit (S : ResetInventory.Sequence) (hz : 0 ≤ z) :
    Tendsto (fun n => scale n (S.schedule n) (angle z n (S.schedule n))) atTop (𝓝 (z^2)) := by
  have h := (((tendsto_const_nhds (x := (2:ℝ))).mul (rate_limit S hz)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub (Tree.log_reciprocal 1))).mul
      (tendsto_const_nhds (x := z^2))
  rw [show (2:ℝ)*(1/2)*(1-0)*z^2 = z^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [squared S hz,attempts_pos] with n hs hp
  rw [scale,hs,mul_assoc _ (attempts n:ℝ),mul_div_cancel₀ _ hp.ne']

theorem lower_limit (S : ResetInventory.Sequence) (hz : 0 ≤ z) :
    Tendsto (fun n => lower n (S.schedule n) (angle z n (S.schedule n)))
      atTop (𝓝 (Tree.curve z)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (2:ℝ))).mul tailBound_limit)
  have h' := ((tendsto_const_nhds (x := (1:ℝ))).sub (scale_limit S hz).neg.rexp).sqrt
  simpa only [lower,Tree.curve,mul_zero,sub_zero,one_mul] using h.mul h'

theorem price_limit (S : ResetInventory.Sequence) (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => Real.log n * ((angle z n (S.schedule n)).θ^2 *
      (W n (S.schedule n) : ℝ))) atTop (𝓝 ((2*z)^2)) := by
  have h := ((tendsto_const_nhds (x := z^2)).mul S.ratio).div S.asymptotic (by norm_num)
  rw [show z^2 * 1/(1/4) = (2*z)^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [chosen S hz,attempts_pos,log_limit.eventually_gt_atTop 0] with n he hp hl
  have hH := (S.schedule n).positive
  rw [Pi.div_apply,he,div_pow,mul_pow (Real.sqrt _),Real.sq_sqrt hp.le]
  field_simp

end Endpoint
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
