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

public import Papers.quantum_learning_and_measurement.ResetBridgeProfile

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Limits of the two uniform comparison factors
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

open Envelope
variable {m : Menu} {next : Fin m.L → Tree}


open Filter Topology ResetInventory.Geometric

namespace Tree

variable {n z : ℝ} {t : Tree} {a b d : Bool}


lemma log_reciprocal (x : ℝ) :
    Tendsto (fun m : ℕ => x/Real.log m) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop log_unbounded

lemma sqrt_log_unbounded :
    Tendsto (fun m : ℕ => Real.sqrt (Real.log m)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp log_unbounded

lemma root_reciprocal (x : ℝ) :
    Tendsto (fun m : ℕ => x/Real.sqrt (Real.log m)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop sqrt_log_unbounded

lemma base_limit :
    Tendsto (fun m : ℕ => (2+Real.log (m*Real.log m)/4)/Real.log m)
      atTop (𝓝 (1/4)) := by
  have h := (log_reciprocal 2).add (((tendsto_const_nhds (x := (1:ℝ))).add
    log_log_ratio).div_const 4)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [log_unbounded.eventually_gt_atTop 0,eventually_gt_atTop 0] with m hm hm'
  simp only [Real.log_mul (by positivity : (m:ℝ) ≠ 0) hm.ne']
  field_simp

lemma root_limit :
    Tendsto (fun m : ℕ => Real.sqrt (Real.log m) *
      (1+Real.log (Real.sqrt (Real.log m))/4)/Real.log m) atTop (𝓝 0) := by
  have hh : Tendsto (fun m : ℕ => Real.log (Real.sqrt (Real.log m)) /
      Real.sqrt (Real.log m)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp sqrt_log_unbounded
  have h := (root_reciprocal 1).add (hh.div_const 4)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [log_unbounded.eventually_gt_atTop 0] with m hm
  have hp := Real.sqrt_pos.mpr hm
  field_simp
  nlinarith only [Real.sq_sqrt hm.le,
    congrArg (· * Real.log (Real.sqrt (Real.log m))) (Real.sq_sqrt hm.le)]

theorem tariff_limit :
    Tendsto (fun m : ℕ => tariff m / Real.log m) atTop (𝓝 (1/4)) := by
  simpa only [tariff,add_div,add_zero] using base_limit.add root_limit

theorem varying_limit :
    Tendsto (fun m : ℕ => (1 + varyingFactor m) / Real.log m) atTop (𝓝 (1/4)) := by
  have h := (log_reciprocal 1).add (((tendsto_const_nhds (x := (1:ℝ))).add
    (log_reciprocal 1)).mul base_limit)
  simpa only [varyingFactor,add_div,mul_div_assoc,add_zero,zero_add,one_mul] using h

theorem ratio_bound_limit :
    Tendsto (fun m : ℕ => Real.sqrt ((1+varyingFactor m)/Real.log m)) atTop (𝓝 (1/2)) := by
  simpa only [show Real.sqrt ((1:ℝ)/4) = 1/2 by norm_num [Real.sqrt_div]]
    using varying_limit.sqrt

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
