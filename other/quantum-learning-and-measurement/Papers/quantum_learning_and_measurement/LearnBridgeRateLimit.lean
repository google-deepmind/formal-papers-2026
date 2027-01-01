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

public import Papers.quantum_learning_and_measurement.LearnBridgeRateConstant
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The logarithmic error has zero right limit
-/

open Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

variable {n k : ℕ} {a T D δ : ℝ}

theorem rate_limit_zero (C : ℝ) (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ => C^n * L x ^ 2 * x^(1/(n : ℝ))) (𝓝[>] 0) (𝓝 0) := by
  let r := 1 / (n : ℝ) / 2
  have hr : 0 < r := by unfold r; positivity
  have ht : Tendsto (fun x : ℝ => x^r) (𝓝[>] 0) (𝓝 0) := by
    have hh := (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).rpow_const (Or.inr hr.le)
    rw [Real.zero_rpow hr.ne'] at hh
    exact tendsto_nhdsWithin_of_tendsto_nhds hh
  have h := (tendsto_const_nhds (x := C^n)).mul
    ((ht.sub (tendsto_log_mul_rpow_nhdsGT_zero hr)).pow 2)
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have he : x^(1/(n : ℝ)) = x^r*x^r := by
    rw [← Real.rpow_add hx', show r+r = 1/(n : ℝ) by unfold r; ring]
  rw [L_eq hx', he]
  ring

theorem rate_force_zero (C : ℝ) (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → r ≤ C^n * L δ^2 * δ^(1/(n : ℝ))) :
    r = 0 := by
  refine le_antisymm (ge_of_tendsto (rate_limit_zero C hn) ?_) hr
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx hx'
  exact h x hx (le_of_lt hx')


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
