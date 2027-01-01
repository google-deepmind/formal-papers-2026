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

public import Papers.quantum_learning_and_measurement.ReceiverSkyProjectedTwins

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Periodic binary readout and the nearest half-turn
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver Metric

theorem readout_period (M : Readout Bool) (j : Bool) :
    Function.Periodic (fun t => prob M t j) π := by
  intro x
  simp only [prob,intensity,Real.cos_add_pi,Real.sin_add_pi]
  ring

theorem phase_test_bound (M : Readout Bool) (a b : ℝ)
    {h : ℝ} (hh : h ≤ π / 2) (k : ℤ) (hk : |b - a - k * π| ≤ h) :
    (prob M a false + prob M b true)/2 ≤ (1+Real.sin h)/2 := by
  let L : Phase ℝ := ⟨LinearMap.id,fun x => by simp⟩
  let e := b-a-k*π
  have hp : prob M (b-k*π) true = prob M b true := by
    have hi := (readout_period M true).zsmul (-k) b
    simpa only [zsmul_eq_mul,Int.cast_neg,neg_mul,sub_eq_add_neg] using hi
  have hc : (prob M a false + prob M b true)/2 ≤ odds e ⊥ := by
    apply success_bound (anchored (coherent L M) a)
    intro x hx
    rw [Submodule.mem_bot] at hx
    subst x
    change _ ≤ (prob M (a+0) false + prob M (a+(0+e)) true)/2
    rw [add_zero,zero_add,show a+e = b-k*π by unfold e;ring,hp]
  refine hc.trans ?_
  rw [odds,separation,clip,Submodule.bot_coe,infDist_singleton,dist_zero_right,
    Real.norm_eq_abs,min_eq_left (hk.trans hh)]
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ |e| by linarith [Real.pi_pos,abs_nonneg e]) hh hk
  linarith only [hs]

theorem nearest_turn (x : ℝ) : ∃ k : ℤ, |x - k*π| ≤ π/2 := by
  refine ⟨round (x/π),?_⟩
  have hh := abs_sub_round (x/π)
  rw [show x - ↑(round (x/π))*π = (x/π-↑(round (x/π)))*π by
    rw [sub_mul,div_mul_cancel₀ _ Real.pi_ne_zero],abs_mul,abs_of_pos Real.pi_pos]
  linarith only [mul_le_mul_of_nonneg_right hh Real.pi_pos.le]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
