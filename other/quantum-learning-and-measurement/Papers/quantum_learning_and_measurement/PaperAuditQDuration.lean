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

public import Papers.quantum_learning_and_measurement.ResetBridgePerformance
public import Papers.quantum_learning_and_measurement.StopBridgeCapLimit
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Limiting contrast under an exact duration constraint

Use the extended real limsup for the scaled declared contrast. This allows
an arbitrary sequence of experiments before the bound on its limsup is imposed.
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.GatePair
open Real

theorem Setup.scaled_limsup (S : ℕ → Setup) (r q a b : Bool) {z : ℝ} (hz : 0 ≤ z)
    (hb : ∀ᶠ m in atTop, Tree.exactCalls m (S m).tree)
    (h : limsup (fun m : ℕ => (↑(√(log m)*(S m).performance q b true) : EReal))
      atTop ≤ ↑(2*z)) :
    limsup (fun m : ℕ => (↑((S m).performance r a false) : EReal)) atTop ≤
      ↑(Tree.curve z) := by
  rw [limsup_le_iff]
  intro w hw
  obtain ⟨v,hv,hvw⟩ := EReal.lt_iff_exists_real_btwn.mp hw
  have hu : ∀ y : ℝ, 2*z < y → ∀ᶠ m : ℕ in atTop,
      √(log m)*(S m).performance q b true < y := by
    intro y hy
    exact (eventually_lt_of_limsup_lt
      (h.trans_lt (EReal.coe_lt_coe_iff.mpr hy))).mono fun _ hm =>
        EReal.coe_lt_coe_iff.mp hm
  exact (Setup.profile S r q a b hz hb hu v (EReal.coe_lt_coe_iff.mp hv)).mono fun _ hm =>
    (EReal.coe_lt_coe_iff.mpr hm).trans hvw

theorem Setup.both_limits (z : ℝ) (hz : 0 ≤ z) (r q a b : Bool) :
    limsup (fun m : ℕ => (↑(√(log m)*(Setup.repeated z m).performance q b true) :
      EReal)) atTop = ↑(2*z) ∧
    limsup (fun m : ℕ => (↑((Setup.repeated z m).performance r a false) :
      EReal)) atTop = ↑(Tree.curve z) := by
  obtain ⟨hd,hs⟩ := Setup.simultaneous hz r q a b
  exact ⟨(EReal.tendsto_coe.mpr hd).limsup_eq,(EReal.tendsto_coe.mpr hs).limsup_eq⟩

theorem Tree.unit_contrast :
    79506009/100000000 < Tree.curve 1 ∧ Tree.curve 1 < 79506010/100000000 := by
  have hp := Real.exp_pos 1
  rw [Tree.curve,one_pow,Real.exp_neg]
  have h₁ : 0 ≤ 1 - (Real.exp 1)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (Real.one_le_exp (by norm_num)))
  rw [Real.lt_sqrt (by norm_num),Real.sqrt_lt h₁ (by norm_num),← one_div]
  constructor
  · have h₂ := (div_lt_iff₀ hp).mpr (show (1:ℝ) <
        (1 - (79506009/100000000)^2) * Real.exp 1 by linarith only [Real.exp_one_gt_d9])
    linarith only [h₂]
  · have h₂ := (lt_div_iff₀ hp).mpr (show (1 - (79506010/100000000)^2) *
        Real.exp 1 < 1 by linarith only [Real.exp_one_lt_d9])
    linarith only [h₂]

theorem Tree.unit_success :
    8975/10000 < (1 + Tree.curve 1)/2 ∧ (1 + Tree.curve 1)/2 < 8985/10000 := by
  constructor <;> linarith [Tree.unit_contrast.1,Tree.unit_contrast.2]

/-- For all sufficiently large budgets the optimum with a stopping rule,
using only classical storage between blocks, rounds to the quoted figures. -/
theorem Setup.repeated_unit :
    ∀ᶠ m in atTop, let S := Setup.repeated 1 m
      Tree.exactCalls m S.tree ∧ ∃ v, S.qubits false false Tree.prior v ∧
        (∀ w, S.general false false Tree.prior w → w ≤ v) ∧
        7945/10000 < v ∧ v < 7955/10000 ∧
        8975/10000 < (1+v)/2 ∧ (1+v)/2 < 8985/10000 := by
  have ht := (Setup.simultaneous (show (0:ℝ) ≤ 1 by norm_num) true false false true).2
  have h₁ : 795/1000 < Tree.curve 1 := by linarith [Tree.unit_contrast.1]
  have h₂ : Tree.curve 1 < 7955/10000 := by linarith [Tree.unit_contrast.2]
  filter_upwards [Setup.repeated_exact 1, ht.eventually (lt_mem_nhds h₁),
    ht.eventually (gt_mem_nhds h₂)] with m he hl hu
  rw [Setup.performance_eq] at hl hu
  have ho := (Setup.repeated 1 m).optimal false false Tree.prior
  exact ⟨he,_,ho.2.1,fun _ hw => ho.1.2 hw,by linarith,hu,by linarith,by linarith⟩


end QuantumLearning.GatePair

namespace QuantumLearning.StopBridge.Prices.CoherenceLimit

theorem rounded_gain :
    11035/10000 < sSup gains ∧ sSup gains < 11045/10000 := by
  have hn : gains.Nonempty := ⟨_,ratio_member (by decide : 0 < 1) (by decide : 0 < 1)⟩
  have he : sSup gains = (3 + √2) / 4 :=
    le_antisymm (csSup_le hn (fun _ hx => cap_supremum.1 hx))
      (cap_supremum.2 (fun _ hx => le_csSup ⟨_,cap_supremum.1⟩ hx))
  rw [he]
  have h : (1414:ℝ)/1000 < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have k : √2 < (1415:ℝ)/1000 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

end QuantumLearning.StopBridge.Prices.CoherenceLimit
end

end Papers.quantum_learning_and_measurement
