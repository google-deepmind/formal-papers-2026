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

public import Papers.quantum_learning_and_measurement.ResetBridgeCosts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Information upper bound uniform over depths and heterogeneous widths
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

open Envelope
variable {m : Menu} {next : Fin m.L → Tree}


namespace Tree
variable {n : ℝ} {t : Tree}


lemma zero_information (t : Tree) (hw : t.energy = 0) : t.info = 0 := by
  induction t with
  | done => rfl
  | node m next ih =>
    obtain ⟨q,hq,he⟩ := (info_max m next).1
    have hh := signal_le next hq
    rw [hw,Real.sqrt_zero] at hh
    rw [he,hh.antisymm (m.signal_nonneg _),zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : m.allowed i
    · rw [ih i (((energy_child next hi).trans_eq hw).antisymm (next i).energy_nonneg),mul_zero]
    · rw [hq.2.2 i hi,zero_mul]

lemma count_log (hn : 2 ≤ n) : 1 ≤ n * Real.log n := by
  have hp : 0 < n := by linarith
  have h := ResetInventory.log_below (by norm_num : (0:ℝ) < 1) hp
  rw [Real.log_one,sub_zero] at h
  rw [mul_comm]
  exact (show 1 ≤ n-1 by linarith).trans ((div_le_iff₀ hp).mp h)

/-- `weights` in information upper bound uniform over depths and heterogeneous widths. -/
def weights (hn : 2 ≤ n) {W r : ℝ} (hw : 0 < W) (hr : 1 ≤ r) : Parameters where
  W := W
  u := W/(n*Real.log n)
  r := r
  positive := div_pos hw (zero_lt_one.trans_le (count_log hn))
  small := div_le_self hw.le (count_log hn)
  scale := hr

lemma weights_cost (hn : 2 ≤ n) {W r : ℝ} (hw : 0 < W) (hr : 1 ≤ r)
    (he : t.energy ≤ W) (hb : t.budget ≤ n) :
    (weights hn hw hr).cost t ≤ (1+1/Real.log n)*W := by
  have hp : 0 < n := by linarith
  change t.energy + W/(n*Real.log n)*t.budget ≤ _
  calc
    _ ≤ W + W/(n*Real.log n)*n := add_le_add he
      (mul_le_mul_of_nonneg_left hb (weights hn hw hr).positive.le)
    _ = _ := by rw [div_mul_eq_div_div,div_right_comm,div_mul_cancel₀ _ hp.ne']; ring

lemma weights_C (hn : 2 ≤ n) {W r : ℝ} (hw : 0 < W) (hr : 1 ≤ r) :
    (weights hn hw hr).C =
      2 + Real.log (n*Real.log n)/4 + if r=1 then 0 else r*(1+Real.log r/4) := by
  unfold Parameters.C coefficient
  simp only [weights,div_div_eq_mul_div, mul_div_cancel_left₀ _ hw.ne']
  by_cases h : r = 1 <;> simp [h]

/-- `varyingFactor` is given by `(1+1/Real.log n)*(2+Real.log (n*Real.log n)/4)`. -/
def varyingFactor (n : ℝ) := (1+1/Real.log n)*(2+Real.log (n*Real.log n)/4)

theorem varying (hn : 2 ≤ n) (hb : t.budget ≤ n) (hw : 0 < t.energy) :
    t.info / t.energy ≤ varyingFactor n := by
  let P := weights hn hw (le_refl (1:ℝ))
  apply (div_le_iff₀ hw).mpr
  refine (P.information t le_rfl).trans ((mul_le_mul_of_nonneg_left
    (weights_cost hn hw (le_refl (1:ℝ)) le_rfl hb) P.cpos).trans_eq ?_)
  rw [show P.C = _ from weights_C hn hw _,ite_eq_left rfl,add_zero,varyingFactor]
  ring

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
