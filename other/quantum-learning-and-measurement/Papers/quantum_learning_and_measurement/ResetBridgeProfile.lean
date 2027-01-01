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

public import Papers.quantum_learning_and_measurement.ResetBridgeExponential
public import Papers.quantum_learning_and_measurement.ResetBridgeInventoryLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform finite form of the nonvanishing contrast bound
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


/-- `level` is given by `4*z^2/(Real.log n - 4*z^2)`. -/
def level (n z : ℝ) := 4*z^2/(Real.log n - 4*z^2)

/-- `tariff` is given by `2 + Real.log (n * Real.log n)/4 + Real.sqrt (Real.log n) * (1 + Real.log
(Real.sqrt (Real.log n))/4)`. -/
def tariff (n : ℝ) :=
  2 + Real.log (n * Real.log n)/4 +
    Real.sqrt (Real.log n) * (1 + Real.log (Real.sqrt (Real.log n))/4)

/-- `allocation` is given by `tariff n * level n z`. -/
def allocation (n z : ℝ) := tariff n * level n z

/-- `cap` is given by `allocation n z / 2 * (1 / Real.log n + 2 / Real.sqrt (Real.log n))`. -/
def cap (n z : ℝ) :=
  allocation n z / 2 * (1 / Real.log n + 2 / Real.sqrt (Real.log n))

/-- `envelope` is given by `Real.sqrt (1 - Real.exp (-(allocation n z * (1 + 1 / Real.log n)) /
(1-cap n z)))`. -/
def envelope (n z : ℝ) :=
  Real.sqrt (1 - Real.exp (-(allocation n z * (1 + 1 / Real.log n)) / (1-cap n z)))

/-- `curve` is given by `Real.sqrt (1 - Real.exp (-(z^2)))`. -/
def curve (z : ℝ) := Real.sqrt (1 - Real.exp (-(z^2)))

lemma level_pos (hz : 0 < z) (hl : 4 * z ^ 2 < Real.log n) : 0 < level n z :=
  div_pos (by positivity) (sub_pos.mpr hl)

lemma level_le (hl : 4 * z ^ 2 < Real.log n)
    (ht : Real.sqrt (Real.log n) * t.value b true prior ≤ 2 * z) : t.energy ≤ level n z := by
  have hp : 0 ≤ Real.log n := (by positivity : 0 ≤ 4*z^2).trans hl.le
  have h := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (t.nonnegative _ _ _)) ht 2
  rw [mul_pow,Real.sq_sqrt hp] at h
  have hw := t.energy_nonneg
  have hh := (mul_le_mul_of_nonneg_left ((rational_energy hw).trans
    (t.declared_bounds b).1) hp).trans h
  rw [← mul_div_assoc] at hh
  refine (le_div_iff₀ (sub_pos.mpr hl)).mpr ?_
  linarith only [(div_le_iff₀ (by positivity : 0 < t.energy+1)).mp hh]

lemma tariff_pos (hn : 2 ≤ n) (hm : 1 ≤ Real.log n) : 0 ≤ tariff n := by
  have h := Real.log_nonneg (count_log hn)
  have h' := Real.log_nonneg (Real.one_le_sqrt.mpr hm)
  unfold tariff
  positivity

lemma tariff_C (hn : 2 ≤ n) (hm : 1 ≤ Real.log n) {W : ℝ} (hw : 0 < W) :
    (weights hn hw (Real.one_le_sqrt.mpr hm)).C ≤ tariff n := by
  rw [weights_C,tariff]
  refine add_le_add le_rfl ?_
  split
  · have h := Real.log_nonneg (Real.one_le_sqrt.mpr hm)
    positivity
  · exact le_rfl

lemma tariff_cap (hn : 2 ≤ n) (hm : 1 ≤ Real.log n) (hl : 0 < level n z) :
    (weights hn hl (Real.one_le_sqrt.mpr hm)).largest n ≤ cap n z := by
  have hp : 0 < n := by linarith
  let P := weights hn hl (Real.one_le_sqrt.mpr hm)
  have he : P.u*n = level n z/Real.log n := by
    change level n z/(n*Real.log n)*n = _
    rw [div_mul_eq_div_div,div_right_comm,div_mul_cancel₀ _ hp.ne']
  change P.C / 2 * _ ≤ _
  rw [he]
  have h : 0 < Real.log n := by linarith
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (tariff_C hn hm hl)
    (show (0:ℝ) ≤ 2 by norm_num)) (add_nonneg (by positivity)
      (div_nonneg (mul_nonneg (by norm_num) P.wpos.le) P.rpos.le))).trans_eq ?_
  change tariff n / 2 * (level n z/Real.log n +
    2*level n z / Real.sqrt (Real.log n)) = _
  unfold cap allocation
  ring

theorem profile_estimate (hn : 2 ≤ n) (hm : 1 ≤ Real.log n) (hz : 0 < z)
    (hl : 4 * z ^ 2 < Real.log n) (hc : cap n z < 1) (hb : t.budget ≤ n)
    (ht : Real.sqrt (Real.log n) * t.value b true prior ≤ 2 * z) (a d : Bool) :
    t.value a d prior ≤ envelope n z := by
  let P := weights hn (level_pos hz hl) (Real.one_le_sqrt.mpr hm)
  have hcap : P.largest n ≤ cap n z := tariff_cap hn hm (level_pos hz hl)
  have hC : P.C ≤ tariff n := tariff_C hn hm (level_pos hz hl)
  have hw : t.energy ≤ P.W := level_le hl ht
  have hcost : P.cost t ≤ (1+1/Real.log n) * level n z := weights_cost hn (level_pos hz hl)
    (Real.one_le_sqrt.mpr hm) hw hb
  have hle := mul_le_mul hC hcost (P.cost_nonneg t) (tariff_pos hn hm)
  have he : P.C * P.cost t ≤ allocation n z * (1+1/Real.log n) :=
    hle.trans_eq (by unfold allocation; ring)
  refine (P.exponential (hcap.trans_lt hc) t hw hb a d).trans (Real.sqrt_le_sqrt
    (sub_le_sub_left (Real.exp_le_exp.mpr ?_) _))
  rw [neg_div,neg_div]
  exact neg_le_neg (div_le_div₀ ((mul_nonneg P.cpos (P.cost_nonneg t)).trans he) he
    (sub_pos.mpr hc) (sub_le_sub_left hcap _))

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
