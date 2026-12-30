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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseBoundary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two regimes of the finite-deadline information
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


/-- `fullRate` is given by `(m:ℝ)*v^2*(1-loss v)^(m-1)`. -/
def fullRate (m : ℕ) (v : ℝ) :=
  (m:ℝ)*v^2*(1-loss v)^(m-1)

/-- `dampedRate` is given by `v^2/loss v * (1-1/(m:ℝ))^(m-1)`. -/
def dampedRate (m : ℕ) (v : ℝ) :=
  v^2/loss v * (1-1/(m:ℝ))^(m-1)

/-- `rate` is given by `if (m:ℝ)*loss v ≤ 1 then fullRate m v else dampedRate m v`. -/
def rate (m : ℕ) (v : ℝ) :=
  if (m:ℝ)*loss v ≤ 1 then fullRate m v else dampedRate m v

/-- `I` is given by `(m:ℝ) * rate m v`. -/
def I (m : ℕ) (v : ℝ) := (m:ℝ) * rate m v

theorem idle (v : ℝ) : I 0 v = 0 := by simp [I]

theorem full_reward (m : ℕ) (v : ℝ) :
    reward m v v = (m:ℝ) * fullRate m v := by
  rw [reward,fullRate,loss,sub_sub_cancel,mul_pow,mul_pow,pow_right_comm]
  ring

theorem full (h : (m : ℝ) * loss v ≤ 1) : I m v = reward m v v := by
  rw [I,rate,ite_eq_left h,full_reward]

theorem use_iff (hm : 0 < m) : (m:ℝ)*loss v ≤ 1 ↔ loss v ≤ 1/(m:ℝ) := by
  rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)),mul_comm]

theorem of_valid (hv : Valid v) (hm : 0 < m) : I m v = formula m v := by
  have hp := loss_pos hv
  have hn : 0 < (m:ℝ) := by positivity
  rw [I,rate,formula,useLoss]
  split
  · rename_i h
    rw [min_eq_left ((use_iff hm).mp h),fullRate,div_mul_cancel₀ _ hp.ne']
    ring
  · rename_i h
    rw [min_eq_right (le_of_not_ge (fun he => h ((use_iff hm).mpr he))),dampedRate]
    field_simp

theorem at_zero (m : ℕ) : I m 0 = 0 := by
  simp [I,rate,fullRate,dampedRate]

theorem at_one (m : ℕ) : I m 1 = (m:ℝ)^2 := by
  simp [I,rate,fullRate,loss,sq]

theorem full_design (hv : Valid v) (hm : 0 < m)
    (h : (m : ℝ) * loss v ≤ 1) : kept m v = v ∧ slopeSize m v = v := by
  have hb := strength_one hv hm (min_eq_left ((use_iff hm).mp h))
  rw [slopeSize,kept,hb,retained_one hv,one_mul]
  exact ⟨rfl,rfl⟩

theorem below (hv : Valid v) (hm : 0 < m)
    (h : 1 ≤ (m : ℝ) * loss v) :
    I m v = (m:ℝ)*dampedRate m v := by
  have hn : 0 < (m:ℝ) := by positivity
  have hp := loss_pos hv
  have hh : 1/(m:ℝ) ≤ loss v := (div_le_iff₀ hn).mpr (by rwa [mul_comm])
  rw [of_valid hv hm,formula,useLoss,min_eq_right hh,dampedRate]
  field_simp

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
