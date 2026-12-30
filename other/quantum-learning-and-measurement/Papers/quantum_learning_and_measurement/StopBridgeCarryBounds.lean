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

public import Papers.quantum_learning_and_measurement.StopBridgeAmplitude

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}

namespace Carry
variable {i j : ℕ}


theorem a_small (h : Stage m s) (hx : |x| ≤ radius m) (hi : i ≤ s.R)
    (ha : |A s x i - 1| ≤ drift m s x * s.grid.b i) : |A s x i| ≤ 2 := by
  have ha' := ha.trans ((drift_reached h hi x).trans (perturb_small h hx))
  calc
    |A s x i| = |(A s x i - 1) + 1| := by rw [sub_add_cancel]
    _ ≤ |A s x i - 1| + |(1:ℝ)| := abs_add_le _ _
    _ ≤ 2 := by rw [abs_one]; linarith

theorem pair_bound (h : Stage m s) (hx : |x| ≤ radius m) (hi : i ≤ s.R) :
    |A s x i - 1| ≤ drift m s x * s.grid.b i ∧ |Y s x i| ≤ 2 * |x| * R s i := by
  induction i with
  | zero => simp [A_start,Y_start,s.grid.origin,R_zero]
  | succ i ih =>
    obtain ⟨ha,hy⟩ := ih (Nat.le_of_succ_le hi)
    have hu := a_small h hx (Nat.le_of_succ_le hi) ha
    constructor
    · rw [← width_sum,mul_add]
      exact (a_step h hi hu (hy.trans (mul_le_mul_of_nonneg_left
        (R_bound (Nat.le_of_succ_le hi)) (by positivity)))).trans
          (add_le_add ha (le_refl _))
    rw [R_succ,mul_add]
    exact (y_step hi hu).trans (add_le_add hy (le_refl _))

theorem A_bound (h : Stage m s) (hx : |x| ≤ radius m) (hi : i ≤ s.R) :
    |A s x i| ≤ 2 := a_small h hx hi (pair_bound h hx hi).1

theorem A_close (h : Stage m s) (hx : |x| ≤ radius m) (hi : i ≤ s.R) :
    |A s x i - 1| ≤ 6 * perturb m s x :=
  (pair_bound h hx hi).1.trans (drift_reached h hi x)

theorem Y_bound (h : Stage m s) (hx : |x| ≤ radius m) (hi : i ≤ s.R) :
    |Y s x i| ≤ 2 * |x| * s.H :=
  (pair_bound h hx hi).2.trans (mul_le_mul_of_nonneg_left (R_bound hi) (by positivity))

theorem A_sq_close (h : Stage m s) (hx : |x| ≤ radius m) (hi : i ≤ s.R) :
    |A s x i ^ 2 - 1| ≤ 18 * perturb m s x := by
  have ha := A_bound h hx hi
  have hu := (abs_add_le (A s x i) 1).trans (by rw [abs_one]; linarith : |A s x i| + |1| ≤ 3)
  rw [show A s x i ^ 2 - 1 = (A s x i - 1) * (A s x i + 1) by ring,abs_mul]
  have hp := perturb_nonneg m s x
  exact (mul_le_mul (A_close h hx hi) hu (abs_nonneg _) (by positivity)).trans_eq (by ring)

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
