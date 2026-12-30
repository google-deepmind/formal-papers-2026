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

public import Papers.quantum_learning_and_measurement.PhaseMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact finite-memory recurrence
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory



/-- A quarter of the maximum Fisher trace for p signals.
In the memory model k is the smaller of p and d-1. -/
def f (p k : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => f p k j + p + 2 * Real.sqrt (k * f p k j)

variable {p k j : ℕ}

@[simp] theorem f_zero (p k : ℕ) : f p k 0 = 0 := rfl

theorem f_succ (p k j : ℕ) : f p k (j+1) =
    f p k j + p + 2*Real.sqrt (k * f p k j) := rfl

@[simp] theorem f_one (p k : ℕ) : f p k 1 = p := by simp [f_succ]

theorem f_nonneg (p k j : ℕ) : 0 ≤ f p k j := by
  induction j with
  | zero => simp
  | succ j ih => rw [f_succ]; positivity

theorem f_mono {p' k' j' : ℕ} (hp : p ≤ p') (hk : k ≤ k') (hj : j ≤ j') :
    f p k j ≤ f p' k' j' := by
  induction j generalizing j' with
  | zero => exact f_nonneg _ _ _
  | succ j ih =>
    cases j' with
    | zero => omega
    | succ j' =>
      have hh := ih (Nat.succ_le_succ_iff.mp hj)
      have hn := f_nonneg p k j
      have hn' := f_nonneg p' k' j'
      rw [f_succ,f_succ]
      gcongr

theorem f_mono_time (p k : ℕ) : Monotone (f p k) :=
  fun _ _ hj => f_mono le_rfl le_rfl hj

theorem jf_linear (p k j : ℕ) : (j:ℝ)*p ≤ f p k j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [f_succ,Nat.cast_succ]
    linarith only [ih,Real.sqrt_nonneg ((k:ℝ)*f p k j)]

theorem f_pos {p j : ℕ} (hp : 0 < p) (hj : 0 < j) (k : ℕ) :
    0 < f p k j := lt_of_lt_of_le (by positivity) (jf_linear p k j)

theorem f_classical (p j : ℕ) : f p 0 j = (j:ℝ)*p := by
  induction j with
  | zero => simp
  | succ j ih => simp [f_succ,ih,add_mul]

theorem f_full (p j : ℕ) : f p p j = p*(j:ℝ)^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [f_succ,ih,Nat.cast_succ,show (p:ℝ)*(p*(j:ℝ)^2)=((p:ℝ)*j)^2 by ring,
       Real.sqrt_sq (by positivity)]
    ring

theorem f_lower (h : k ≤ p) (j : ℕ) : k*(j:ℝ)^2 ≤ f p k j :=
  (f_full k j).symm.le.trans (f_mono h le_rfl le_rfl)

theorem f_upper (h : k ≤ p) (j : ℕ) : f p k j ≤ p*(j:ℝ)^2 :=
  (f_mono le_rfl h le_rfl).trans (f_full p j).le

end Phase.VectorMemory


end

end Papers.quantum_learning_and_measurement
