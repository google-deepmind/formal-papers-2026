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

public import Papers.quantum_learning_and_measurement.LearnBridgeCube

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Repetitions and means under finite product laws
-/

open Finset
noncomputable section
namespace QuantumLearning.Calibration

open ProductTest

variable {X : Type*} [Fintype X] {n m : ℕ} {P : Law X} {f : X → ℝ}

/-- `iid` is given by `cube (fun _ => P)`. -/
def iid (P : Law X) (n : ℕ) : Law (Fin n → X) := cube (fun _ => P)

/-- `total` is given by `∑ i, f (w i)`. -/
def total (f : X → ℝ) (w : Fin n → X) := ∑ i, f (w i)

omit [Fintype X] in
theorem total_cons (f : X → ℝ) (x : X) (w : Fin n → X) :
    total f (Fin.cons x w) = f x + total f w := by
  rw [total, Fin.sum_univ_succ]
  simp [total]

theorem total_mean (h : P.avg f = 0) (n : ℕ) : (iid P n).avg (total f) = 0 := by
  induction n with
  | zero => simp [total, Law.avg]
  | succ n ih =>
    rw [iid, cube_cons]
    change P.avg (fun x => (iid P n).avg (fun w => total f (Fin.cons x w))) = 0
    simp_rw [total_cons, Law.add, Law.const, ih, add_zero]
    exact h

theorem total_square (h : P.avg f = 0) (hs : P.avg (fun x => (f x) ^ 2) ≤ 1) (n : ℕ) :
    (iid P n).avg (fun w => total f w ^ 2) ≤ n := by
  induction n with
  | zero => simp [total, Law.avg]
  | succ n ih =>
    rw [iid, cube_cons]
    change P.avg (fun x => (iid P n).avg (fun w => total f (Fin.cons x w) ^ 2)) ≤ _
    simp_rw [total_cons, add_sq, Law.add, Law.left, Law.const, total_mean h, mul_zero]
    simp only [Law.const, Nat.cast_succ]
    linarith

theorem marginal (p : Fin m → Law X) (i : Fin m) (f : X → ℝ) :
    (cube p).avg (fun w => f (w i)) = (p i).avg f := by
  let F := fun j x => (p j).p x * if j = i then f x else 1
  have hx (w : Fin m → X) : (cube p).p w * f (w i) = ∏ j, F j (w j) := by
    simp only [F, cube, prod_mul_distrib]
    simp
  rw [Law.avg]
  simp_rw [hx]
  rw [← Fintype.prod_sum F, prod_eq_single i]
  · simp [F, Law.avg]
  · intro j _ hji
    simp [F, hji, Law.total]
  simp


end QuantumLearning.Calibration
end

end Papers.quantum_learning_and_measurement
