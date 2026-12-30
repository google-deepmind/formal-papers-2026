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

public import Papers.quantum_learning_and_measurement.LearnBridgeSampleBlocks

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact fourth centered moment of any finite iid sum
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Samples
open Calibration ProductTest
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k m : ℕ}

/-- `moment` is given by `L.avg fun x => f x ^ n`. -/
def moment (L : Law X) (f : X → ℝ) (n : ℕ) := L.avg fun x => f x ^ n

theorem moment_nonneg (L : Law X) (f : X → ℝ) {n : ℕ} (hn : Even n) :
    0 ≤ moment L f n :=
  L.nonneg (fun x => hn.pow_nonneg (f x))

theorem moment_two (h : L.avg f = 0) (k : ℕ) :
    moment (iid L k) (total f) 2 = k * moment L f 2 := by
  unfold moment
  induction k with
  | zero => simp [total,Law.avg]
  | succ k ih =>
    rw [iid,cube_cons]
    change L.avg (fun x => (iid L k).avg (fun w => total f (Fin.cons x w) ^ 2)) = _
    simp_rw [total_cons,add_sq,Law.add,Law.left,Law.const,total_mean h,mul_zero]
    rw [Law.const,ih,Nat.cast_succ]
    ring

theorem expand4 (x y : ℝ) : (x+y)^4 =
    x^4 + 4 * (x^3 * y) + 6 * (x^2 * y^2) + 4 * (x * y^3) + y^4 := by ring

theorem moment_add4 {Z : Type} [Fintype Z] {N : Law Z} {g : Z → ℝ}
    (h : L.avg f = 0) (hg : N.avg g = 0) :
    L.avg (fun x => N.avg (fun y => (f x + g y)^4)) =
      moment L f 4 + 6 * (moment L f 2 * moment N g 2) + moment N g 4 := by
  simp only [expand4,Law.add,Law.left,Law.const,hg,mul_zero,add_zero,Law.right,h,zero_mul,moment]

theorem moment_four (h : L.avg f = 0) (k : ℕ) :
    moment (iid L k) (total f) 4 =
      k * moment L f 4 + 3 * k * ((k:ℝ) - 1) * (moment L f 2)^2 := by
  induction k with
  | zero => simp [moment,total,Law.avg]
  | succ k ih =>
    rw [moment,iid,cube_cons]
    change L.avg (fun x => (iid L k).avg (fun w => total f (Fin.cons x w) ^ 4)) = _
    simp_rw [total_cons]
    rw [moment_add4 h (total_mean h k),moment_two h,ih,Nat.cast_succ]
    ring


end Samples
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
