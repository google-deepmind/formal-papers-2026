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

public import Papers.quantum_learning_and_measurement.LearnBridgeEscapeCalibration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent finite blocks and conditional sample counts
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

/-- `joint` in independent finite blocks and conditional sample counts. -/
def joint (P : Law I) (Q : ∀ i, Law (Y i)) : Law (Σ i, Y i) where
  p w := P.p w.1 * (Q w.1).p w.2
  pos w := mul_nonneg (P.pos _) ((Q _).pos _)
  total := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ P.total
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← mul_sum,(Q i).total,mul_one]

theorem joint_avg (P : Law I) (Q : ∀ i, Law (Y i)) (F : (Σ i, Y i) → ℝ) :
    (joint P Q).avg F = P.avg fun i => (Q i).avg fun y => F ⟨i,y⟩ := by
  simp only [Law.avg,joint,Fintype.sum_sigma,mul_sum,mul_assoc]

section
variable [DecidableEq I] (Q : ∀ i, Law (Y i))

/-- `independent` in independent finite blocks and conditional sample counts. -/
def independent : Law (∀ i, Y i) where
  p w := ∏ i, (Q i).p (w i)
  pos w := prod_nonneg fun i _ => (Q i).pos (w i)
  total := by
    rw [← Fintype.prod_sum (fun i => (Q i).p)]
    simp [Law.total]

theorem independent_mul (f : ∀ i, Y i → ℝ) :
    (independent Q).avg (fun w => ∏ i, f i (w i)) = ∏ i, (Q i).avg (f i) := by
  simp only [Law.avg,independent]
  rw [Fintype.prod_sum (fun i y => (Q i).p y * f i y)]
  simp only [prod_mul_distrib]

theorem independent_one (i : I) (f : Y i → ℝ) :
    (independent Q).avg (fun w => f (w i)) = (Q i).avg f := by
  let g (j : I) : Y j → ℝ := if e : i = j then e ▸ f else fun _ => 1
  have h (w : ∀ i, Y i) : ∏ j, g j (w j) = f (w i) := by
    rw [prod_eq_single i]
    · simp [g]
    · exact fun j _ hj => by simp [g,Ne.symm hj]
    simp
  simp_rw [← h,independent_mul]
  rw [prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simp [g,Ne.symm hj,Law.const]
  simp

theorem independent_sum (f : ∀ i, Y i → ℝ) :
    (independent Q).avg (fun w => ∑ i, f i (w i)) = ∑ i, (Q i).avg (f i) := by
  rw [Law.sum_avg]
  exact sum_congr rfl fun i _ => independent_one Q i (f i)

end


end Samples
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
