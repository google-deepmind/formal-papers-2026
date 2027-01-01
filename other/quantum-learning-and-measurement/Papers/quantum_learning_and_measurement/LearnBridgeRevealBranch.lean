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

public import Papers.quantum_learning_and_measurement.LearnBridgeNoisyEntropy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The marked detector, with an explicit uninformative branch
-/

open Finset MeasureTheory Filter
open scoped ENNReal Topology Real NNReal
noncomputable section
namespace QuantumLearning.Stationary
open ProductTest
namespace BinaryDevice
open Info

variable {X : Type} [Fintype X] (B : BinaryDevice) (P Q : Law Bool)

open scoped Classical in
/-- `marked` in the marked detector, with an explicit uninformative branch. -/
def marked : Law (Bool × Bool) where
  p t := if t.1 then B.κ * P.p t.2 else B.background t.2
  pos t := by
    split
    · exact mul_nonneg B.contrast.le (P.pos _)
    · exact B.background_nonneg _
  total := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Bool.false_eq_true,↓reduceIte,← mul_sum,P.total]
    simp [background]
    ring

open scoped Classical in
theorem hidden (y : Bool) :
    (B.noisy P).p y = (B.marked P).p (false,y) + (B.marked P).p (true,y) := rfl

open scoped Classical in
theorem live (f : Bool → ℝ) :
    (∑ y, (B.marked P).p (true,y) * f y) = B.κ * P.avg f := by
  simp only [marked,↓reduceIte,Law.avg,mul_assoc,mul_sum]

open scoped Classical in
theorem silent (hk : B.κ < 1) :
    ∃ R : Law Bool, R.p true = B.b / (1-B.κ) ∧
      ∀ y, (B.marked P).p (false,y) = (1-B.κ)*R.p y := by
  have h := sub_pos.mpr hk
  let R : Law Bool :=
    { p := fun y => B.background y / (1-B.κ)
      pos := fun y => div_nonneg (B.background_nonneg y) h.le
      total := by
        rw [← sum_div]
        have he : ∑ y, B.background y = 1-B.κ := by simp [background]; ring
        rw [he,div_self h.ne'] }
  exact ⟨R,rfl,fun y => (mul_div_cancel₀ (B.background y) h.ne').symm⟩

open scoped Classical in
theorem perfect (hk : B.κ = 1) (y : Bool) :
    (B.marked P).p (false,y) = 0 ∧ (B.marked P).p (true,y) = P.p y := by
  have h : B.b = 0 := by linarith [B.lower,B.upper]
  cases y <;> simp [marked,background,h,hk]

open scoped Classical in
theorem marked_hellinger :
    (B.marked P).distance (B.marked Q) = B.κ * P.distance Q := by
  rw [Law.distance,Law.distance,Fintype.sum_prod_type,Fintype.sum_bool,mul_sum]
  simp only [marked,Bool.false_eq_true,↓reduceIte,sub_self,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sum_const_zero,add_zero]
  refine sum_congr rfl fun y _ => ?_
  rw [Real.sqrt_mul B.contrast.le,Real.sqrt_mul B.contrast.le,← mul_sub,mul_pow,
    Real.sq_sqrt B.contrast.le]


end BinaryDevice
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
