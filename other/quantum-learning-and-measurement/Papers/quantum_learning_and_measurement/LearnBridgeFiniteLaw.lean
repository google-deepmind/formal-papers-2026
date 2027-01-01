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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite product integration with arbitrary point probabilities
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

/-- A probability mass function on a finite type. -/
structure Law (X : Type*) [Fintype X] where
  /-- Mass assigned to an individual point. -/
  p : X → ℝ
  /-- `Law.pos` has type `∀ x, 0 ≤ p x`. -/
  pos : ∀ x, 0 ≤ p x
  /-- `Law.total` has type `∑ x, p x = 1`. -/
  total : ∑ x, p x = 1

variable {X Y E : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Law
variable (P : Law X) (Q : Law Y)

/-- Expectation of a real-valued function. -/
def avg (f : X → ℝ) := ∑ x, P.p x * f x

/-- Weighted sum of the vectors using the given finite law. -/
def mix (f : X → E) := ∑ x, P.p x • f x

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : P.avg f ≤ P.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.pos x)

theorem avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : P.avg f = P.avg g :=
  congrArg _ (funext h)

theorem const (c : ℝ) : P.avg (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, P.total, one_mul]

theorem nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.avg f :=
  sum_nonneg fun x _ => mul_nonneg (P.pos x) (h x)

theorem upper {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : P.avg f ≤ c :=
  (P.mono h).trans_eq (P.const c)

theorem lower {f : X → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ P.avg f :=
  (P.const c).symm.le.trans (P.mono h)

theorem add (f g : X → ℝ) : P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : X → ℝ) : P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem left (c : ℝ) (f : X → ℝ) :
    P.avg (fun x => c * f x) = c * P.avg f := by
  unfold avg
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem right (f : X → ℝ) (c : ℝ) :
    P.avg (fun x => f x * c) = P.avg f * c := by
  simp only [avg, ← mul_assoc, Finset.sum_mul]

theorem comm (f : X → Y → ℝ) :
    P.avg (fun x => Q.avg (f x)) = Q.avg (fun y => P.avg (fun x => f x y)) := by
  simp only [avg, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum_avg {I : Type*} (S : Finset I) (f : X → I → ℝ) :
    P.avg (fun x => ∑ j ∈ S, f x j) = ∑ j ∈ S, P.avg (fun x => f x j) := by
  simp only [avg, Finset.mul_sum, sum_comm (s := univ) (t := S)]

theorem avg_square (f : X → ℝ) : P.avg f ^ 2 ≤ P.avg (fun x => f x ^ 2) := by
  have h := P.nonneg (f := fun x => f x ^ 2 - (2 * P.avg f) * f x + (P.avg f)^2)
    (fun x => by nlinarith only [sq_nonneg (f x - P.avg f)])
  rw [P.add, P.sub, P.left, P.const] at h
  linarith

theorem inner_mix (f : X → E) (v : E) :
    ⟪P.mix f,v⟫ = P.avg (fun x => ⟪f x,v⟫) := by
  simp only [mix, sum_inner, real_inner_smul_left, avg]

theorem mix_inner (v : E) (f : X → E) :
    ⟪v,P.mix f⟫ = P.avg (fun x => ⟪v,f x⟫) := by
  simp only [mix, inner_sum, real_inner_smul_right, avg]

theorem norm_mix (f : X → E) : ‖P.mix f‖ ^ 2 =
    P.avg (fun x => P.avg (fun y => ⟪f x,f y⟫)) := by
  rw [← real_inner_self_eq_norm_sq, P.inner_mix]
  simp_rw [P.mix_inner]

theorem mix_bound (f : X → E) : ‖P.mix f‖ ≤ P.avg (fun x => ‖f x‖) := by
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun x _ => by rw [norm_smul, Real.norm_of_nonneg (P.pos x)]

theorem avg_abs (f : X → ℝ) : |P.avg f| ≤ P.avg (fun x => |f x|) := by
  unfold avg
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (P.pos x)]

end Law


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
