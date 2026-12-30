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

public import Papers.quantum_learning_and_measurement.LearnBridgeFiniteLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounds for every pointwise power of a contraction kernel

Only the first power uses the frame bound. Each subsequent power
is obtained by inserting one orthonormal basis and using the pointwise
contraction property.
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {X Y E : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Law X} {Q : Law Y} {a u : X → E} {b : Y → E} {r c : ℝ}

/-- `vector` is given by `P.mix (fun x => f x • u x)`. -/
def vector (P : Law X) (u : X → E) (f : X → ℝ) := P.mix (fun x => f x • u x)

/-- `quad` is given by `P.avg (fun x => P.avg (fun y => f x * f y * ⟪u x,u y⟫^k))`. -/
def quad (P : Law X) (u : X → E) (f : X → ℝ) (k : ℕ) :=
  P.avg (fun x => P.avg (fun y => f x * f y * ⟪u x,u y⟫^k))

/-- `FrameBound` is given by `∀ v : E, P.avg (fun x => ⟪u x,v⟫^2) ≤ r * ‖v‖^2`. -/
def FrameBound (P : Law X) (u : X → E) (r : ℝ) :=
  ∀ v : E, P.avg (fun x => ⟪u x,v⟫^2) ≤ r * ‖v‖^2

omit [FiniteDimensional ℝ E] in
theorem vector_inner (P : Law X) (u : X → E) (f : X → ℝ) (v : E) :
    ⟪vector P u f,v⟫ = P.avg (fun x => f x * ⟪u x,v⟫) := by
  rw [vector, P.inner_mix]
  simp only [real_inner_smul_left]

omit [FiniteDimensional ℝ E] in
theorem vector_square (P : Law X) (u : X → E) (f : X → ℝ) :
    quad P u f 1 = ‖vector P u f‖^2 := by
  rw [vector, P.norm_mix, quad]
  simp only [real_inner_smul_left, real_inner_smul_right, pow_one, mul_assoc]
  exact P.avg_congr fun x => P.avg_congr fun y => mul_left_comm _ _ _

omit [FiniteDimensional ℝ E] in
theorem vector_le (hr : 0 < r) (hu : FrameBound P u r) (f : X → ℝ) :
    ‖vector P u f‖^2 ≤ r * P.avg (fun x => f x^2) := by
  let v := vector P u f
  have he : ‖v‖^2 = P.avg (fun x => f x * ⟪u x,v⟫) := by
    rw [← real_inner_self_eq_norm_sq]
    exact vector_inner _ _ _ _
  have h : 2*r * ‖v‖^2 ≤ r^2 * P.avg (fun x => f x^2) +
      P.avg (fun x => ⟪u x,v⟫^2) := by
    rw [he, ← P.left, ← P.left, ← P.add]
    apply P.mono
    intro x
    nlinarith only [sq_nonneg (r*f x-⟪u x,v⟫)]
  apply le_of_mul_le_mul_left _ hr
  change r * ‖v‖^2 ≤ _
  linarith only [h, hu v]

omit [FiniteDimensional ℝ E] in
theorem quad_succ {I : Type*} [Fintype I] (e : OrthonormalBasis I ℝ E)
    (P : Law X) (u : X → E) (f : X → ℝ) (k : ℕ) :
    quad P u f (k+1) = ∑ i, quad P u (fun x => f x * ⟪u x,e i⟫) k := by
  unfold quad
  rw [← P.sum_avg]
  apply P.avg_congr
  intro x
  rw [← P.sum_avg]
  apply P.avg_congr
  intro y
  calc
    _ = (f x * f y * ⟪u x,u y⟫^k) * (∑ i, ⟪u x,e i⟫ * ⟪e i,u y⟫) := by
      rw [e.sum_inner_mul_inner, pow_succ]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ => by rw [real_inner_comm (u y) (e i)]; ring

theorem powers (hr : 0 < r) (hu : FrameBound P u r) (h : ∀ x, ‖u x‖ ≤ 1)
    (k : ℕ) (f : X → ℝ) :
    0 ≤ quad P u f (k+1) ∧ quad P u f (k+1) ≤ r * P.avg (fun x => f x^2) := by
  induction k generalizing f with
  | zero =>
    rw [vector_square]
    exact ⟨sq_nonneg _, vector_le hr hu _⟩
  | succ k ih =>
    let e := stdOrthonormalBasis ℝ E
    rw [quad_succ e]
    refine ⟨sum_nonneg (fun i _ => (ih _).1), ?_⟩
    refine (sum_le_sum (fun i _ => (ih (fun x => f x * ⟪u x,e i⟫)).2)).trans ?_
    rw [← Finset.mul_sum, ← P.sum_avg]
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply P.mono
    intro x
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, e.sum_sq_inner_left]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (h x))


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
