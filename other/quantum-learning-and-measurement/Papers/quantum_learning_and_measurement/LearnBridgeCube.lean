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

public import Papers.quantum_learning_and_measurement.LearnBridgeSchurPower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent finite laws and scalar product tests
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)] {P : ∀ i, Law (X i)}
  {c : ℝ}

/-- `cube` in independent finite laws and scalar product tests. -/
def cube (P : ∀ i, Law (X i)) : Law ((i : Fin n) → X i) where
  p x := ∏ i, (P i).p (x i)
  pos x := prod_nonneg fun i _ => (P i).pos _
  total := by
    rw [← Fintype.prod_sum (fun i => (P i).p)]
    simp [Law.total]

/-- `test` is given by `∏ i, g i (x i)`. -/
def test (g : (i : Fin n) → X i → ℝ) (x : (i : Fin n) → X i) :=
  ∏ i, g i (x i)

/-- `Tested` is given by `∀ g : (i : Fin n) → X i → ℝ, (∀ i x, |g i x| ≤ 1) → (cube P).avg (fun x
=> F x * test g x) ≤ c`. -/
def Tested (P : ∀ i, Law (X i)) (F : ((i : Fin n) → X i) → ℝ) (c : ℝ) :=
  ∀ g : (i : Fin n) → X i → ℝ, (∀ i x, |g i x| ≤ 1) →
    (cube P).avg (fun x => F x * test g x) ≤ c

theorem Tested.smul {F : ((i : Fin n) → X i) → ℝ} (h : Tested P F c)
    {α : ℝ} (hα : 0 ≤ α) : Tested P (fun x => α * F x) (α * c) := by
  intro g hg
  simp_rw [mul_assoc, Law.left]
  exact mul_le_mul_of_nonneg_left (h g hg) hα

omit [∀ i, Fintype (X i)] in
theorem test_abs {g : ∀ i, X i → ℝ} (h : ∀ i x, |g i x| ≤ 1) (x : ∀ i, X i) :
    |test g x| ≤ 1 := by
  rw [test, Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => h i _)

section
variable {Y : Fin (n + 1) → Type*} [∀ i, Fintype (Y i)] {Q : ∀ i, Law (Y i)}

theorem cube_cons (Q : ∀ i, Law (Y i)) (F : (∀ i, Y i) → ℝ) :
    (cube Q).avg F =
      (Q 0).avg (fun x => (cube (fun i : Fin n => Q i.succ)).avg (fun y =>
        F (Fin.cons x y))) := by
  simp only [Law.avg, cube]
  rw [← (Fin.consEquiv Y).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Fin.prod_univ_succ, mul_assoc]
  simp [Fin.consEquiv]

omit [∀ i, Fintype (Y i)] in
theorem test_cons (f : Y 0 → ℝ) (g : ∀ i : Fin n, Y i.succ → ℝ)
    (x : Y 0) (y : ∀ i : Fin n, Y i.succ) :
    test (X := Y) (Fin.cons f g) (Fin.cons x y) = f x * test g y := by
  rw [test, Fin.prod_univ_succ]
  simp [test]

theorem Tested.cons {F : (∀ i, Y i) → ℝ} (h : Tested Q F c)
    {f : Y 0 → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {g : ∀ i : Fin n, Y i.succ → ℝ} (hg : ∀ i x, |g i x| ≤ 1) :
    (Q 0).avg (fun x => (cube (fun i : Fin n => Q i.succ)).avg (fun y =>
      F (Fin.cons x y) * (f x * test g y))) ≤ c := by
  have hh := h (Fin.cons f g) (by
    intro i
    cases i using Fin.cases with
    | zero => exact hf
    | succ i => simpa only [Fin.cons_succ] using hg i)
  rw [cube_cons] at hh
  simp_rw [test_cons] at hh
  exact hh

end


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
