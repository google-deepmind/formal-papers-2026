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

public import Papers.quantum_learning_and_measurement.ListScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Prices returned by a finite list search
The comparison uses a nonnegative weighted-sum approximation with factor α.
The target of the ratio search is the unscaled optimum.
-/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary WordFamily
    WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator


variable {A : Type*} {α x y : ℝ} {k : ℕ} (P : Scheme A)

theorem solve_price (hα : 0 < α) (hy : 0 ≤ y)
    (hs : α + P.cost (P.ask 0) ≤ α * magnify k)
    (ho : ∀ q, 0 ≤ q → α * (x - q * y) ≤ P.x (P.ask q) - q * P.cost (P.ask q)) :
    0 ≤ worth P α (selectAt P α k) ∧
      1024/1025 * (x / (1+y)) ≤ worth P α (selectAt P α k) := by
  have start : 0 ≤ worth P α (P.ask 0) :=
    div_nonneg P.start (denom P α hα _).le
  have hpos : 0 < 1 + y := by positivity
  have ht := ho 0 le_rfl
  simp only [zero_mul,sub_zero] at ht
  apply bisect P α _ k (P.ask 0) start
  · have hl : P.x (P.ask 0) ≤ α * (magnify k * worth P α (P.ask 0)) := by
      rw [← mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_right hs start)
      rw [worth,mul_div_cancel₀ _ (denom P α hα _).ne']
    apply le_of_mul_le_mul_left _ hα
    refine le_trans ?_ hl
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    linarith [mul_nonneg P.start hy]
  · intro q hq h
    rw [le_div_iff₀ hpos] at h
    apply (worth_test P α hα q _).mpr
    apply le_trans _ (ho q hq)
    exact mul_le_mul_of_nonneg_left (by linarith) hα.le

/-- Trace in the companion construction. -/
inductive Trace (P : Scheme A) (α : ℝ) : ℕ → A → List ℝ → A → Prop where
  | done (a : A) : Trace P α 0 a [] a
  | step (s : ℕ) (a : A) (qs : List ℝ) (c : A) (q : ℝ) (b : A)
      (level : q = magnify s * worth P α a) (answer : b = P.ask q)
      (next : Trace P α s (if q ≤ worth P α b then b else a) qs c) :
      Trace P α (s+1) a (q :: qs) c

theorem queries (k : ℕ) (a : A) :
    ∃ qs, Trace P α k a qs (refineAt P α k a) ∧ qs.length = k := by
  induction k generalizing a with
  | zero => exact ⟨[], .done _, rfl⟩
  | succ k ih =>
    let q := magnify k * worth P α a
    obtain ⟨qs,h,hq⟩ := ih (if q ≤ worth P α (P.ask q) then P.ask q else a)
    exact ⟨q :: qs, .step _ _ _ _ q (P.ask q) rfl rfl h, by simp [hq]⟩

theorem total (k : ℕ) :
    ∃ qs, Trace P α k (P.ask 0) qs (selectAt P α k) ∧ (0 :: qs).length = k + 1 := by
  obtain ⟨qs,h,hq⟩ := queries (α:=α) P k (P.ask 0)
  exact ⟨qs,h,by simp [hq]⟩

/-- `depth` is given by `rounds m + 3`. -/
def depth (m : ℕ) := rounds m + 3

lemma starting_scale {m l : ℕ} (h : (m : ℝ) ≤ α * l) (hα : 0 < α)
    (hQ : P.cost (P.ask 0) ≤ 6 * m) :
    α + P.cost (P.ask 0) ≤ α * magnify (depth l) := by
  have hl := mul_le_mul_of_nonneg_left ((rounds_enough l).trans (mag_sufficient _)) hα.le
  unfold depth
  linarith

theorem million_count : 32 * (depth 1000000 + 1) = 512 := by
  have h := WordSelection.million.2
  unfold depth
  omega

end QuantumLearning.FifthSearch

end

end Papers.quantum_learning_and_measurement
