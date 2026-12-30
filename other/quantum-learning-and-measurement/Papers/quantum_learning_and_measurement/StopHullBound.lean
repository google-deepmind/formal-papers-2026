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

public import Papers.quantum_learning_and_measurement.StopHullCore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The Bellman upper bound and its exact gap

The gap has two nonnegative parts. One measures deviations of the scaled
tail roots from their common value. The other charges the distance to
the supporting line at each possible stopping point.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopHull
open StopTail

variable {n m : ℕ} {A B s q : ℕ → ℝ} {x : ℝ}

/-- `response` is given by `∑ i ∈ range n, width A i * √(tail n q i)`. -/
def response (n : ℕ) (A q : ℕ → ℝ) := ∑ i ∈ range n, width A i * √(tail n q i)

/-- `objective` is given by `response n A q ^ 2 + ∑ i ∈ range n, q i * B (i + 1)`. -/
def objective (n : ℕ) (A B q : ℕ → ℝ) :=
  response n A q ^ 2 + ∑ i ∈ range n, q i * B (i + 1)

/-- Global optimality against all real distributions, with an attaining witness. -/
structure Optimal (n : ℕ) (A B : ℕ → ℝ) (x : ℝ) (q : ℕ → ℝ) : Prop where
  /-- `Optimal.feasible` has type `IsLaw n q`. -/
  feasible : IsLaw n q
  /-- `Optimal.exact_value` has type `objective n A B q = x`. -/
  exact_value : objective n A B q = x
  /-- `Optimal.upper` has type `∀ w, IsLaw n w → objective n A B w ≤ x`. -/
  upper : ∀ w, IsLaw n w → objective n A B w ≤ x

/-- `error` is given by `width A i / s i * (s i * √(tail n q i) - response n A q) ^ 2`. -/
def error (n : ℕ) (A s q : ℕ → ℝ) (i : ℕ) :=
  width A i / s i * (s i * √(tail n q i) - response n A q) ^ 2

/-- `slack` is given by `x - (B (i + 1) + price A s (i + 1))`. -/
def slack (A B s : ℕ → ℝ) (x : ℝ) (i : ℕ) :=
  x - (B (i + 1) + price A s (i + 1))

theorem price_sum (n : ℕ) (A s q : ℕ → ℝ) :
    ∑ i ∈ range n, width A i * s i * tail n q i =
      ∑ i ∈ range n, q i * price A s (i + 1) := by
  have he := tail_sum n q (price A s)
  simp only [price_zero, price_succ, add_sub_cancel_left, sub_zero] at he
  simp only [price_succ, mul_comm (q _)]
  exact he

theorem Optimal.greatest (h : Optimal n A B x q) :
    IsGreatest {v | ∃ w, IsLaw n w ∧ objective n A B w = v} x := by
  refine ⟨⟨q,h.feasible,h.exact_value⟩, ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact h.upper w hw

namespace Dual

variable (h : Dual n A B x s)

include h in
theorem error_nonneg (q : ℕ → ℝ) (i : ℕ) : 0 ≤ error n A s q i :=
  mul_nonneg (div_nonneg (width_nonneg h.sorted _) (h.positive _).le) (sq_nonneg _)

include h in
theorem slack_nonneg {i : ℕ} (hi : i < n) : 0 ≤ slack A B s x i :=
  sub_nonneg.mpr (h.below _ (Nat.succ_pos i) hi)

include h in
theorem error_sum (hq : IsLaw n q) :
    ∑ i ∈ range n, error n A s q i =
      (∑ i ∈ range n, q i * price A s (i + 1)) - response n A q ^ 2 := by
  have he (i : ℕ) : error n A s q i =
      width A i * s i * tail n q i -
      (2 * response n A q) * (width A i * √(tail n q i)) +
      (response n A q ^ 2) * (width A i / s i) := by
    have hs := (h.positive i).ne'
    unfold error
    rw [sub_sq, mul_pow, Real.sq_sqrt (hq.tail_nonneg _)]
    field_simp
  have hu := h.unit
  unfold charge at hu
  simp only [he, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, price_sum, hu]
  unfold response
  ring

include h in
theorem gap (hq : IsLaw n q) :
    x - objective n A B q = (∑ i ∈ range n, error n A s q i) +
      ∑ i ∈ range n, q i * slack A B s x i := by
  rw [h.error_sum hq]
  simp only [slack, objective, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib,
    ← Finset.sum_mul, hq.mass]
  ring

include h in
theorem upper (hq : IsLaw n q) : objective n A B q ≤ x := by
  apply sub_nonneg.mp
  rw [h.gap hq]
  exact add_nonneg (sum_nonneg fun i _ => h.error_nonneg q i)
    (sum_nonneg fun i hi =>
      mul_nonneg (hq.nonneg i (mem_range.mp hi)) (h.slack_nonneg (mem_range.mp hi)))

include h in
theorem tight (hq : IsLaw n q) :
    objective n A B q = x ↔
      (∀ i < n, 0 < width A i → s i * √(tail n q i) = response n A q) ∧
      (∀ i < n, 0 < q i → B (i + 1) + price A s (i + 1) = x) := by
  have hp (i) (hi : i ∈ range n) : 0 ≤ q i * slack A B s x i :=
    mul_nonneg (hq.nonneg i (mem_range.mp hi)) (h.slack_nonneg (mem_range.mp hi))
  constructor
  · intro he
    have hz := h.gap hq
    rw [he, sub_self] at hz
    have h₁ : (∑ i ∈ range n, error n A s q i) = 0 :=
      le_antisymm (by linarith only [hz, sum_nonneg hp]) (sum_nonneg fun i _ => h.error_nonneg q i)
    rw [h₁, zero_add] at hz
    constructor
    · intro i hi hw
      have h₂ := (sum_eq_zero_iff_of_nonneg (fun i _ => h.error_nonneg q i)).mp h₁ i
        (mem_range.mpr hi)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp h₂).resolve_left (div_pos hw (h.positive i)).ne'))
    · intro i hi hq'
      have h₂ := (sum_eq_zero_iff_of_nonneg hp).mp hz.symm i (mem_range.mpr hi)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hq'.ne')).symm
  · rintro ⟨h₁,h₂⟩
    have he : (∑ i ∈ range n, error n A s q i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rcases (width_nonneg h.sorted i).eq_or_lt with hw | hw
      · simp [error, ← hw]
      · simp [error, h₁ i (mem_range.mp hi) hw]
    have ht : (∑ i ∈ range n, q i * slack A B s x i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rcases (hq.nonneg _ (mem_range.mp hi)).eq_or_lt with hq' | hq'
      · simp [← hq']
      · simp [slack, h₂ i (mem_range.mp hi) hq']
    exact (sub_eq_zero.mp ((h.gap hq).trans (by rw [he, ht, zero_add]))).symm

end Dual


end QuantumLearning.StopHull
end

end Papers.quantum_learning_and_measurement
