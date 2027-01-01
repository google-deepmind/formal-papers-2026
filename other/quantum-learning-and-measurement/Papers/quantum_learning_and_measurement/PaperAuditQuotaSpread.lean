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

public import Papers.quantum_learning_and_measurement.PaperAuditQuotaMidpoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# How fast can the midpoint ranks move?
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset

variable {N : ℕ} {p : ℕ → ℝ} {M : ℝ}

lemma mark_step (p : ℕ → ℝ) (j : ℕ) :
    mark p (j+1) = mark p j + (p j + p (j+1))/2 := by
  simp only [mark, sum_range_succ]
  ring

lemma mark_order (h : ∀ i < N, p i ∈ Set.Icc (0 : ℝ) M)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    mark p i ≤ mark p j ∧ mark p j - mark p i ≤ M * ((j:ℝ) - i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    obtain ⟨ha,hb⟩ := h j (by omega)
    obtain ⟨hc,hd⟩ := h (j+1) hj
    rw [mark_step, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith
    · linarith

theorem mark_squared (h : ∀ i < N, p i ∈ Set.Icc (0 : ℝ) M)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    (mark p i - mark p j)^2 ≤ M^2 * ((i:ℝ) - j)^2 := by
  rw [← mul_pow]
  rcases le_total j i with hji | hij
  · obtain ⟨hl, hu⟩ := mark_order h hji hi
    exact pow_le_pow_left₀ (sub_nonneg.mpr hl) hu 2
  · obtain ⟨hl, hu⟩ := mark_order h hij hj
    rw [← neg_sq (_ - _), neg_sub, ← neg_sq (M * _), ← mul_neg, neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hl) hu 2

/-- `variance` is given by `(∑ i ∈ range N, p i * (i:ℝ)^2) - (∑ i ∈ range N, p i * (i:ℝ)) ^ 2`. -/
def variance (p : ℕ → ℝ) (N : ℕ) :=
  (∑ i ∈ range N, p i * (i:ℝ)^2) - (∑ i ∈ range N, p i * (i:ℝ)) ^ 2

theorem variance_contraction (hp : ∑ i ∈ range N, p i = 1)
    (h : ∀ i < N, p i ∈ Set.Icc (0 : ℝ) M) :
    ∑ i ∈ range N, p i * mark p i ^ 2 ≤ M ^ 2 * variance p N := by
  have H : (∑ i ∈ range N, ∑ j ∈ range N,
      p i * (p j * (mark p i - mark p j)^2)) ≤ M^2 *
      (∑ i ∈ range N, ∑ j ∈ range N, p i * (p j * ((i:ℝ) - j)^2)) := by
    simp only [mul_sum]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    have hu := mark_squared h (mem_range.mp hi) (mem_range.mp hj)
    have ht := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (h j (mem_range.mp hj)).1) (h i (mem_range.mp hi)).1
    exact ht.trans_eq (by ring)
  rw [spread hp, mark_mean hp, spread hp (fun k => (k:ℝ))] at H
  unfold variance
  linarith only [H]

end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
