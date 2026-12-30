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

public import Papers.quantum_learning_and_measurement.PaperAuditNinePrice
public import Papers.quantum_learning_and_measurement.PaperAuditNineSlot
public import Papers.quantum_learning_and_measurement.WordContourSum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A sequence of independent devices sharing the same sensor budget
-/

noncomputable section
namespace QuantumLearning.Nine

open Finset WordContour


variable {ι : Type*} {I : Finset ι} {k s d : ι → ℝ} {M l : ℝ}

/-- `radius` is given by `(9/8)/M`. -/
def radius (M : ℝ) : ℝ := (9/8)/M

theorem radius_pos (hM : 0 < M) : 0 < radius M := by unfold radius; positivity

/-- `pricedWord` has type `Prop` in A sequence of independent devices sharing the same sensor
budget. -/
def pricedWord (I : Finset ι) (M l : ℝ) (k s d : ι → ℝ) : Prop :=
  ∃ y b : ι → ℝ,
    (∀ i ∈ I, 0 ≤ y i ∧ y i ≤ loss l * (d i)^2) ∧
    (∀ i ∈ I, 0 ≤ b i) ∧
    (∀ i ∈ I, rate (radius M) (s i) l (d i) (y i) (k i) (b i)) ∧
    (∀ a : ℝ, 0 < a → a ≤ 1 → a * (∑ i ∈ I, y i) ≤ 1/2 →
      (1 - a * (∑ i ∈ I, y i)/3)^3 * (a * ∑ i ∈ I, b i) ≤ M)

/-- All chosen slots use the same price. No single column need maximize
both the phase error and the overlap loss. -/
theorem sum_estimate (hM : 0 < M)
    (hs : 4 * (499 / 500) * (∑ i ∈ I, (s i) ^ 2) ≤ M ^ 2)
    (ha : ∀ l, 0 < l → l < 1 → pricedWord I M l k s d) :
    ∑ i ∈ I, k i ≤ 1.706 := by
  apply word_price (D:=∑ i ∈ I, (d i)^2)
  intro l hl hl'
  obtain ⟨y,b,hy,hb,hk,hm⟩ := ha l hl hl'
  have hy₀ := sum_nonneg (s:=I) (f:=y) fun i hi => (hy i hi).1
  refine ⟨∑ i ∈ I, y i,hy₀,?_,?_⟩
  · rw [mul_sum]
    exact sum_le_sum fun i hi => (hy i hi).2
  intro β T κ hβ hT hκ hc
  have hbase := phase_budget hy₀ le_rfl (sum_nonneg hb) hm
  have hsum := sum_le_sum (s:=I) fun i hi => hk i hi _ _ _ hβ hT hκ hc
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have hs' : ∑ i ∈ I, (s i)^2 ≤ M^2/(4*(499/500)) := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hs]
  have hr := radius_pos hM
  refine hsum.trans ((add_le_add
    (add_le_add_left (mul_le_mul_of_nonneg_left hs' (show 0 ≤ (radius M)^2*(1+1/T)
      by positivity)) _) (mul_le_mul_of_nonneg_left hbase (div_nonneg hr.le hl.le))).trans_eq ?_)
  unfold radius
  field_simp

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
