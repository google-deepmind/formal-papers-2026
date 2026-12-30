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

public import Papers.quantum_learning_and_measurement.BlockChain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Smooth clipping of individual estimation errors

On any outcome with small squared error, many coordinates retain derivative
close to one. The clipping itself remains bounded even on failure branches.
This permits a direct lower bound for constant success probability.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {κ Ω : Type*} [Fintype κ] [Fintype Ω]

/-- A finite event of probability at least one half, expressed by a witness
set so that success predicates need no decidability hypotheses. -/
def Succeeds (p : Ω → ℝ) (P : Ω → Prop) : Prop :=
  ∃ s : Finset Ω, 1 / 2 ≤ ∑ y ∈ s, p y ∧ ∀ y ∈ s, P y

omit [Fintype Ω] in
theorem Succeeds.mono {p : Ω → ℝ} {P Q : Ω → Prop} (h : Succeeds p P)
    (hq : ∀ y, P y → Q y) : Succeeds p Q := by
  obtain ⟨s, hs, hp⟩ := h
  exact ⟨s, hs, fun y hy => hq y (hp y hy)⟩

/-- `clip` is given by `τ * Real.arctan (z / τ)`. -/
def clip (τ z : ℝ) : ℝ := τ * Real.arctan (z / τ)

/-- `slope` is given by `1 / (1 + (z / τ) ^ 2)`. -/
def slope (τ z : ℝ) : ℝ := 1 / (1 + (z / τ) ^ 2)

theorem clip_bound {τ : ℝ} (ht : 0 ≤ τ) (z : ℝ) : |clip τ z| ≤ 2 * τ := by
  rw [clip, abs_mul, abs_of_nonneg ht, mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [abs_le]
  constructor
  · linarith only [Real.neg_pi_div_two_lt_arctan (z / τ), Real.pi_lt_four]
  · linarith only [Real.arctan_lt_pi_div_two (z / τ), Real.pi_lt_four]

theorem clip_deriv {τ : ℝ} (ht : 0 < τ) (z : ℝ) :
    HasDerivAt (clip τ) (slope τ z) z := by
  have h := (((hasDerivAt_id' z).div_const τ).arctan).const_mul τ
  convert h using 1 <;> first | rfl | unfold slope; field_simp

theorem clip_smooth (τ : ℝ) : ContDiff ℝ 1 (clip τ) :=
  contDiff_const.mul ((contDiff_id.div_const τ).arctan)

theorem slope_nonneg (τ z : ℝ) : 0 ≤ slope τ z := by
  unfold slope
  positivity

theorem slope_le (τ z : ℝ) : slope τ z ≤ 1 := by
  rw [slope, div_le_iff₀ (by positivity), one_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem slope_loss (τ z : ℝ) : 1 - z ^ 2 / τ ^ 2 ≤ slope τ z := by
  rw [slope, ← div_pow, le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg ((z / τ) ^ 2)]

theorem slope_success {τ : ℝ} (ht : 0 < τ) (r : κ → ℝ)
    (h : ∑ i, r i ^ 2 ≤ Fintype.card κ * τ ^ 2 / 4) :
    3 / 4 * Fintype.card κ ≤ ∑ i, slope τ (r i) := by
  have hd : (∑ i, r i ^ 2) / τ ^ 2 ≤ Fintype.card κ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h]
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => slope_loss τ (r i)))
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← Finset.sum_div]
  linarith only [hd]

theorem slope_mean {τ : ℝ} (ht : 0 < τ) (r : Ω → κ → ℝ)
    {p : Ω → ℝ} (hp : ∀ y, 0 ≤ p y)
    (hs : Succeeds p (fun y => ∑ i, r y i ^ 2 ≤ Fintype.card κ * τ ^ 2 / 4)) :
    3 / 8 * Fintype.card κ ≤ ∑ y, p y * ∑ i, slope τ (r y i) := by
  obtain ⟨s, hprob, hgood⟩ := hs
  calc
    _ = 1 / 2 * (3 / 4 * Fintype.card κ : ℝ) := by ring
    _ ≤ (∑ y ∈ s, p y) * (3 / 4 * Fintype.card κ : ℝ) :=
      mul_le_mul_of_nonneg_right hprob (by positivity)
    _ ≤ ∑ y ∈ s, p y * ∑ i, slope τ (r y i) := by
      rw [Finset.sum_mul]
      exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
        (slope_success ht _ (hgood y hy)) (hp y)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun y _ _ => mul_nonneg (hp y) (sum_nonneg fun i _ => slope_nonneg _ _))

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
