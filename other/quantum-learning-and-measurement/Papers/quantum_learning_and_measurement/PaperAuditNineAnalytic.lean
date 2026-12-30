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

public import Papers.quantum_learning_and_measurement.PaperAuditNineSum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The analytic bound with radius nine eighths over the design score
-/

noncomputable section
namespace QuantumLearning.Nine

open Finset WordContour


variable {ι Ω : Type*} [Fintype Ω] {slots : Ω → Finset ι} {M : ℝ}

lemma comparison : Real.exp (1.706*(444/1075)) < 1 + (9/4)*(27/40)^2 := by
  refine lt_of_le_of_lt (Real.exp_bound' (n := 7) (by norm_num) (by norm_num) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma analytic_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : ℂ → E} {J : ℝ} (hM : 0 < M) (ha : ∀ z, AnalyticAt ℂ A z)
    (h₀ : ‖A 0‖ ^ 2 = 1) (hj : J ≤ 4 * ‖deriv A 0‖ ^ 2)
    (hb : ∀ z : ℂ, ‖A z‖^2 ≤ Real.exp
      (max (‖z / (radius M : ℂ)‖^2) |(z / (radius M : ℂ)).im| * 1.706)) :
    J < 9*M^2 := by
  have hr : (radius M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radius_pos hM).ne'
  have ht : 1 + J/4 * (3*radius M/5)^2 < 1 + (9/4)*(27/40)^2 := by
    refine lt_of_le_of_lt (contour_bound ha h₀ hj ?_) comparison
    intro w
    have h := hb ((radius M : ℂ)*w)
    rwa [mul_div_cancel_left₀ _ hr] at h
  unfold radius at ht
  field_simp at ht
  linarith only [ht]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Data remaining after the one-slot duality, tensor order and score
estimates. A slot's gauge and dual defect are fixed across all words. -/
def Controlled (slots : Ω → Finset ι) (M J : ℝ) (A : ℂ → E) : Prop :=
  (∀ z, AnalyticAt ℂ A z) ∧ ‖A 0‖^2 = 1 ∧ J ≤ 4*‖deriv A 0‖^2 ∧
  ∃ k s d : ι → ℝ, (∀ i, 0 ≤ k i) ∧
    (∀ a, 4*(499/500) * (∑ i ∈ slots a, (s i)^2) ≤ M^2) ∧
    (∀ a l, 0 < l → l < 1 → pricedWord (slots a) M l k s d) ∧
    (∀ z : ℂ, ∃ w : Ω → ℝ, (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ‖A z‖^2 ≤ ∑ a, w a * ∏ i ∈ slots a,
        (1 + max (‖z/((radius M : ℂ))‖^2) |(z/((radius M : ℂ))).im| * k i))

/-- This conclusion needs no lower bound on the probability of a word. -/
theorem measurement_bound {J : ℝ} {A : ℂ → E} (hM : 0 < M)
    (h : Controlled slots M J A) : J < 9*M^2 := by
  obtain ⟨ha,h₀,hj,k,s,d,hk,hs,hw,hb⟩ := h
  apply analytic_bound hM ha h₀ hj
  intro z
  obtain ⟨w,hw',hn,h⟩ := hb z
  exact h.trans (weighted_products ((sq_nonneg _).trans (le_max_left _ _)) hk
    (fun a => sum_estimate hM (hs a) (hw a)) hw' hn)

open Filter Topology

/-- Allow an arbitrarily small increase of the design bound. This also
covers M = 0. The amplitude and the chosen gauges may depend on the radius. -/
theorem measurement_bound_limit {J : ℝ} (hM : 0 ≤ M)
    (h : ∀ m : ℝ, M < m → ∃ A : ℂ → E, Controlled slots m J A) : J ≤ 9*M^2 := by
  have ht : Tendsto (fun x : ℝ => 9*x^2) (𝓝[>] M) (𝓝 (9*M^2)) :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with m hm
  obtain ⟨A,ha⟩ := h m hm
  exact (measurement_bound (hM.trans_lt hm) ha).le

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
