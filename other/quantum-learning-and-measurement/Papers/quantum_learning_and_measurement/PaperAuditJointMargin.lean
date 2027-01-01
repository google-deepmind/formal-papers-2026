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

public import Papers.quantum_learning_and_measurement.PaperAuditNineTest
public import Papers.quantum_learning_and_measurement.PaperAuditNineSlack

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform strict comparison before taking any mixtures
-/

noncomputable section
namespace QuantumLearning.Several


open Nine WordContour
variable {ι Ω : Type*} [Fintype Ω] {slots : Ω → Finset ι} {M : ℝ}

lemma sharper_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : ℂ → E} {J : ℝ} (hM : 0 < M) (ha : ∀ z, AnalyticAt ℂ A z)
    (h₀ : ‖A 0‖ ^ 2 = 1) (hj : J ≤ 4 * ‖deriv A 0‖ ^ 2)
    (hb : ∀ z : ℂ, ‖A z‖^2 ≤ Real.exp
      (max (‖z / (radius M : ℂ)‖^2) |(z / (radius M : ℂ)).im| * 1.706)) :
    J < 8.982*M^2 := by
  have hr : (radius M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radius_pos hM).ne'
  have ht : 1 + J/4 * (3*radius M/5)^2 < 1 + (8.982/4)*(27/40)^2 := by
    refine lt_of_le_of_lt (contour_bound ha h₀ hj ?_) scheduling_slack
    intro w
    have h := hb ((radius M : ℂ)*w)
    rwa [mul_div_cancel_left₀ _ hr] at h
  unfold radius at ht
  field_simp at ht
  linarith only [ht]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem strict_control {J : ℝ} {A : ℂ → E} (hM : 0 < M)
    (h : Controlled slots M J A) : J < 8.982*M^2 := by
  obtain ⟨ha,h₀,hj,k,s,d,hk,hs,hw,hb⟩ := h
  apply sharper_bound hM ha h₀ hj
  intro z
  obtain ⟨w,hw',hn,h⟩ := hb z
  exact h.trans (weighted_products ((sq_nonneg _).trans (le_max_left _ _)) hk
    (fun a => sum_estimate hM (hs a) (hw a)) hw' hn)

open Filter Topology

/-- Allow an arbitrarily small increase of the design bound. This also
covers M = 0. The amplitude and the chosen gauges may depend on the radius. -/
theorem strict_limit {J : ℝ} (hM : 0 ≤ M)
    (h : ∀ m : ℝ, M < m → ∃ A : ℂ → E, Controlled slots m J A) : J ≤ 8.982*M^2 := by
  have ht : Tendsto (fun x : ℝ => 8.982*x^2) (𝓝[>] M) (𝓝 (8.982*M^2)) :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with m hm
  obtain ⟨A,ha⟩ := h m hm
  exact (strict_control (hM.trans_lt hm) ha).le

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
