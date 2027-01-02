/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # Boundedness in probability and the bandwidth for edge confinement -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology

/-- The usual tail definition of `Zₙ = O_P(dₙ)` for random variables on varying spaces. -/
def IsBoundedInProbabilityAtRate {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n in atTop, (P n).real {ω | M * d n < |Z n ω|} ≤ ε

/-- A bandwidth larger than the stochastic scale contains the deviation with probability
tending to one. -/
theorem IsBoundedInProbabilityAtRate.bandwidth {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → ℝ} {d η : ℕ → ℝ} (hZ : IsBoundedInProbabilityAtRate P Z d)
    (hη : ∀ᶠ n in atTop, 0 < η n) (hr : Tendsto (fun n ↦ d n / η n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | η n < |Z n ω|}) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real {ω | |Z n ω| ≤ η n}) atTop (𝓝 1) := by
  let bad := fun n ↦ {ω | η n < |Z n ω|}
  have hbad : Tendsto (fun n ↦ (P n).real (bad n)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ hb ↦ .of_forall fun _ ↦ hb.trans_le measureReal_nonneg, ?_⟩
    intro ε hε
    obtain ⟨M, _, hM⟩ := hZ (ε/2) (half_pos hε)
    have hlim := hr.const_mul M
    rw [mul_zero] at hlim
    filter_upwards [hη, hlim.eventually_lt_const zero_lt_one, hM] with n hpos hsmall hbound
    change M * (d n / η n) < 1 at hsmall
    rw [← mul_div_assoc, div_lt_iff₀ hpos, one_mul] at hsmall
    have hsub : bad n ⊆ {ω | M * d n < |Z n ω|} := fun _ h ↦ hsmall.trans h
    exact ((measureReal_mono hsub).trans hbound).trans_lt (half_lt_self hε)
  refine ⟨hbad, ?_⟩
  have hlo := (tendsto_const_nhds (x := (1:ℝ))).sub hbad
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds _ (fun _ ↦ measureReal_le_one)
  intro n
  have hcover := measureReal_union_le (μ := P n) (bad n) (bad n)ᶜ
  rw [union_compl_self, probReal_univ] at hcover
  have hc : (bad n)ᶜ = {ω | |Z n ω| ≤ η n} := by ext; simp [bad]
  rw [hc] at hcover
  change 1 - (P n).real (bad n) ≤ _
  linarith only [hcover]

end Papers.arxiv_2612_50207
