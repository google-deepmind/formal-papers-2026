/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalExteriorLimit
import Mathlib.Tactic

/-! # Conditional trace approximation for the empirical Schur entries -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "K" n => Fin (p n) ⊕ Fin (q n)
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- Each empirical signal Schur entry approaches its conditional trace mean. The
penalties and threshold may depend on the sample size. The effective block needs a
uniform norm bound only on measurable bulk events of probability tending to one. -/
theorem PairedBulkRestoration.schur_centered_vanishes {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ}
    {ρ : ℝ} (B : PairedBulkRestoration P T ρ) (hρ : |ρ| ≤ 1) (c : Bool)
    (x y t : ℕ → ℝ) (i j : Fin 2) (G : ∀ n, Set (Matrix (Fin (bulkRowCount c n)) (K n) ℝ))
    (hG : ∀ n, MeasurableSet (G n)) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ w ∈ G n, ‖effectiveBlock n (x n) (y n) (t n) i j w‖ ≤ C)
    (hgood : Tendsto (fun n ↦ P n {ω | B.noise c n ω ∉ G n}) atTop (𝓝 0)) :
    TendsToZeroInProbability P fun n ω ↦
      signalSchurComplement (empiricalShiftedBlocks (T c n ω) (x n) (y n) (t n)
        (B.rotation n) (order (p n) (q n))) i j -
        (signalPenalty (t n) (x n) (y n) i j + (if i = j then 1 else ρ) *
          (effectiveBlock n (x n) (y n) (t n) i j (B.noise c n ω)).trace / n) := by
  intro ε hε
  let err n (ω : Ω n) :=
    signalSchurComplement (empiricalShiftedBlocks (T c n ω) (x n) (y n) (t n)
      (B.rotation n) (order (p n) (q n))) i j -
      (signalPenalty (t n) (x n) (y n) i j + (if i = j then 1 else ρ) *
        (effectiveBlock n (x n) (y n) (t n) i j (B.noise c n ω)).trace / n)
  have hrate := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (4*C^2/ε^2))
  rw [ENNReal.ofReal_zero] at hrate
  have hsum := hgood.add hrate
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0, hC] with n hn hbound
  obtain ⟨H, hnoise⟩ := B.restore c n hn
  have hr : bulkRowCount c n ≤ n := by cases c <;> simp [bulkRowCount]
  have htail := H.schur_tail hr hρ (x n) (y n) (t n) i j (hG n) hbound hε
  rw [hnoise, div_right_comm (4*C^2) (n : ℝ) (ε^2)] at htail
  let bad := {ω | B.noise c n ω ∈ G n ∧ ε ≤ |err n ω|}
  have hb : P n bad ≤ ENNReal.ofReal ((4*C^2/ε^2)/n) :=
    htail.trans (mul_le_of_le_one_right' prob_le_one)
  refine (measure_mono (t := {ω | B.noise c n ω ∉ G n} ∪ bad) ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl hb))
  intro ω hω
  by_cases hw : B.noise c n ω ∈ G n
  · exact Or.inr ⟨hw,hω⟩
  · exact Or.inl hw

end Papers.arxiv_2612_50207.SphericalDesign
