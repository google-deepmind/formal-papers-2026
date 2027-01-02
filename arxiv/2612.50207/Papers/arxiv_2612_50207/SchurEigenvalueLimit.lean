/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Tuning
import Mathlib.Tactic

/-! # Convergence and separation of the two smallest eigenvalues in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- A Schur error converging to zero on varying sample spaces controls the lowest eigenvalue
and every gap strictly below the lower bound for the second eigenvalue of the limit comparison. -/
theorem schur_eigenvalue_limits_of_comparison
    (P : ∀ n, Measure (Ω n)) (err κ₁ κ₂ : ∀ n, Ω n → ℝ) (G : ∀ n, Set (Ω n))
    {A m : ℝ} (hA : 0 < A) (he : TendsToZeroInProbability P err)
    (hG : Tendsto (fun n ↦ P n (G n)ᶜ) atTop (𝓝 0))
    (hcomp : ∀ n ω, ω ∈ G n →
      |κ₁ n ω| ≤ A * err n ω ∧ m - A * err n ω ≤ κ₂ n ω) :
    TendsToZeroInProbability P κ₁ ∧
      ∀ g < m, Tendsto (fun n ↦ P n {ω | κ₂ n ω - κ₁ n ω < g}) atTop (𝓝 0) := by
  have small (E : ∀ n, Set (Ω n)) (t : ℝ) (ht : 0 < t)
      (h : ∀ n ω, ω ∈ G n → |err n ω| < t → ω ∉ E n) :
      Tendsto (fun n ↦ P n (E n)) atTop (𝓝 0) := by
    have hu := hG.add (he t ht)
    simp only [zero_add] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    apply le_trans _ (measure_union_le (G n)ᶜ {ω | t ≤ |err n ω|})
    apply measure_mono
    intro ω hω
    by_cases hg : ω ∈ G n
    · exact Or.inr (le_of_not_gt fun hx ↦ h n ω hg hx hω)
    · exact Or.inl hg
  constructor
  · intro t ht
    apply small _ (t / A) (div_pos ht hA)
    intro n ω hg hx
    have herr := (lt_div_iff₀ hA).mp ((le_abs_self (err n ω)).trans_lt hx)
    change ¬t ≤ |κ₁ n ω|
    exact not_le_of_gt ((hcomp n ω hg).1.trans_lt (by simpa [mul_comm] using herr))
  · intro g hg
    apply small _ ((m - g) / (2 * A)) (div_pos (sub_pos.mpr hg) (by positivity))
    intro n ω hgood hx
    have herr := (lt_div_iff₀ (by positivity : 0 < 2 * A)).mp
      ((le_abs_self (err n ω)).trans_lt hx)
    obtain ⟨h₁, h₂⟩ := hcomp n ω hgood
    change ¬κ₂ n ω - κ₁ n ω < g
    nlinarith only [herr, h₁, h₂, le_abs_self (κ₁ n ω)]

end Papers.arxiv_2612_50207
