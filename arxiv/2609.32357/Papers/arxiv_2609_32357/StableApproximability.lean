/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Approximation
public import Papers.arxiv_2609_32357.BijunctiveSensitivity
public import Papers.arxiv_2609_32357.HornStability
public import Papers.arxiv_2609_32357.StableApproximabilityLower
import Mathlib.Tactic

/-!
# The dichotomy for stable approximability

Theorem 4.1 of arXiv:2609.32357v1, with the cited systematic LTC existence
lemma explicit in the lower bound. The upper bound holds independently.
-/

namespace Papers.arxiv_2609_32357

public section

/-- The bounded-width, logarithmic-sensitivity alternative of Theorem 4.1. -/
@[expose] def StableApproximability (Γ : Language) : Prop :=
  Γ.BoundedWidth ∧ ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ A : Algorithm, Approximates A Γ ε ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V),
          I.Over Γ → I.Satisfiable → 2 ≤ Fintype.card V →
            averageSensitivity A I ≤ C * ε⁻¹ * Real.log (Fintype.card V)

private theorem log_card_ge_log_two {n : ℕ} (hn : 2 ≤ n) :
    Real.log 2 ≤ Real.log n :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hn)

private theorem one_add_log_two_mul_le {n : ℕ} (hn : 2 ≤ n) :
    1 + Real.log (2 * (n : ℝ)) ≤ (2 + (Real.log 2)⁻¹) * Real.log n := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := log_card_ge_log_two hn
  have h_inv : 1 ≤ (Real.log 2)⁻¹ * Real.log n := by
    calc
      1 = (Real.log 2)⁻¹ * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h₂.le)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < n))
  rw [Real.log_mul (by norm_num) hn', add_mul, two_mul]
  linarith

/-- Theorem 4.1(i). Each bounded-width Boolean language has the logarithmic
average-sensitivity approximation guarantee for all positive error tolerances. -/
theorem stableApproximability_of_boundedWidth {Γ : Language}
    (hΓ : Γ.WellFormed) (hWidth : Γ.BoundedWidth) : StableApproximability Γ := by
  refine ⟨hWidth, ?_⟩
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have rpos : (0 : ℝ) < Γ.maxArity := by
    obtain ⟨R, hR⟩ := hΓ.1
    exact Nat.cast_pos.mpr ((hΓ.2 R hR).1.trans_le (Language.arity_le_maxArity hR))
  have valid (bias : Bool) (h : Γ.ValidAt bias) :
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ A : Algorithm, Approximates A Γ ε ∧
          ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V),
            I.Over Γ → I.Satisfiable → 2 ≤ Fintype.card V →
              averageSensitivity A I ≤ C * ε⁻¹ * Real.log (Fintype.card V) := by
    refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    obtain ⟨A, hA, hbound⟩ := h.approximation hε.le
    refine ⟨A, hA, fun I _ _ hn => ?_⟩
    rw [hbound I]
    have hln := hlog₂.le.trans (log_card_ge_log_two hn)
    positivity
  have horn (bias : Bool) (h : Γ.HornAt bias) :
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ A : Algorithm, Approximates A Γ ε ∧
          ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V),
            I.Over Γ → I.Satisfiable → 2 ≤ Fintype.card V →
              averageSensitivity A I ≤ C * ε⁻¹ * Real.log (Fintype.card V) := by
    let C := (Γ.maxArity : ℝ) / Real.log 2
    have hC : 0 < C := div_pos rpos hlog₂
    refine ⟨C, hC, fun ε hε hε' => ?_⟩
    obtain ⟨hA, hbound⟩ := hornRetention_guarantees bias h hε hε'
    refine ⟨hornRetention bias ε hε hε', hA, ?_⟩
    intro V _ _ I hI hSat hn
    calc
      _ ≤ (Γ.maxArity : ℝ) / ε := hbound I hI hSat
      _ = C * ε⁻¹ * Real.log 2 := by
        dsimp [C]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_card_ge_log_two hn) (by positivity)
  rcases (boundedWidth_iff_widthClass Γ hΓ).mp hWidth with h | h | h | h | h
  · exact valid false h
  · exact valid true h
  · exact horn true h
  · exact horn false h
  obtain ⟨present, b, hb, hF, hbnd⟩ := Language.exists_bounded_binaryPresentation hΓ h
  let C := 2 * (Γ.maxArity : ℝ) * ((b : ℝ) + 1) * (2 + (Real.log 2)⁻¹)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun ε hε hε' => ?_⟩
  obtain ⟨hA, hbound⟩ := bijunctiveRetentionAlgorithm_guarantees present b hb hF hbnd hε hε'
  refine ⟨bijunctiveRetentionAlgorithm present b hb ε hε hε', hA, ?_⟩
  intro V _ _ I hI hSat hn
  calc
    _ ≤ 2 * (Γ.maxArity : ℝ) * (b + 1) *
          ((1 + Real.log (2 * (Fintype.card V : ℝ))) / ε) :=
      hbound I hI hSat hn
    _ = (2 * (Γ.maxArity : ℝ) * (b + 1) * ε⁻¹) *
          (1 + Real.log (2 * (Fintype.card V : ℝ))) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ (2 * (Γ.maxArity : ℝ) * (b + 1) * ε⁻¹) *
          ((2 + (Real.log 2)⁻¹) * Real.log (Fintype.card V)) :=
      mul_le_mul_of_nonneg_left (one_add_log_two_mul_le hn) (by positivity)
    _ = _ := by dsimp [C]; ring

/-- Exactly one of the two alternatives in Theorem 4.1 holds, given the cited
systematic parity locally testable code family. -/
theorem stableApproximabilityDichotomy (hLTC : HasSystematicParityLTCFamily)
    (Γ : Language) (hΓ : Γ.WellFormed) :
    (StableApproximability Γ ∨ UnstableApproximability Γ) ∧
      ¬ (StableApproximability Γ ∧ UnstableApproximability Γ) := by
  refine ⟨?_, fun ⟨hu, hl⟩ => hl.1 hu.1⟩
  by_cases hWidth : Γ.BoundedWidth
  · exact Or.inl (stableApproximability_of_boundedWidth hΓ hWidth)
  · exact Or.inr (unstableApproximability_of_not_boundedWidth hLTC hΓ hWidth)

end

end Papers.arxiv_2609_32357
