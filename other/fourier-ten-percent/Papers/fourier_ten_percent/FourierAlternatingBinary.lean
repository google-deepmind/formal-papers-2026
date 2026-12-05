/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierAnalyticSubordinationWords
public import Papers.fourier_ten_percent.FourierCenteredWords

/-! Canonical word shapes for two factors and their matching-model moments. -/

namespace Papers.fourier_ten_percent

public section

namespace FourierAlternatingBinary

/-- The alternating word with a specified first factor. -/
def alternating (b : Bool) : ℕ → List Bool
  | 0 => []
  | k+1 => b :: alternating (!b) k

theorem alternating_of_chain (b : Bool) (w : List Bool)
    (h : (b :: w).IsChain (· ≠ ·)) :
    b :: w = alternating b (w.length+1) := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    have chain := List.isChain_cons_cons.mp h
    have ha : a = !b := by cases a <;> cases b <;> simp_all
    subst a
    exact congrArg (List.cons b) (ih (!b) chain.2)

variable {A : Type*} [Monoid A]

theorem alternating_even (P : Bool → A) (b : Bool) (k : ℕ) :
    ((alternating b (2*k)).map P).prod = (P b * P (!b))^k := by
  induction k with
  | zero => simp [alternating]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    simp only [alternating,List.map_cons,List.prod_cons,Bool.not_not,ih,pow_succ',mul_assoc]

theorem alternating_odd (P : Bool → A) (b : Bool) (k : ℕ) :
    ((alternating b (2*k+1)).map P).prod = P b * (P (!b) * P b)^k := by
  simp only [alternating,List.map_cons,List.prod_cons,alternating_even,Bool.not_not]

/-- Every nonempty binary alternating product has one of the four usual
length-parity and initial-factor forms, with a positive even length. -/
theorem chain_product (P : Bool → A) (w : List Bool) (h : w.IsChain (· ≠ ·))
    (hne : w ≠ []) :
    ∃ b : Bool, ∃ k : ℕ, (w.map P).prod = (P b * P (!b))^(k+1) ∨
      (w.map P).prod = P b * (P (!b) * P b)^k := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons b w =>
    rw [alternating_of_chain b w h]
    have length : (w.length+1)%2 = 0 ∨ (w.length+1)%2 = 1 := by omega
    rcases length with even | odd
    · let k := (w.length+1)/2-1
      have len : w.length+1 = 2*(k+1) := by dsimp [k]; omega
      exact ⟨b,k,Or.inl (len ▸ alternating_even P b (k+1))⟩
    · let k := (w.length+1)/2
      have len : w.length+1 = 2*k+1 := by dsimp [k]; omega
      exact ⟨b,k,Or.inr (len ▸ alternating_odd P b k)⟩

end FourierAlternatingBinary

noncomputable section
namespace FourierAnalyticSubordination

/-- The two projections of the alternating-line realization, indexed by a Boolean. -/
@[expose]
def matchingProjection (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) (b : Bool) : Vertices →L[ℂ] Vertices :=
  if b then (rightMatching s t h).projection else (leftMatching s t h).projection

theorem matching_centered_word_zero (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) (w : List Bool)
    (chain : w.IsChain (· ≠ ·)) (hne : w ≠ []) :
    vacuumMean ((w.map (fun b => matchingProjection s t h b - (s^2:ℝ) •
      (1:Vertices →L[ℂ] Vertices))).prod) = 0 := by
  obtain ⟨b,k,hw⟩ := FourierAlternatingBinary.chain_product
    (fun b => matchingProjection s t h b - (s^2:ℝ) • (1:Vertices →L[ℂ] Vertices))
    w chain hne
  have real_smul : ∀ T : Vertices →L[ℂ] Vertices, (s^2:ℝ) • T = (s:ℂ)^2 • T := by
    intro T
    rw [← Complex.ofReal_pow]
    exact (algebraMap_smul ℂ (s^2) T).symm
  have hc := vacuum_centered_alternating s t h k
  dsimp only at hc
  rcases hw with hw | hw <;> rw [hw] <;> cases b
  · simpa [matchingProjection, centered, real_smul, ContinuousLinearMap.one_def] using hc.2.1
  · simpa [matchingProjection, centered, real_smul, ContinuousLinearMap.one_def] using hc.1
  · simpa [matchingProjection, centered, real_smul, ContinuousLinearMap.one_def] using hc.2.2.1
  · simpa [matchingProjection, centered, real_smul, ContinuousLinearMap.one_def] using hc.2.2.2

end FourierAnalyticSubordination

end

end

end Papers.fourier_ten_percent
