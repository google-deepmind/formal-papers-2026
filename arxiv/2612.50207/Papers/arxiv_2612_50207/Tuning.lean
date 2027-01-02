/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith

/-! # Estimation after selection and tuning regret

Corollary 6.2 of the paper. The candidate type is the search set itself
(for a set `K`, use its subtype). Each supremum below is a real supremum.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology

variable {K : Type*}

/-- Largest absolute error of the estimated criterion on the search set. -/
noncomputable def uniformError (estimate target : K → ℝ) : ℝ :=
  ⨆ k, |estimate k - target k|

/-- Population performance lost by using the selected candidate. -/
noncomputable def tuningRegret (target : K → ℝ) (chosen : K) : ℝ :=
  (⨆ k, target k) - target chosen

/-- Uniform error controls estimation at every candidate, including tied choices. -/
theorem selected_error_le (estimate target : K → ℝ) (chosen : K)
    (herror : BddAbove (range fun k ↦ |estimate k - target k|)) :
    |estimate chosen - target chosen| ≤ uniformError estimate target :=
  le_ciSup herror chosen

/-- The pathwise inequality in eq:regret, including when the target supremum is unattained. -/
theorem tuningRegret_bounds (estimate target : K → ℝ) (chosen : K) (ε : ℝ)
    (htarget : BddAbove (range target))
    (herror : BddAbove (range fun k ↦ |estimate k - target k|))
    (hchoice : (⨆ k, estimate k) - ε ≤ estimate chosen) :
    0 ≤ tuningRegret target chosen ∧
      tuningRegret target chosen ≤ 2 * uniformError estimate target + ε := by
  have : Nonempty K := ⟨chosen⟩
  obtain ⟨M, hM⟩ := htarget
  have hest : BddAbove (range estimate) := by
    refine ⟨M + uniformError estimate target, ?_⟩
    rintro _ ⟨k, rfl⟩
    have ht := hM (mem_range_self k)
    have he := (abs_le.mp (selected_error_le estimate target k herror)).2
    linarith
  refine ⟨sub_nonneg.mpr (le_ciSup ⟨M, hM⟩ chosen), sub_le_iff_le_add.mpr (ciSup_le ?_)⟩
  intro k
  have h₁ := (abs_le.mp (selected_error_le estimate target k herror)).1
  have h₂ := (abs_le.mp (selected_error_le estimate target chosen herror)).2
  have h₃ := le_ciSup hest k
  linarith

/-- On a finite grid both boundedness hypotheses are automatic. -/
theorem finite_tuningRegret_bounds [Finite K] (estimate target : K → ℝ) (chosen : K) (ε : ℝ)
    (hchoice : (⨆ k, estimate k) - ε ≤ estimate chosen) :
    0 ≤ tuningRegret target chosen ∧
      tuningRegret target chosen ≤ 2 * uniformError estimate target + ε :=
  tuningRegret_bounds estimate target chosen ε (finite_range _).bddAbove
    (finite_range _).bddAbove hchoice

section Probability

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))

/-- Tail definition of convergence to zero in probability, allowing each sample size its own
sample space. For a single probability measure this is mathlib's convergence in measure. -/
def TendsToZeroInProbability (X : ∀ n, Ω n → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ μ n {ω | t ≤ |X n ω|}) atTop (𝓝 0)

/-- On a common sample space the tail definition is precisely mathlib's predicate. -/
theorem tendsToZeroInProbability_iff_tendstoInMeasure {S : Type*} [MeasurableSpace S]
    (ν : Measure S) (X : ℕ → S → ℝ) :
    TendsToZeroInProbability (fun _ ↦ ν) X ↔ TendstoInMeasure ν X atTop 0 := by
  simp [TendsToZeroInProbability, tendstoInMeasure_iff_norm, Real.norm_eq_abs]

theorem dominated_zero {X Y : ∀ n, Ω n → ℝ}
    (hXY : ∀ n, ∀ᵐ ω ∂μ n, |X n ω| ≤ |Y n ω|) (hY : TendsToZeroInProbability μ Y) :
    TendsToZeroInProbability μ X := by
  intro t ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY t ht)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono_ae ?_)
  filter_upwards [hXY n] with ω hω
  exact fun htω ↦ le_trans htω hω

theorem two_mul_add_zero {X Y : ∀ n, Ω n → ℝ}
    (hX : TendsToZeroInProbability μ X) (hY : TendsToZeroInProbability μ Y) :
    TendsToZeroInProbability μ (fun n ω ↦ 2 * X n ω + Y n ω) := by
  intro t ht
  have hs := (hX (t / 4) (by linarith)).add (hY (t / 2) (by linarith))
  rw [zero_add] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ ↦ zero_le) (fun n ↦ (measure_mono ?_).trans (measure_union_le _ _))
  intro ω hω
  change t ≤ |2 * X n ω + Y n ω| at hω
  change t / 4 ≤ |X n ω| ∨ t / 2 ≤ |Y n ω|
  by_contra! h
  have habs := abs_add_le (2 * X n ω) (Y n ω)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
  linarith [h.1, h.2]

variable {I : ℕ → Type*} (estimate target : ∀ n, Ω n → I n → ℝ)
  (chosen : ∀ n, Ω n → I n)

/-- First conclusion of Corollary 6.2 for any selection from the candidate set. -/
theorem selected_error_tendsToZero
    (herror : ∀ n, ∀ᵐ ω ∂μ n, BddAbove (range fun k ↦ |estimate n ω k - target n ω k|))
    (hunif : TendsToZeroInProbability μ (fun n ω ↦ uniformError (estimate n ω) (target n ω))) :
    TendsToZeroInProbability μ (fun n ω ↦ estimate n ω (chosen n ω) - target n ω (chosen n ω)) := by
  refine dominated_zero μ (fun n ↦ ?_) hunif
  filter_upwards [herror n] with ω he
  exact (selected_error_le _ _ (chosen n ω) he).trans (le_abs_self _)

/-- Second conclusion of Corollary 6.2. Both the regret and its upper bound tend to zero. -/
theorem approximate_maximizer_tendsToZero (ε : ∀ n, Ω n → ℝ)
    (htarget : ∀ n, ∀ᵐ ω ∂μ n, BddAbove (range (target n ω)))
    (herror : ∀ n, ∀ᵐ ω ∂μ n, BddAbove (range fun k ↦ |estimate n ω k - target n ω k|))
    (hchoice : ∀ n, ∀ᵐ ω ∂μ n, (⨆ k, estimate n ω k) - ε n ω ≤ estimate n ω (chosen n ω))
    (hunif : TendsToZeroInProbability μ (fun n ω ↦ uniformError (estimate n ω) (target n ω)))
    (htol : TendsToZeroInProbability μ ε) :
    TendsToZeroInProbability μ (fun n ω ↦ tuningRegret (target n ω) (chosen n ω)) ∧
    TendsToZeroInProbability μ (fun n ω ↦ 2 * uniformError (estimate n ω) (target n ω) + ε n ω) := by
  have hbound := two_mul_add_zero μ hunif htol
  refine ⟨dominated_zero μ (fun n ↦ ?_) hbound, hbound⟩
  filter_upwards [htarget n, herror n, hchoice n] with ω ht he hc
  obtain ⟨hn, hu⟩ := tuningRegret_bounds _ _ (chosen n ω) _ ht he hc
  exact (abs_of_nonneg hn).le.trans (hu.trans (le_abs_self _))

/-- Corollary 6.2 for scores in [0,1]. The range bounds justify both suprema even if
the criterion has several maximizers or its supremum is not attained. -/
theorem unitInterval_criterion_tuning
    (hest : ∀ n ω k, estimate n ω k ∈ Icc 0 1)
    (htar : ∀ n ω k, target n ω k ∈ Icc 0 1)
    (hunif : TendsToZeroInProbability μ (fun n ω ↦ uniformError (estimate n ω) (target n ω))) :
    TendsToZeroInProbability μ (fun n ω ↦ estimate n ω (chosen n ω) - target n ω (chosen n ω)) ∧
      ∀ ε : (∀ n, Ω n → ℝ), TendsToZeroInProbability μ ε →
        (∀ n, ∀ᵐ ω ∂μ n, (⨆ k, estimate n ω k) - ε n ω ≤ estimate n ω (chosen n ω)) →
        (∀ n, ∀ᵐ ω ∂μ n, 0 ≤ tuningRegret (target n ω) (chosen n ω) ∧
          tuningRegret (target n ω) (chosen n ω) ≤
            2 * uniformError (estimate n ω) (target n ω) + ε n ω) ∧
        TendsToZeroInProbability μ (fun n ω ↦ tuningRegret (target n ω) (chosen n ω)) ∧
        TendsToZeroInProbability μ (fun n ω ↦ 2 * uniformError (estimate n ω) (target n ω) + ε n ω) := by
  have ht n (ω : Ω n) : BddAbove (range (target n ω)) :=
    ⟨1, fun _ ⟨k, hk⟩ ↦ hk ▸ (htar n ω k).2⟩
  have he n (ω : Ω n) : BddAbove (range fun k ↦ |estimate n ω k - target n ω k|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    obtain ⟨ha, hb⟩ := hest n ω k
    obtain ⟨hc, hd⟩ := htar n ω k
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨selected_error_tendsToZero μ estimate target chosen (fun n ↦ .of_forall (he n)) hunif, ?_⟩
  intro ε hε hchoice
  refine ⟨fun n ↦ ?_, approximate_maximizer_tendsToZero μ estimate target chosen ε
    (fun n ↦ .of_forall (ht n)) (fun n ↦ .of_forall (he n)) hchoice hunif hε⟩
  filter_upwards [hchoice n] with ω hc
  exact tuningRegret_bounds _ _ (chosen n ω) _ (ht n ω) (he n ω) hc

end Probability

end Papers.arxiv_2612_50207
