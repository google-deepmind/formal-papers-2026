module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.CycleComparisonPinned
public import Papers.arxiv_2607_10119.Tensorization
import Papers.arxiv_2607_10119.CycleACTE
import Papers.arxiv_2607_10119.CycleComparison
import Mathlib.Tactic

/-!
# Pinned-cycle ACTE

The refined first-reveal inequality yields the pinned-cycle tensorization bound.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF
open SimpleGraph

universe u

private theorem conditionalEntropy_of_same_fibers {Ω A B : Type*} [Fintype Ω]
    (μ : PMF Ω) (a : Ω → A) (b : Ω → B) (h : ∀ x y, a x = a y ↔ b x = b y)
    (f : Ω → ℝ) (x : Ω) :
    conditionalEntropy μ a f x = conditionalEntropy μ b f x := by
  have hc (g : Ω → ℝ) : conditionalExpectation μ a g x = conditionalExpectation μ b g x := by
    classical
    have hfilter : Finset.univ.filter (fun y ↦ a y = a x) =
        Finset.univ.filter (fun y ↦ b y = b x) :=
      Finset.filter_congr (fun y _ ↦ h y x)
    simp only [conditionalExpectation_eq_div, fiberMass, fiberSum, hfilter]
  simp only [conditionalEntropy, hc]

private theorem refinedCycleFirstReveal_log_two (n : ℕ) :
    RefinedCycleFirstReveal.{u} n (1 - Real.log 2) := by
  unfold RefinedCycleFirstReveal
  intro C _ _ ξ ζ _ hξζ hq f hf
  classical
  let δ := 1 - Real.log 2
  let Ω := PinnedCycleColoring n ξ ζ
  let μ := uniformOfFintype Ω
  let obs (c : C) (x : Ω) := x.val.colorClass c
  let r (c : C) (x : Ω) := revealEdgeOutside (eraseColorPalette c) x
  have h := refined_entropy_pinnedCycle (n := n) hq hξζ f hf
  have hE (c : C) (x : Ω) : conditionalEntropy μ (obs c) f x =
      conditionalEntropy μ (r c) f x :=
    conditionalEntropy_of_same_fibers μ (obs c) (r c)
      (fun y z ↦ (revealEdgeOutside_erase_eq_iff c y z).symm) f x
  have hsum (c : C) : expectedConditionalEntropyWhen μ (obs c) (· ≠ ∅) f +
      δ * expectedConditionalEntropyWhen μ (obs c) (· = ∅) f =
      expectation μ (fun x ↦ (if obs c x = ∅ then δ else 1) *
        conditionalEntropy μ (r c) f x) := by
    unfold expectedConditionalEntropyWhen expectation
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases he : obs c x = ∅
    · simp [he, hE]
      ring
    · simp [he, hE]
  change ((Fintype.card C : ℝ) - 2) * δ * entropy μ f ≤
    ∑ c, expectation μ (fun x ↦ (if obs c x = ∅ then δ else 1) *
      conditionalEntropy μ (r c) f x)
  simp_rw [← hsum]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact h

/-- Lemma 4.11. The pinned cycle has ACTE constant `1 / (1 - log 2)`. -/
theorem acte_pinned_cycle {n : ℕ} {C : Type u} [Fintype C] [DecidableEq C] {ξ ζ : C}
    [Nonempty (PinnedCycleColoring n ξ ζ)] (hq : 3 ≤ Fintype.card C) (hne : ξ ≠ ζ) :
    ACTE (uniformOfFintype (PinnedCycleColoring n ξ ζ)) (fun x v ↦ x.val v)
      (1 / (1 - Real.log 2)) := by
  have hlog : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  exact acte_pinnedCycle_of_refined ξ ζ hne (by omega) (sub_pos.mpr hlog)
    (sub_le_self _ (Real.log_nonneg (by norm_num))) (refinedCycleFirstReveal_log_two n)

end

end Papers.arxiv_2607_10119
