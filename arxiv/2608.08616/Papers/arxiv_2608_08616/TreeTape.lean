/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.AlternateExpansion
public import Papers.arxiv_2608_08616.LocalExperiment

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deferred decisions for the local configurations of Algorithms 2 and 5

This is a proof device for the analysis in Remark 5.2 and Section 6.3.1. Swapping an unused
coordinate of a product tape with an independent draw of the same weight preserves the joint law.
The swap does not require the program to generate or store a tape. In particular a single call
of a local experiment may have countably many different costs.
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_08616

section FiniteAverage

variable {α β : Type*} [Fintype α]

/-- A finite average in the same extended nonnegative scalars as `costExp`. -/
@[expose] noncomputable def tapeAvg (μ : PMF α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ x, μ x * g x

lemma tapeAvg_const (μ : PMF α) (c : ℝ≥0∞) : tapeAvg μ (fun _ => c) = c := by
  have hs := μ.tsum_coe
  rw [tsum_fintype] at hs
  rw [tapeAvg, ← Finset.sum_mul, hs, one_mul]

lemma tapeAvg_add (μ : PMF α) (g h : α → ℝ≥0∞) :
    tapeAvg μ (fun x => g x + h x) = tapeAvg μ g + tapeAvg μ h := by
  simp only [tapeAvg, mul_add, Finset.sum_add_distrib]

lemma tapeAvg_mul (μ : PMF α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    tapeAvg μ (fun x => c * g x) = c * tapeAvg μ g := by
  rw [tapeAvg, tapeAvg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma tapeAvg_congr (μ : PMF α) {g h : α → ℝ≥0∞} (hgh : ∀ x, g x = h x) :
    tapeAvg μ g = tapeAvg μ h := by rw [funext hgh]

lemma tapeAvg_mono (μ : PMF α) {g h : α → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    tapeAvg μ g ≤ tapeAvg μ h := Finset.sum_le_sum fun x _ => mul_le_mul_right (hgh x) _

lemma tapeAvg_ofReal (μ : PMF α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    tapeAvg μ (fun x => ENNReal.ofReal (f x)) = ENNReal.ofReal (pmfExp μ f) := by
  rw [tapeAvg, pmfExp, tsum_fintype, ENNReal.ofReal_sum_of_nonneg
    (fun x _ => mul_nonneg ENNReal.toReal_nonneg (hf x))]
  exact Finset.sum_congr rfl fun x _ => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top x)]

lemma tapeAvg_ite (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    tapeAvg μ (fun x => if P x then 1 else 0) = ENNReal.ofReal (pmfProb μ P) := by
  rw [pmfProb_eq_pmfExp, ← tapeAvg_ofReal _ _ (fun x => by split_ifs <;> simp)]
  exact tapeAvg_congr μ fun x => by split_ifs <;> simp

private lemma tapeAvg_swap [Fintype β] (μ : PMF α) (w : β → ℝ≥0∞) (hw : ∑ b, w b = 1)
    (swap : α × β → α × β) (hi : Function.Involutive swap)
    (hm : ∀ x, μ x.1 * w x.2 = μ (swap x).1 * w (swap x).2) (g : α → ℝ≥0∞) :
    tapeAvg μ (fun a => ∑ b, w b * g (swap (a, b)).1) = tapeAvg μ g := by
  have h : ∑ x : α × β, μ x.1 * w x.2 * g (swap x).1 =
      ∑ x : α × β, μ x.1 * w x.2 * g x.1 :=
    Fintype.sum_equiv (hi.toPerm swap) _ _ fun x => congrArg (· * g (swap x).1) (hm x)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hw, mul_one] at h
  rw [tapeAvg, tapeAvg]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  exact h

end FiniteAverage

section ProductTape

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]
  [Fintype C] [DecidableEq C]

/-- Relate a local procedure to a product space by its output law alone. -/
structure LocalTapeSpec (Φ : CSPFormula V Q C) (draw : C → CostedPMF (Bool × Assignment V Q))
    (μ : PMF (LocalSampleSpace V Q C)) (w : C → Assignment V Q → ℝ) : Prop where
  /-- Nonnegative one-coordinate weights. -/
  nonneg : ∀ c σ, 0 ≤ w c σ
  /-- Independent coordinates and an independent uniform completion. -/
  factor : ∀ ω, (μ ω).toReal =
    (∏ c, w c (ω.localAssign c)) * (Fintype.card (Assignment V Q) : ℝ)⁻¹
  /-- Distribution of the observation actually used by the program. -/
  observation : ∀ c g, costExp 0 0 (draw c) g =
    ∑ σ, ENNReal.ofReal (w c σ) * g (localObservation Φ c σ)

/-- Record the next fresh draw on a proof tape. -/
@[expose] def writeLocal (ω : LocalSampleSpace V Q C) (c : C) (σ : Assignment V Q) :
    LocalSampleSpace V Q C :=
  ⟨Function.update ω.localAssign c σ, ω.completion⟩

variable {Φ : CSPFormula V Q C} {draw : C → CostedPMF (Bool × Assignment V Q)}
  {μ : PMF (LocalSampleSpace V Q C)} {w : C → Assignment V Q → ℝ}

lemma LocalTapeSpec.reveal (h : LocalTapeSpec Φ draw μ w) (c : C)
    (g : LocalSampleSpace V Q C → ℝ≥0∞) :
    tapeAvg μ (fun ω => ∑ σ, ENNReal.ofReal (w c σ) * g (writeLocal ω c σ)) = tapeAvg μ g := by
  let swap := fun p : LocalSampleSpace V Q C × Assignment V Q =>
    (writeLocal p.1 c p.2, p.1.localAssign c)
  have hi : Function.Involutive swap := by
    rintro ⟨⟨v, τ⟩, σ⟩
    simp [swap, writeLocal]
  have hnorm := h.observation c (fun _ => 1)
  simp only [costExp_zero_const, mul_one] at hnorm
  refine tapeAvg_swap μ _ hnorm.symm swap hi (fun p => ?_) g
  obtain ⟨ω, σ⟩ := p
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (μ.apply_ne_top _) ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (μ.apply_ne_top _) ENNReal.ofReal_ne_top)).mp
  simp only [ENNReal.toReal_mul, h.factor, ENNReal.toReal_ofReal (h.nonneg c _), swap, writeLocal]
  rw [← Finset.mul_prod_erase _ (fun d => w d (ω.localAssign d)) (Finset.mem_univ c),
    ← Finset.mul_prod_erase _ (fun d => w d (Function.update ω.localAssign c σ d))
      (Finset.mem_univ c), Function.update_self]
  have he : ∏ d ∈ Finset.univ.erase c, w d (Function.update ω.localAssign c σ d) =
      ∏ d ∈ Finset.univ.erase c, w d (ω.localAssign d) :=
    Finset.prod_congr rfl fun d hd => by rw [Function.update_of_ne (Finset.mem_erase.mp hd).1]
  rw [he]
  ring

lemma LocalTapeSpec.completion (h : LocalTapeSpec Φ draw μ w) (g : Assignment V Q → ℝ≥0∞) :
    tapeAvg μ (fun ω => g ω.completion) = unifAvg g := by
  let swap := fun p : LocalSampleSpace V Q C × Assignment V Q =>
    (LocalSampleSpace.mk p.1.localAssign p.2, p.1.completion)
  have hi : Function.Involutive swap := fun _ => rfl
  have hm : ∀ x, μ x.1 * (uniformPMF (Assignment V Q)) x.2 =
      μ (swap x).1 * (uniformPMF (Assignment V Q)) (swap x).2 := by
    intro x
    have hμ : μ x.1 = μ (swap x).1 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top _) (μ.apply_ne_top _), h.factor, h.factor]
    rw [hμ, uniformPMF_apply, uniformPMF_apply]
  have hsum := tapeAvg_swap μ (uniformPMF (Assignment V Q))
    (by simpa only [tsum_fintype] using (uniformPMF (Assignment V Q)).tsum_coe) swap hi hm
    (fun ω => g ω.completion)
  simp only [swap, uniformPMF_apply, tapeAvg_const] at hsum
  exact hsum.symm

/-- Exchange the next call for the corresponding tape coordinate when the continuation ignores
that coordinate. The effective cost of the call is its own unconditional expectation. -/
lemma LocalTapeSpec.step (h : LocalTapeSpec Φ draw μ w) (a b : ℝ≥0∞) (c : C)
    (f : Bool × Assignment V Q → LocalSampleSpace V Q C → ℝ≥0∞)
    (hf : ∀ z ω σ, f z (writeLocal ω c σ) = f z ω) :
    costExp a b (draw c) (fun z => tapeAvg μ (f z)) =
      tapeAvg μ (fun ω => costExp a b (draw c) (fun _ => 0) +
        f (localObservation Φ c (ω.localAssign c)) ω) := by
  have hadd (g : Bool × Assignment V Q → ℝ≥0∞) :
      costExp a b (draw c) g =
        costExp a b (draw c) (fun _ => 0) + costExp 0 0 (draw c) g := by
    simpa only [zero_add] using costExp_add a b (draw c) (fun _ => 0) g
  rw [hadd, h.observation, tapeAvg_add, tapeAvg_const, ← h.reveal c
    (fun ω => f (localObservation Φ c (ω.localAssign c)) ω)]
  have he : ∀ (ω : LocalSampleSpace V Q C) σ, (writeLocal ω c σ).localAssign c = σ :=
    fun _ _ => Function.update_self _ _ _
  simp_rw [he, hf]
  simp only [tapeAvg, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end ProductTape

end Papers.arxiv_2608_08616
