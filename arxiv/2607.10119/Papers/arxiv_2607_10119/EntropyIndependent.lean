module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.EntropyGluing
public import Papers.arxiv_2607_10119.EntropyPushforward

import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An entropy inequality for independent revealed statistics

Averaging out an independent statistic can only reduce the entropy in the retained
statistic. The conditional version is used for the graph attachment steps.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (bind_map_prodMk_apply)

variable {Ω B D : Type*} [Fintype Ω] [Fintype B] [Fintype D]

private noncomputable abbrev pairLaw (p : PMF B) (q : PMF D) : PMF (B × D) :=
  p.bind fun b ↦ q.map fun d ↦ (b, d)

omit [Fintype Ω] in
private theorem expectation_pairLaw (p : PMF B) (q : PMF D) (f : B × D → ℝ) :
    expectation (pairLaw p q) f = expectation p (fun b ↦ expectation q (fun d ↦ f (b, d))) := by
  unfold expectation
  rw [Fintype.sum_prod_type]
  simp only [bind_map_prodMk_apply, ENNReal.toReal_mul, mul_assoc, Finset.mul_sum]

omit [Fintype Ω] in
private theorem expectation_pairLaw_swap (p : PMF B) (q : PMF D) (f : B × D → ℝ) :
    expectation (pairLaw p q) f = expectation q (fun d ↦ expectation p (fun b ↦ f (b, d))) := by
  rw [expectation_pairLaw]
  unfold expectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

omit [Fintype Ω] in
private theorem fiberSum_pairLaw_fst (p : PMF B) (q : PMF D) (f : B × D → ℝ) (b : B) :
    fiberSum (pairLaw p q) Prod.fst b f =
      (p b).toReal * expectation q (fun d ↦ f (b, d)) := by
  classical
  rw [fiberSum_eq_expectation, expectation_pairLaw]
  unfold expectation
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype Ω] in
private theorem fiberSum_pairLaw_snd (p : PMF B) (q : PMF D) (f : B × D → ℝ) (d : D) :
    fiberSum (pairLaw p q) Prod.snd d f =
      (q d).toReal * expectation p (fun b ↦ f (b, d)) := by
  classical
  rw [fiberSum_eq_expectation, expectation_pairLaw_swap]
  unfold expectation
  rw [Finset.sum_eq_single d]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype Ω] in
private theorem conditionalExpectation_pairLaw_fst (p : PMF B) (q : PMF D) (f : B × D → ℝ)
    (x : B × D) (hx : 0 < (p x.1).toReal) :
    conditionalExpectation (pairLaw p q) Prod.fst f x = expectation q (fun d ↦ f (x.1, d)) := by
  have hMass : fiberMass (pairLaw p q) Prod.fst x.1 = (p x.1).toReal := by
    simpa only [fiberSum, fiberMass, expectation, mul_one, sum_pmf_toReal] using
      fiberSum_pairLaw_fst p q (fun _ ↦ 1) x.1
  rw [conditionalExpectation_eq_div, fiberSum_pairLaw_fst, hMass, mul_div_cancel_left₀ _ hx.ne']

omit [Fintype Ω] in
private theorem conditionalExpectation_pairLaw_snd (p : PMF B) (q : PMF D) (f : B × D → ℝ)
    (x : B × D) (hx : 0 < (q x.2).toReal) :
    conditionalExpectation (pairLaw p q) Prod.snd f x = expectation p (fun b ↦ f (b, x.2)) := by
  have hMass : fiberMass (pairLaw p q) Prod.snd x.2 = (q x.2).toReal := by
    simpa only [fiberSum, fiberMass, expectation, mul_one, sum_pmf_toReal] using
      fiberSum_pairLaw_snd p q (fun _ ↦ 1) x.2
  rw [conditionalExpectation_eq_div, fiberSum_pairLaw_snd, hMass, mul_div_cancel_left₀ _ hx.ne']

omit [Fintype Ω] in
private theorem expectedConditionalEntropy_pairLaw_snd (p : PMF B) (q : PMF D) (f : B × D → ℝ) :
    expectedConditionalEntropy (pairLaw p q) Prod.snd f =
      ∑ d, (q d).toReal * entropy p (fun b ↦ f (b, d)) := by
  rw [expectedConditionalEntropy, expectation_pairLaw_swap]
  unfold expectation
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rcases (show 0 ≤ (q d).toReal from ENNReal.toReal_nonneg).eq_or_lt with h | h
  · simp only [← h, zero_mul]
  · have hCE (b : B) : conditionalEntropy (pairLaw p q) Prod.snd f (b, d) =
        entropy p (fun b ↦ f (b, d)) := by
      unfold conditionalEntropy entropy
      rw [conditionalExpectation_pairLaw_snd p q _ (b, d) h,
        conditionalExpectation_pairLaw_snd p q _ (b, d) h]
    simp only [hCE, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

variable (μ : PMF Ω)

omit [Fintype B] [Fintype D] in
/-- Under independence of the two statistics, the entropy in the base
conditional expectation is bounded by the entropy remaining when the local
statistic is revealed from the joint conditional expectation. -/
theorem entropy_base_le_conditionalEntropy_independent [Finite B] [Finite D]
    (hμ : ∀ x, 0 < (μ x).toReal) (base : Ω → B) (obs : Ω → D)
    (localLaw : PMF D)
    (hind : μ.map (fun x ↦ (base x, obs x)) =
      (μ.map base).bind (fun b ↦ localLaw.map (fun d ↦ (b, d))))
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    entropy μ (conditionalExpectation μ base f) ≤
      expectedConditionalEntropy μ obs (conditionalExpectation μ (fun x ↦ (base x, obs x)) f) := by
  let : Fintype B := Fintype.ofFinite B
  let : Fintype D := Fintype.ofFinite D
  let joint (x : Ω) := (base x, obs x)
  let signal (x : B × D) := fiberSum μ joint x f / fiberMass μ joint x
  let p := μ.map base
  let q := localLaw
  have hsignal (x : Ω) : conditionalExpectation μ joint f x = signal (joint x) :=
    conditionalExpectation_eq_div μ joint f x
  have hNonneg (z : B × D) : 0 ≤ signal z := by
    apply div_nonneg _ (fiberMass_nonneg μ joint z)
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf x)
  have hBase (x : Ω) :
      conditionalExpectation μ base f x = expectation q (fun d ↦ signal (base x, d)) := by
    rw [← conditionalExpectation_tower μ base joint
      (fun {_ _} h ↦ congrArg Prod.fst h) f,
      show conditionalExpectation μ joint f = _ from funext hsignal]
    change conditionalExpectation μ (fun y ↦ (joint y).1)
      (fun y ↦ signal (joint y)) x = _
    rw [← conditionalExpectation_pmf_map μ joint Prod.fst signal x, hind]
    apply conditionalExpectation_pairLaw_fst
    rw [pmf_map_toReal_eq_fiberMass]
    exact fiberMass_pos μ base (hμ x)
  calc
    _ = entropy p (fun b ↦ expectation q (fun d ↦ signal (b, d))) := by
      rw [entropy_pmf_map, show conditionalExpectation μ base f = _ from funext hBase]
    _ ≤ ∑ d, (q d).toReal * entropy p (fun b ↦ signal (b, d)) :=
      entropy_weighted_sum_le p (fun d ↦ (q d).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
        (fun d b ↦ signal (b, d)) (fun d b ↦ hNonneg (b, d))
    _ = expectedConditionalEntropy (μ.map joint) Prod.snd signal := by
      rw [hind, expectedConditionalEntropy_pairLaw_snd]
    _ = _ := by
      rw [expectedConditionalEntropy_pmf_map]
      congr 1
      exact (funext hsignal).symm

end

end Papers.arxiv_2607_10119
