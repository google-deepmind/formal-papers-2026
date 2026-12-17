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

public import Papers.arxiv_2608_08616.UpdatePassCore

/-!
# Agreement of the two descriptions of a loop

The transport proof of Algorithm 4 tracks the mass entering each pass. For the
comparison of two implementations we use the finite-horizon description instead.
The two descriptions agree on every result with its two accumulated costs. Even
the residual probabilities of nontermination agree.
-/

public section

open Finset
open scoped ENNReal

namespace Papers.arxiv_2608_08616

variable {α : Type*} (step : α → CostedPMF (α ⊕ α))

open scoped Classical in
private noncomputable def returnsIn (n : ℕ) (z : CostedOutcome α) :
    Option (CostedOutcome α) → ℝ≥0∞
  | none => 0
  | some s =>
    ∑' w, loopFuel step n s.val w *
      match w.val with
      | none => 0
      | some y =>
        if CostedOutcome.mk y (s.queries + w.queries) (s.steps + w.steps) = z then 1 else 0

private lemma returnsIn_succ (μ : PMF α) (j n : ℕ) (z : CostedOutcome α) :
    ∑' st, loopContPMF step μ j st * returnsIn step (n + 1) z st =
      (∑' st, loopContPMF step μ (j + 1) st * returnsIn step n z st) +
        loopRetWeight step μ j z := by
  classical
  rw [loopContPMF, tsum_bind_mul, loopRetWeight, ← tsum_add]
  refine tsum_congr fun st => ?_
  cases st with
  | none => simp only [returnsIn, tsum_pure_mul, mul_zero, add_zero]
  | some s =>
    rw [returnsIn, loopFuel, costBind, tsum_bind_mul, tsum_map_mul, ← mul_add, ← tsum_add]
    congr 1
    refine tsum_congr fun w => ?_
    rw [addCost, tsum_map_mul]
    cases hw : w.val with
    | inl y => simp only [costPure, tsum_pure_mul, returnsIn, mul_zero, zero_add]
    | inr x => simp only [returnsIn, mul_zero, add_zero, Nat.add_assoc, Nat.add_comm w.queries,
        Nat.add_comm w.steps]

private lemma returnsIn_range (μ : PMF α) (j n : ℕ) (z : CostedOutcome α) :
    ∑' st, loopContPMF step μ j st * returnsIn step n z st =
      ∑ i ∈ range n, loopRetWeight step μ (j + i) z := by
  induction n generalizing j with
  | zero =>
    rw [range_zero, sum_empty]
    refine (tsum_congr (g := fun _ => (0 : ℝ≥0∞)) fun st => ?_).trans tsum_zero
    cases st <;> simp [returnsIn, loopFuel, costPure]
  | succ n ih =>
    rw [returnsIn_succ, ih, sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- Sum over the possible first returning passes. The counters on a completed
trajectory are exactly those recorded by the bounded-horizon program. -/
lemma loopWeight_eq_sum (x : α) (n : ℕ) (z : CostedOutcome α) :
    loopWeight step n x z = ∑ i ∈ range n, loopRetWeight step (PMF.pure x) i z := by
  classical
  have h := returnsIn_range step (PMF.pure x) 0 n z
  simp only [loopContPMF, PMF.pure_map, tsum_pure_mul, returnsIn, Nat.zero_add] at h
  rw [← h]
  have he (w : CostedOutcome (Option α)) :
      (match w.val with
      | none => (0 : ℝ≥0∞)
      | some y => if CostedOutcome.mk y w.queries w.steps = z then 1 else 0) =
      if w = ⟨some z.val, z.queries, z.steps⟩ then 1 else 0 := by
    rcases w with ⟨_ | y, q, t⟩ <;> cases z <;> simp
  simp_rw [he, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  rfl

lemma loopContMass_eq_running (x : α) (n : ℕ) :
    loopContMass step (PMF.pure x) n = loopRunning step n x := by
  have h := tsum_loopWeight_add_running step n x
  simp_rw [loopWeight_eq_sum] at h
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable] at h
  have h' := loop_mass_sum_range step (PMF.pure x) n
  exact (ENNReal.add_right_inj (ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_self_add.trans h.le))).mp (h'.trans h.symm)

/-- The same joint probability law, including the default in the nonterminating case. -/
theorem iterLoopOrPure_eq_loopPMF (x d : α) :
    iterLoopOrPure step (PMF.pure x) d = loopPMF d step x := by
  classical
  refine PMF.ext fun z => ?_
  simp only [iterLoopOrPure, loopPMF, ENNReal.tsum_eq_iSup_nat, loopWeight_eq_sum,
    loopContMass_eq_running]

end Papers.arxiv_2608_08616
