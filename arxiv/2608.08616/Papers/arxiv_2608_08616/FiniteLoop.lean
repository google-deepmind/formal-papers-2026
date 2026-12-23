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

import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Expected occupation of terminating finite-state loops

On a finite state space, almost-sure termination from one initial law implies finite
expected occupation from that law. Indeed, every reachable state has vanishing survival
probability, so a common finite block of passes reduces the remaining mass by half.
This lets the sampler reason solely about its actual input laws, without an extra test of
the global solution predicate in each pass.
-/

public section

open Filter Topology Finset
open scoped ENNReal

namespace Papers.arxiv_2608_08616

variable {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ : PMF α)

private lemma loopContLaw_add (m n : ℕ) (y : α) :
    loopContLaw step μ (m + n) y =
      ∑' x, loopContLaw step μ m x * loopContLaw step (PMF.pure x) n y := by
  classical
  induction n generalizing y with
  | zero =>
    simp_rw [Nat.add_zero, loopContLaw_zero, PMF.pure_apply]
    rw [tsum_eq_single y]
    · simp
    · intro x hx
      rw [ite_eq_right (Ne.symm hx), mul_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, loopContLaw_succ]
    simp_rw [ih, ← ENNReal.tsum_mul_right, loopContLaw_succ, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    exact tsum_congr fun _ => tsum_congr fun _ => mul_assoc _ _ _

lemma loopContMass_add (m n : ℕ) :
    loopContMass step μ (m + n) =
      ∑' x, loopContLaw step μ m x * loopContMass step (PMF.pure x) n := by
  simp_rw [loopContMass_eq_tsum_law, loopContLaw_add step μ m n]
  rw [tsum_comm]
  exact tsum_congr fun _ => ENNReal.tsum_mul_left

private lemma loopContMass_half_block [Finite α]
    (ht : Tendsto (loopContMass step μ) atTop (𝓝 0)) :
    ∃ n : ℕ, ∀ m, loopContMass step μ (n + m) ≤ loopContMass step μ m / 2 := by
  have hall : ∀ᶠ n : ℕ in atTop, ∀ x : α,
      (∃ j, loopContLaw step μ j x ≠ 0) → loopContMass step (PMF.pure x) n ≤ 1 / 2 := by
    refine eventually_all.mpr fun x => ?_
    by_cases hx : ∃ j, loopContLaw step μ j x ≠ 0
    · obtain ⟨j, hj⟩ := hx
      have he := (ht.comp (tendsto_add_atTop_nat j)).eventually_lt_const
        (pos_of_ne_zero (mul_ne_zero hj (ENNReal.half_pos one_ne_zero).ne'))
      filter_upwards [he] with n hn _
      rw [Function.comp_apply, add_comm, loopContMass_add] at hn
      have h := lt_of_le_of_lt (le_tsum _ x) hn
      exact le_of_not_gt fun hg => h.not_ge (mul_le_mul' le_rfl hg.le)
    · exact Eventually.of_forall fun _ h => (hx h).elim
  obtain ⟨n, hn⟩ := hall.exists
  refine ⟨n, fun m => ?_⟩
  rw [add_comm, loopContMass_add, loopContMass_eq_tsum_law, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right, ← one_div (2 : ℝ≥0∞)]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : loopContLaw step μ m x = 0
  · rw [hx, zero_mul, zero_mul]
  · exact mul_le_mul' le_rfl (hn x ⟨m, hx⟩)

/-- A finite-state loop with vanishing continuation mass has finite expected occupation. -/
theorem loopContMass_tsum_ne_top [Finite α]
    (ht : Tendsto (loopContMass step μ) atTop (𝓝 0)) :
    ∑' j, loopContMass step μ j ≠ ⊤ := by
  obtain ⟨n, hn⟩ := loopContMass_half_block step μ ht
  let f := loopContMass step μ
  have hf : ∀ j, f j ≠ ⊤ := by
    intro j
    induction j with
    | zero => simp [f, loopContMass_zero]
    | succ j ih =>
      refine ne_top_of_le_ne_top ih ?_
      dsimp only [f]
      rw [← loop_mass_conservation step μ j]
      exact le_add_self
  let S := fun m => ∑ j ∈ range m, f j
  have hS : ∀ m, S m ≠ ⊤ := fun _ => ENNReal.sum_ne_top.mpr fun j _ => hf j
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hS n, hS n⟩)
    (ENNReal.tsum_le_of_sum_range_le fun m => ?_)
  have h : S m ≤ S n + S m / 2 := by
    calc S m
        ≤ S (n + m) := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun _ _ _ => zero_le)
      _ = S n + ∑ j ∈ range m, f (n + j) := sum_range_add f n m
      _ ≤ S n + ∑ j ∈ range m, f j / 2 := add_le_add_right (sum_le_sum fun j _ => hn j) _
      _ = S n + S m / 2 := by simp only [div_eq_mul_inv, Finset.sum_mul, S]
  have hhalf : S m / 2 ≤ S n := by
    apply (ENNReal.add_le_add_iff_right
      (ENNReal.div_ne_top (hS m) (by norm_num : (2 : ℝ≥0∞) ≠ 0))).mp
    rwa [ENNReal.add_halves]
  exact h.trans (add_le_add_right hhalf _)

/-! ### Finite costs of completed paths

Off the invariant input law, some states may admit no returning path. For the proof only,
stop immediately on reaching any such state. This bounds the mass of each returning
execution and makes a uniform finite-block contraction available. -/

private lemma survival_le_one (n : ℕ) : loopContMass step μ n ≤ 1 :=
  (loopContMass_antitone step μ (Nat.zero_le n)).trans_eq (loopContMass_zero step μ)

private def canExit (x : α) : Prop :=
  ∃ n, loopContMass step (PMF.pure x) n < 1

private lemma cont_one (x y : α) :
    loopContLaw step (PMF.pure x) 1 y = stepContProb step x y := by
  classical
  rw [loopContLaw_succ]
  simp only [loopContLaw_zero, PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]

private lemma exit_of_return {x y : α} {q t : ℕ}
    (hw : step x ⟨Sum.inl y, q, t⟩ ≠ 0) : canExit step x := by
  classical
  have h : stepRetProb step x y ≠ 0 := by
    intro h
    exact hw (tsum_eq_zero_iff.mp h (q, t))
  have hr : (∑' z, loopRetWeight step (PMF.pure x) 0 z) ≠ 0 := by
    intro hz
    have hzero : loopRetLaw step (PMF.pure x) 0 y = 0 :=
      tsum_eq_zero_iff.mpr fun _ => tsum_eq_zero_iff.mp hz _
    rw [loopRetLaw_eq] at hzero
    have hxy := tsum_eq_zero_iff.mp hzero x
    rw [loopContLaw_zero, PMF.pure_apply_self, one_mul] at hxy
    exact h hxy
  refine ⟨1, lt_of_le_of_ne (survival_le_one step _ _) fun he => ?_⟩
  have hc := loop_mass_conservation step (PMF.pure x) 0
  rw [he, loopContMass_zero] at hc
  exact hr ((ENNReal.add_left_inj ENNReal.one_ne_top).mp (hc.trans (zero_add _).symm))

private lemma exit_of_continue {x y : α} {q t : ℕ}
    (hw : step x ⟨Sum.inr y, q, t⟩ ≠ 0) (hy : canExit step y) : canExit step x := by
  obtain ⟨n, hn⟩ := hy
  let p := loopContLaw step (PMF.pure x) 1
  have hsum : ∑' a, p a ≤ 1 := by
    rw [← loopContMass_eq_tsum_law]; exact survival_le_one _ _ _
  have hp : p y ≠ 0 := by
    dsimp only [p]
    rw [cont_one, stepContProb]
    intro h
    exact hw (tsum_eq_zero_iff.mp h (q, t))
  have hp' := ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum p y).trans hsum)
  refine ⟨1 + n, ?_⟩
  have hl := ne_top_of_le_ne_top ENNReal.one_ne_top
    (survival_le_one step (PMF.pure x) (1 + n))
  rw [loopContMass_add] at hl ⊢
  refine lt_of_lt_of_le (ENNReal.tsum_lt_tsum (i := y) hl (fun z => ?_) ?_) hsum
  · exact (mul_le_mul' le_rfl (survival_le_one step (PMF.pure z) n)).trans_eq (mul_one _)
  · exact (ENNReal.mul_lt_mul_right hp hp' hn).trans_eq (mul_one _)

open scoped Classical in
private noncomputable def stopStuck (x : α) : CostedPMF (α ⊕ α) :=
  if canExit step x then step x else costPure (Sum.inl x)

private lemma survival_stopStuck_le (n : ℕ) :
    loopContMass (stopStuck step) μ n ≤ loopContMass step μ n := by
  classical
  have hc (x y : α) : stepContProb (stopStuck step) x y ≤ stepContProb step x y := by
    unfold stepContProb stopStuck
    split
    · exact le_rfl
    · simp [costPure, PMF.pure_apply]
  have hd (j : ℕ) (x : α) :
      loopContLaw (stopStuck step) μ j x ≤ loopContLaw step μ j x := by
    induction j generalizing x with
    | zero => simp only [loopContLaw_zero, le_refl]
    | succ j ih =>
      rw [loopContLaw_succ, loopContLaw_succ]
      exact tsum_le_tsum fun z => mul_le_mul' (ih z) (hc z x)
  rw [loopContMass_eq_tsum_law, loopContMass_eq_tsum_law]
  exact tsum_le_tsum (hd n)

private lemma canExit_stopStuck (x : α) : canExit (stopStuck step) x := by
  classical
  by_cases hx : canExit step x
  · obtain ⟨n, hn⟩ := hx
    exact ⟨n, lt_of_le_of_lt (survival_stopStuck_le step _ _) hn⟩
  · apply exit_of_return (y := x) (q := 0) (t := 0)
    simp [stopStuck, hx, costPure]

private lemma terminates_of_canExit [Finite α] (x : α) (h : ∀ y, canExit step y) :
    Tendsto (loopContMass step (PMF.pure x)) atTop (𝓝 0) := by
  classical
  let := Fintype.ofFinite α
  have hall : ∀ᶠ n : ℕ in atTop, ∀ y, loopContMass step (PMF.pure y) n < 1 := by
    refine eventually_all.mpr fun y => ?_
    obtain ⟨n, hn⟩ := h y
    filter_upwards [eventually_ge_atTop n] with m hm
    exact lt_of_le_of_lt (loopContMass_antitone step _ hm) hn
  obtain ⟨n, hn⟩ := hall.exists
  obtain ⟨w, _, hw⟩ := univ.exists_max_image
    (fun y => loopContMass step (PMF.pure y) n) ⟨x, mem_univ _⟩
  let f := loopContMass step (PMF.pure x)
  let r := loopContMass step (PMF.pure w) n
  have hd (j : ℕ) : f (n * j) ≤ r ^ j := by
    induction j with
    | zero => simp [f, loopContMass_zero]
    | succ j ih =>
      rw [Nat.mul_succ, pow_succ]
      refine le_trans ?_ (mul_le_mul' ih le_rfl)
      dsimp only [f]
      rw [loopContMass_add, loopContMass_eq_tsum_law, ← ENNReal.tsum_mul_right]
      exact tsum_le_tsum fun z => mul_le_mul' le_rfl (hw z (mem_univ z))
  have hi : ⨅ n, f n = 0 := by
    refine le_bot_iff.mp (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (hn w))
      (Eventually.of_forall fun j => ?_))
    exact (iInf_le f _).trans (hd j)
  exact hi ▸ tendsto_atTop_iInf (loopContMass_antitone step (PMF.pure x))

private lemma stopStuck_cont (n : ℕ) (s : CostedOutcome α) (hs : canExit step s.val) :
    loopContPMF step μ n (some s) ≤ loopContPMF (stopStuck step) μ n (some s) := by
  classical
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [loopContPMF, loopContPMF, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun st => ?_
    cases st with
    | none => simp
    | some a =>
      simp only
      by_cases ha : canExit step a.val
      · rw [show stopStuck step a.val = step a.val by simp [stopStuck, ha]]
        exact mul_le_mul' (ih a ha) le_rfl
      · rw [PMF.map_apply]
        refine le_trans (le_of_eq ?_) zero_le
        rw [mul_eq_zero]
        right
        refine tsum_eq_zero_iff.mpr ?_
        rintro ⟨r, q, t⟩
        cases r with
        | inl _ => simp
        | inr y =>
          simp only [Option.some.injEq]
          split
          · rename_i he
            have hy : s.val = y := congrArg CostedOutcome.val he
            exact by_contra fun hw => ha (exit_of_continue step hw (hy ▸ hs))
          · rfl

private lemma stopStuck_return (n : ℕ) (z : CostedOutcome α) :
    loopRetWeight step μ n z ≤ loopRetWeight (stopStuck step) μ n z := by
  classical
  unfold loopRetWeight
  refine tsum_le_tsum fun st => ?_
  cases st with
  | none => simp
  | some a =>
    simp only
    by_cases ha : canExit step a.val
    · rw [show stopStuck step a.val = step a.val by simp [stopStuck, ha]]
      exact mul_le_mul' (stopStuck_cont step μ n a ha) le_rfl
    · refine le_trans (le_of_eq ?_) zero_le
      rw [mul_eq_zero]
      right
      refine tsum_eq_zero_iff.mpr ?_
      rintro ⟨r, q, t⟩
      cases r with
      | inl y =>
        have hw : step a.val ⟨Sum.inl y, q, t⟩ = 0 :=
          by_contra fun hw => ha (exit_of_return step hw)
        rw [hw, zero_mul]
      | inr _ => simp

/-- Even for an arbitrary starting state, the sum of the costs of the finite executions
weighted by their probabilities is finite. On a terminating input these are all the costs. -/
theorem iterLoopOrPure_hasFiniteCost [Finite α] (x : α)
    (hstep : ∀ y, HasFiniteCost (step y)) :
    HasFiniteCost (iterLoopOrPure step (PMF.pure x) x) := by
  classical
  have ht := terminates_of_canExit (stopStuck step) x (canExit_stopStuck step)
  have hc : ∀ y, HasFiniteCost (stopStuck step y) := by
    intro y
    unfold stopStuck
    split
    · exact hstep _
    · exact costPure_hasFiniteCost _
  let p := iterLoopOrPure step (PMF.pure x) x
  let r := iterLoopPMF (stopStuck step) (PMF.pure x) ht
  have hf : HasFiniteCost r := iterLoopPMF_hasFiniteCost_of_contMass_tsum _ x ht
    (loopContMass_tsum_ne_top _ _ ht) hc
  have hle (z : CostedOutcome α) (hz : z ≠ ⟨x, 0, 0⟩) : p z ≤ r z := by
    have hp : p z = (∑' j, loopRetWeight step (PMF.pure x) j z) +
        if z = ⟨x, 0, 0⟩ then ⨅ n, loopContMass step (PMF.pure x) n else 0 := rfl
    rw [hp, ite_eq_right hz, add_zero]
    exact tsum_le_tsum fun j => stopStuck_return step (PMF.pure x) j z
  have hb (f : CostedOutcome α → ℕ) (h0 : f ⟨x, 0, 0⟩ = 0)
      (hs : Summable (fun z => (r z).toReal * (f z : ℝ))) :
      Summable (fun z => (p z).toReal * (f z : ℝ)) := by
    refine hs.of_nonneg_of_le (fun z => by positivity) fun z => ?_
    by_cases hz : z = ⟨x, 0, 0⟩
    · simp only [hz, h0, Nat.cast_zero, mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (r.apply_ne_top z) (hle z hz))
        (Nat.cast_nonneg _)
  exact ⟨hb _ rfl hf.summable_queries, hb _ rfl hf.summable_steps⟩

end Papers.arxiv_2608_08616
