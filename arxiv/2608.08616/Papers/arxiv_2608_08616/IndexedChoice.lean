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

public import Papers.arxiv_2608_08616.ConstraintOps
public import Papers.arxiv_2608_08616.TimeRefinement
public import Papers.arxiv_2608_08616.UniformBits

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Indexed choices, with a cost comparison on every event

Each attempt reads a word and tests whether it is in range. The test is charged even
on a singleton domain, so a bounded runner can also interrupt between attempts.
The argument below bounds the cost of all paths ending in any chosen set of indices.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2608_08616

variable {α : Type*}

lemma weightedWork_fixed (a b : ℝ≥0∞) (μ : CostedPMF α) {t : ℕ}
    (h : ∀ z ∈ μ.support, z.queries = 0 ∧ z.steps = t) (g : α → ℝ≥0∞) :
    weightedWork a b μ g = (b * t) * costExp 0 0 μ g := by
  rw [weightedWork, costExp, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  by_cases hz : μ z = 0
  · simp only [hz, zero_mul, mul_zero]
  obtain ⟨hq, ht⟩ := h z hz
  rw [hq, ht, Nat.cast_zero]
  ring

/-- If every attempt uses the same time and no queries, charging only the paths
that eventually return a particular value costs at most the usual geometric factor
times the probability of that value. -/
theorem weightedWork_reject (a b : ℝ≥0∞) (x : α) (μ : CostedPMF (Option α)) {t : ℕ}
    (h : ∀ z ∈ μ.support, z.queries = 0 ∧ z.steps = t)
    (hp : trialSuccess μ ≠ 0) (g : α → ℝ≥0∞) :
    weightedWork a b (rejectLoop x μ) g ≤
      (b * t * costExp 0 0 (rejectLoop x μ) g) / trialSuccess μ := by
  let step := fun _ : Unit => costMap 0 (fun o => o.elim (Sum.inr ()) Sum.inl) μ
  let L := costExp 0 0 (rejectLoop x μ) g
  let B := b * t * L / trialSuccess μ
  let G := fun o : Option α => o.elim 0 g
  have h0 : ∀ z ∈ (step ()).support, z.queries = 0 ∧ z.steps = t := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact h w hw
  have hl : L = costExp 0 0 μ G / trialSuccess μ := costExp_rejectLoop 0 0 x hp g
  have hL : costExp 0 0 (step ()) (Sum.elim g (fun _ => L)) = L := by
    dsimp only [step]
    rw [costExp_trial_step, hl]
    exact trial_fixedPoint hp _
  have hB : b * t * L + costExp 0 0 (step ()) (Sum.elim (fun _ => 0) (fun _ => B)) = B := by
    dsimp only [step]
    rw [costExp_trial_step]
    have hzero : costExp 0 0 μ (fun o => o.elim 0 fun _ => 0) = 0 :=
      (costExp_congr _ _ _ fun o => by cases o <;> rfl).trans (costExp_zero_const 0 μ)
    rw [hzero, zero_add]
    exact trial_fixedPoint hp _
  have hf (n : ℕ) : costExp 0 0 (loopFuel step n ()) G ≤ L ∧
      weightedWork a b (loopFuel step n ()) G ≤ B := by
    induction n with
    | zero =>
      rw [loopFuel, costExp_costPure, weightedWork_pure]
      exact ⟨zero_le, zero_le⟩
    | succ n ih =>
      constructor
      · rw [costExp_loopFuel_succ]
        exact (costExp_mono _ _ _ (h := Sum.elim g (fun _ => L)) fun y =>
          by cases y with
             | inl _ => exact le_rfl
             | inr _ => exact ih.1).trans_eq hL
      · rw [loopFuel, weightedWork_bind, weightedWork_fixed a b (step ()) h0]
        refine le_trans ?_ hB.le
        refine add_le_add (mul_le_mul' le_rfl (le_trans ?_ hL.le)) ?_
        · refine costExp_mono _ _ _ fun y => ?_
          cases y with
          | inl _ => exact (costExp_costPure _ _ _ _).le
          | inr _ => exact ih.1
        · refine costExp_mono _ _ _ fun y => ?_
          cases y with
          | inl _ => exact (weightedWork_pure _ _ _ _).le
          | inr _ => exact ih.2
  rw [rejectLoop, weightedWork_loop]
  exact iSup_le fun n => (hf n).2

/-- All bits used to generate a word are retained in its step count. -/
lemma bitWord_support (l : ℕ) : ∀ z ∈ (bitWord l).support, z.queries = 0 ∧ z.steps = l := by
  induction l with
  | zero =>
    intro z hz
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact ⟨rfl, rfl⟩
  | succ l ih =>
    intro z hz
    obtain ⟨s, hs, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
    obtain ⟨hq, ht⟩ := ih s hs
    simp [hq, ht, Nat.add_comm]

variable (α : Type*) [Fintype α]

/-- Draw the word and charge the subsequent range test on every attempt. -/
@[expose] noncomputable def checkedIndexTrial : CostedPMF (Option α) :=
  addCost 0 1 (indexTrial α)

lemma checkedIndexTrial_support :
    ∀ z ∈ (checkedIndexTrial α).support,
      z.queries = 0 ∧ z.steps = Nat.clog 2 (Fintype.card α) + 1 := by
  intro z hz
  obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  obtain ⟨hq, ht⟩ := bitWord_support _ u hu
  simp [hq, ht]

lemma checkedIndexTrial_success :
    trialSuccess (checkedIndexTrial α) = trialSuccess (indexTrial α) := by
  simp only [trialSuccess, checkedIndexTrial, costExp_addCost, zero_mul, zero_add]

variable [Nonempty α]

/-- Exact random choice with both bits and every comparison charged. -/
@[expose] noncomputable def chooseIndex : CostedPMF α :=
  rejectLoop (Classical.choice inferInstance) (checkedIndexTrial α)

lemma checkedIndexTrial_pos : trialSuccess (checkedIndexTrial α) ≠ 0 :=
  (checkedIndexTrial_success α).trans_ne (indexTrial_pos α)

theorem chooseIndex_refines {F : ℕ} (hF : 2 * (Nat.clog 2 (Fintype.card α) + 1) ≤ F) :
    TimeRefinement F (costDraw 1 (uniformPMF α)) (chooseIndex α) := by
  have hl (g : α → ℝ≥0∞) :
      costExp 0 0 (chooseIndex α) g = costExp 0 0 (costDraw 1 (uniformPMF α)) g := by
    rw [costExp_costDraw, zero_mul, zero_add, ← drawFromBits_law, chooseIndex, drawFromBits,
      costExp_rejectLoop 0 0 _ (checkedIndexTrial_pos α), checkedIndexTrial_success,
      costExp_rejectLoop 0 0 _ (indexTrial_pos α), checkedIndexTrial, costExp_addCost]
    simp only [zero_mul, zero_add]
  refine ⟨hl, fun a b g => ?_⟩
  have hs : ∀ z ∈ (costDraw 1 (uniformPMF α)).support, z.queries = 0 ∧ z.steps = 1 := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact ⟨rfl, rfl⟩
  refine (weightedWork_reject a b _ _ (checkedIndexTrial_support α)
    (checkedIndexTrial_pos α) g).trans ?_
  rw [weightedWork_fixed a _ _ hs, Nat.cast_one, mul_one, ← hl, checkedIndexTrial_success,
    ENNReal.div_le_iff (indexTrial_pos α)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (trialSuccess_le_one _))]
  have hf : (↑(Nat.clog 2 (Fintype.card α) + 1 : ℕ) : ℝ≥0∞) ≤
      (F : ℝ≥0∞) * trialSuccess (indexTrial α) := by
    refine le_trans ?_ (mul_le_mul' (Nat.cast_le.mpr hF) (indexTrial_half α))
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm 2, mul_assoc, one_div,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  rw [mul_right_comm _ _ (trialSuccess _), mul_assoc b (F : ℝ≥0∞)]
  exact mul_le_mul' (mul_le_mul' le_rfl hf) le_rfl

/-- The cost multiplier for choices from at most q elements. -/
@[expose] def indexFactor (q : ℕ) : ℕ := 2 * (Nat.clog 2 q + 1)

lemma one_le_indexFactor (q : ℕ) : 1 ≤ indexFactor q := by unfold indexFactor; omega

lemma TimeRefinement.fold {ι σ : Type*} {F : ℕ} {f g : ι → σ → CostedPMF σ}
    (L : List ι) (X : σ) (h : ∀ i ∈ L, ∀ x, TimeRefinement F (f i x) (g i x)) :
    TimeRefinement F (costFold f L X) (costFold g L X) := by
  induction L generalizing X with
  | nil => exact .pure _ _
  | cons i L ih =>
    exact (h i List.mem_cons_self X).bind fun x =>
      ih x (fun j hj => h j (List.mem_cons_of_mem _ hj))

variable {V : Type*} {Q : V → Type*} [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

/-- Draw the coordinates one at a time using fair bits, counting each range test. -/
@[expose] noncomputable def drawVarsBits (L : List V) (X : Assignment V Q) :
    CostedPMF (Assignment V Q) :=
  costFold (fun v Y => costMap 0 (Function.update Y v) (chooseIndex (Q v))) L X

/-- The cost guarantee holds even after restricting to an arbitrary output event. -/
theorem drawVarsBits_spec (L : List V) (X : Assignment V Q) {q : ℕ}
    (hq : ∀ v ∈ L, Fintype.card (Q v) ≤ q) :
    TimeRefinement (indexFactor q) (drawVars L X) (drawVarsBits L X) := by
  rw [drawVars, drawVarsBits]
  refine .fold _ _ fun v hv Y => ?_
  exact (chooseIndex_refines _ (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.clog_mono_right 2 (hq v hv)) 1))).map (one_le_indexFactor q) _ _

end Papers.arxiv_2608_08616
