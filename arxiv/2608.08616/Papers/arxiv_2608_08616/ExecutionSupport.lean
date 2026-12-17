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

public import Papers.arxiv_2608_08616.BiasedSamplingCore
public import Papers.arxiv_2608_08616.BudgetChoice
public import Papers.arxiv_2608_08616.LocalConditioning
public import Papers.arxiv_2608_08616.ReciprocalTestLoop

import Mathlib.Tactic.Ring

/-!
# Finite paths in the sampling algorithms

The execution support records the cost even on unlikely branches. For Algorithms 4–6 we
exhibit paths with arbitrarily many retries. In particular, a failed root proposal can take
any positive number of queries. These statements concern the joint distribution of the
answer and both costs, independently of the expectation calculations. For the interruptible
draw in Section 5.3, we also characterize the cost of a timeout at any step budget.
-/

public section

open Finset
open scoped ENNReal

namespace Papers.arxiv_2608_08616

section Paths

variable {α β : Type*}

private lemma path_pure (a : α) : ⟨a, 0, 0⟩ ∈ (costPure a).support := by
  simp [costPure]

private lemma path_add {μ : CostedPMF α} {a : α} {q t : ℕ}
    (hq ht : ℕ) (h : ⟨a, q, t⟩ ∈ μ.support) :
    ⟨a, q + hq, t + ht⟩ ∈ (addCost hq ht μ).support :=
  (PMF.mem_support_map_iff _ _ _).mpr ⟨_, h, rfl⟩

private lemma path_map {μ : CostedPMF α} {a : α} {q t : ℕ}
    (d : ℕ) (f : α → β) (h : ⟨a, q, t⟩ ∈ μ.support) :
    ⟨f a, q, t + d⟩ ∈ (costMap d f μ).support :=
  (PMF.mem_support_map_iff _ _ _).mpr ⟨_, h, rfl⟩

private lemma path_bind {μ : CostedPMF α} (K : α → CostedPMF β) {a : α} {b : β}
    {q t r u : ℕ} (h : ⟨a, q, t⟩ ∈ μ.support) (hk : ⟨b, r, u⟩ ∈ (K a).support) :
    ⟨b, r + q, u + t⟩ ∈ (costBind μ K).support :=
  (PMF.mem_support_bind_iff _ _ _).mpr ⟨_, h, path_add q t hk⟩

private lemma path_draw [Fintype α] [Nonempty α] (t : ℕ) (x : α) :
    ⟨x, 0, t⟩ ∈ (costDraw t (uniformPMF α)).support := by
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨x, ?_, rfl⟩
  simp [PMF.mem_support_iff]

private def Finishes (step : α → CostedPMF (β ⊕ α)) (x : α) (y : β) (q t : ℕ) : Prop :=
  ∃ n, ⟨some y, q, t⟩ ∈ (loopFuel step n x).support

private lemma path_finish {step : α → CostedPMF (β ⊕ α)} {x : α} {y : β} {q t : ℕ}
    (h : ⟨Sum.inl y, q, t⟩ ∈ (step x).support) : Finishes step x y q t := by
  refine ⟨1, ?_⟩
  rw [loopFuel, ← Nat.zero_add q, ← Nat.zero_add t]
  exact path_bind _ h (path_pure _)

private lemma path_continue {step : α → CostedPMF (β ⊕ α)} {x z : α} {y : β} {q t r u : ℕ}
    (h : ⟨Sum.inr z, q, t⟩ ∈ (step x).support) (h' : Finishes step z y r u) :
    Finishes step x y (r + q) (u + t) := by
  obtain ⟨n, hn⟩ := h'
  refine ⟨n + 1, ?_⟩
  rw [loopFuel]
  exact path_bind _ h hn

private lemma Finishes.support {step : α → CostedPMF (β ⊕ α)} {x : α} {y : β} {q t : ℕ}
    (h : Finishes step x y q t) (d : β) :
    ⟨y, q, t⟩ ∈ (loopPMF d step x).support := by
  obtain ⟨n, hn⟩ := h
  rw [PMF.mem_support_iff] at hn ⊢
  exact ne_of_gt (lt_of_lt_of_le (pos_of_ne_zero hn)
    ((le_iSup (fun j => loopWeight step j x ⟨y, q, t⟩) n).trans le_self_add))

/-- One successful trial after exactly n unsuccessful attempts, with both counters retained. -/
theorem rejectLoop_retry_path {μ : CostedPMF (Option α)} {x : α} {q t r u : ℕ}
    (hfail : ⟨none, q, t⟩ ∈ μ.support) (hok : ⟨some x, r, u⟩ ∈ μ.support)
    (d : α) (n : ℕ) :
    ⟨x, r + n * q, u + n * t⟩ ∈ (rejectLoop d μ).support := by
  let step := fun _ : Unit => costMap 0 (fun o => o.elim (Sum.inr ()) Sum.inl) μ
  suffices Finishes step () x (r + n * q) (u + n * t) from this.support d
  induction n with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
    exact path_finish (path_map 0 _ hok)
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc]
    exact path_continue (path_map 0 _ hfail) ih

/-- Each binary word can be generated in exactly its specified number of bit draws. -/
lemma bitWord_path {l x : ℕ} (h : x < 2 ^ l) :
    ⟨x, 0, l⟩ ∈ (bitWord l).support := by
  induction l generalizing x with
  | zero =>
    rw [pow_zero] at h
    obtain rfl : x = 0 := by omega
    exact path_pure _
  | succ l ih =>
    rw [pow_succ] at h
    let K := fun y => costMap 0 (fun b => if b then 2 ^ l + y else y) fairBit
    by_cases hx : x < 2 ^ l
    · have hp : ⟨x, 0, 1⟩ ∈ (K x).support := path_map 0 _ (path_draw 1 false)
      rw [bitWord, add_comm l]
      exact path_bind K (ih hx) hp
    · have he : 2 ^ l + (x - 2 ^ l) = x := by omega
      have hp : ⟨x, 0, 1⟩ ∈ (K (x - 2 ^ l)).support := by
        have hi : ⟨2 ^ l + (x - 2 ^ l), 0, 1⟩ ∈ (K (x - 2 ^ l)).support :=
          path_map 0 _ (path_draw 1 true)
        rwa [he] at hi
      rw [bitWord, add_comm l]
      exact path_bind K (ih (x := x - 2 ^ l) (by omega)) hp

private lemma indexTrial_paths [Fintype α]
    (h : Fintype.card α < binaryRange (Fintype.card α)) (x : α) :
    let l := Nat.clog 2 (Fintype.card α)
    ⟨none, 0, l⟩ ∈ (indexTrial α).support ∧ ⟨some x, 0, l⟩ ∈ (indexTrial α).support := by
  let l := Nat.clog 2 (Fintype.card α)
  have hn : ⟨none, 0, l⟩ ∈ (indexTrial α).support := by
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨_, bitWord_path h, ?_⟩
    simp [l]
  let i := Fintype.equivFin α x
  have hx : ⟨some x, 0, l⟩ ∈ (indexTrial α).support := by
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨_, bitWord_path (i.isLt.trans h), ?_⟩
    simp [l, i]
  exact ⟨hn, hx⟩

/-- A non-power-of-two domain permits arbitrarily many discarded binary words,
even with the returned index prescribed. -/
theorem drawFromBits_retry_path [Fintype α] [Nonempty α]
    (h : Fintype.card α < binaryRange (Fintype.card α)) (x : α) (n : ℕ) :
    let l := Nat.clog 2 (Fintype.card α)
    ⟨x, 0, l + n * l⟩ ∈ (drawFromBits α).support := by
  obtain ⟨hn, hx⟩ := indexTrial_paths h x
  simpa only [Nat.mul_zero, Nat.zero_add, drawFromBits] using
    rejectLoop_retry_path hn hx (Classical.choice inferInstance) n

end Paths

section Timeouts

namespace Budgeted

variable {α β σ : Type*}

/-- In a sequence of zero-query instructions costing at most one step, a timeout uses
the last available step, including when it occurs halfway through a binary word. -/
private def ExactUse (M : Budgeted α) (q t : ℕ) : Prop :=
  ∀ z ∈ (M.run q t).support, z.queries = 0 ∧ (z.val = none → z.steps = t)

private lemma instruction_use {d : ℕ} (hd : d ≤ 1) (f : Unit → PMF α) (q t : ℕ) :
    (instruction 0 d f).ExactUse q t := by
  intro z hz
  simp only [instruction] at hz
  split_ifs at hz with h
  · obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact ⟨rfl, by simp⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact ⟨rfl, fun _ => by dsimp only; omega⟩

private lemma bind_use {M : Budgeted α} {K : α → Budgeted β} {q t : ℕ} (a : M.ExactUse q t)
    (b : ∀ z ∈ (M.run q t).support, ∀ x, z.val = some x → (K x).ExactUse q (t - z.steps)) :
    (M.bind K).ExactUse q t := by
  intro s hs
  obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
  obtain ⟨hq, he⟩ := a z hz
  cases hx : z.val with
  | none =>
    rw [hx] at h
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    exact ⟨hq, fun _ => he hx⟩
  | some x =>
    rw [hx, hq, Nat.sub_zero] at h
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    obtain ⟨hqu, htu⟩ := b z hz x hx u hu
    exact ⟨by simp [hqu], fun hn =>
      (congrArg (· + z.steps) (htu hn)).trans (Nat.sub_add_cancel (M.bounded q t z hz).2)⟩

private lemma map_use {M : Budgeted α} {q t d : ℕ} (h : M.ExactUse q t)
    (hd : d ≤ 1) (f : α → β) : (M.map d f).ExactUse q t := by
  unfold Budgeted.map
  apply bind_use h
  intro s _ x _
  exact instruction_use hd (fun _ => PMF.pure (f x)) q (t - s.steps)

private lemma ret_use (x : α) (q t : ℕ) : (ret x).ExactUse q t :=
  instruction_use (Nat.zero_le 1) (fun _ => PMF.pure x) q t

private lemma word_use (n q t : ℕ) : (word n).ExactUse q t := by
  induction n with
  | zero => rw [word]; exact ret_use 0 q t
  | succ n ih =>
    rw [word]
    refine bind_use ih ?_
    intro z _ x _
    exact map_use (instruction_use le_rfl (fun _ => uniformPMF Bool) q (t - z.steps))
      (Nat.zero_le 1) (fun b => if b then 2 ^ n + x else x)

private lemma complete_in_support {μ : CostedPMF α} {M : Budgeted α} (h : M.Implements μ)
    {q t : ℕ} {z} (hz : z ∈ (M.run q t).support) {x} (hx : z.val = some x) :
    ⟨x, z.queries, z.steps⟩ ∈ μ.support := by
  have ht : some (⟨x, z.queries, z.steps⟩ : CostedOutcome α) ∈
      (μ.map (within q t)).support := by
    rw [← h q t]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, by simp [completed, hx]⟩
  obtain ⟨s, hs, he⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  unfold within at he
  split_ifs at he
  obtain rfl := Option.some.inj he
  exact hs

private lemma loop_use {step : σ → Budgeted (α ⊕ σ)} {q : ℕ}
    (ht : ∀ s t, (step s).ExactUse q t)
    (hp : ∀ s t, ∀ z ∈ ((step s).run q t).support, ∀ x, z.val = some x → 0 < z.steps)
    (s : σ) (t : ℕ) : (loop step s).ExactUse q t := by
  suffices ∀ n t s, t < n → (repeatFuel step n s).ExactUse q t from
    this _ _ s (Nat.lt_succ_self t)
  intro n
  induction n with
  | zero => intro t s h; omega
  | succ n ih =>
    intro t s h
    rw [repeatFuel]
    refine bind_use (ht s _) ?_
    intro z hz x he
    have hzt := ((step s).bounded q t z hz).2
    have := hp s t z hz x he
    cases x with
    | inl x => rw [Sum.elim_inl]; exact ret_use x q (t - z.steps)
    | inr w => rw [Sum.elim_inr]; exact ih _ w (by omega)

variable (α : Type*) [Fintype α]

/-- A stopped draw has consumed exactly its supplied step budget. No draw makes a query. -/
theorem fromBits_support (q t : ℕ) :
    ∀ z ∈ ((fromBits α).run q t).support, z.queries = 0 ∧ (z.val = none → z.steps = t) := by
  let f : Option α → α ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl
  let step := fun _ : Unit => (tryIndex α).map 0 f
  rw [fromBits]
  refine loop_use (step := step) (q := q) ?_ ?_ () t
  · intro _ u
    dsimp only [step]
    refine map_use ?_ (Nat.zero_le 1) f
    rw [tryIndex]
    exact map_use (word_use (Nat.clog 2 (Fintype.card α)) q u) le_rfl _
  · intro s u z hz x he
    have hh := complete_in_support ((tryIndex_implements α).map 0 f)
      (q := q) (t := u) (z := z) hz he
    obtain ⟨y, hy, h⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
    have eq := congrArg CostedOutcome.steps h
    have hw := (checkedIndexTrial_support α y hy).2
    dsimp only at eq
    omega

/-- If the binary range has unused words, every cutoff can interrupt a draw. This
includes a cutoff partway through a word or immediately before the range comparison. -/
theorem fromBits_timeout_path [Nonempty α]
    (h : Fintype.card α < binaryRange (Fintype.card α)) (q t : ℕ) :
    ⟨none, 0, t⟩ ∈ ((fromBits α).run q t).support := by
  let l := Nat.clog 2 (Fintype.card α)
  let x := Classical.choice (inferInstance : Nonempty α)
  obtain ⟨hn, hx⟩ := indexTrial_paths h x
  have hh := rejectLoop_retry_path (path_add 0 1 hn) (path_add 0 1 hx) x t
  have he : none ∈ (((fromBits α).run q t).map completed).support := by
    rw [fromBits_implements α q t]
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨_, hh, ?_⟩
    have hlt : t < l + 1 + t * (l + 1) := by rw [Nat.mul_succ]; omega
    simp [within, not_le_of_gt hlt, l]
  obtain ⟨s, hs, hnone⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  obtain ⟨hq, ht⟩ := fromBits_support α q t _ hs
  cases s with
  | mk v a b =>
    cases v with
    | none =>
      specialize ht rfl
      dsimp only at hq ht
      subst a b
      exact hs
    | some y => contradiction

end Budgeted

end Timeouts

section LocalPaths

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

private lemma path_vars (L : List V) (σ X : Assignment V Q) :
    ⟨patchAssign L.toFinset σ X, 0, L.length⟩ ∈ (drawVars L X).support := by
  induction L generalizing X with
  | nil => simpa [drawVars, costFold, patchAssign_empty] using path_pure X
  | cons v L ih =>
    have he : patchAssign (v :: L).toFinset σ X =
        patchAssign L.toFinset σ (Function.update X v (σ v)) := by
      funext w
      by_cases h : w = v
      · subst w; simp [patchAssign]
      · simp [patchAssign, h, Function.update_of_ne]
    rw [he, drawVars, costFold]
    exact path_bind _ (path_map 0 (Function.update X v) (path_draw 1 (σ v))) (ih _)

private lemma path_scope (W : Finset V) (σ X : Assignment V Q) :
    ⟨patchAssign W σ X, 0, W.card⟩ ∈ (drawVars W.toList X).support := by
  simpa only [Finset.toList_toFinset, Finset.length_toList] using path_vars W.toList σ X

lemma drawChecked_path (Φ : CSPFormula V Q C) (c : C) (σ X : Assignment V Q) :
    ⟨(Φ.violates c σ, patchAssign (Φ.vbl c) σ X), 1, 2 * (Φ.vbl c).card + 1⟩ ∈
      (drawChecked Φ c X).support := by
  let Y := patchAssign (Φ.vbl c) σ X
  have h := path_add 1 ((Φ.vbl c).card + 1) (path_pure (Φ.violates c Y))
  have h' := path_bind (fun U => costMap 0 (fun b => (b, U)) (checkConstraint Φ c U))
    (path_scope (Φ.vbl c) σ X) (path_map 0 _ h)
  have he : (Φ.vbl c).card + 1 + (Φ.vbl c).card = 2 * (Φ.vbl c).card + 1 := by omega
  simpa only [Nat.zero_add, Nat.add_zero, he, Y, drawChecked,
    violates_patchAssign_of_subset Φ (Finset.Subset.refl _)] using h'

private lemma path_local_trial (Φ : CSPFormula V Q C) {c : C} {σ : Assignment V Q}
    (h : Φ.satisfies c σ = true) (b : Bool) :
    ⟨if b then none else some (localObservation Φ c σ), 1, 2 * (Φ.vbl c).card + 2⟩ ∈
      (localExpTrial Φ c).support := by
  have hv : Φ.violates c σ = false := by simp [CSPFormula.violates, h]
  have hd := drawChecked_path Φ c σ (blankAssign V Q)
  rw [hv] at hd
  rw [localExpTrial, localObservation, hv, show 2 * (Φ.vbl c).card + 2 =
    1 + (2 * (Φ.vbl c).card + 1) by omega]
  refine path_bind _ hd ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact path_map 0 (fun x : Bool => if x then none else
    some (false, patchAssign (Φ.vbl c) σ (blankAssign V Q))) (path_draw 1 b)

/-- A satisfying configuration can be reported after any number of restarts. -/
theorem localExpPMF_retry_path (Φ : CSPFormula V Q C) {c : C} {σ : Assignment V Q}
    (h : Φ.satisfies c σ = true) (n : ℕ) :
    ⟨localObservation Φ c σ, n + 1, (n + 1) * (2 * (Φ.vbl c).card + 2)⟩ ∈
      (localExpPMF Φ c).support := by
  have hp := rejectLoop_retry_path (path_local_trial Φ h true) (path_local_trial Φ h false)
    (false, blankAssign V Q) n
  simpa only [localExpPMF, mul_one, Nat.succ_mul n, Nat.add_comm 1 n,
    Nat.add_comm (2 * (Φ.vbl c).card + 2) (n * _)] using hp

/-- On the branch returning no tree, both of the counters of the initial proposal have
unbounded support whenever a satisfying local configuration exists. -/
theorem initialPropPMF_retry_path [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) {c : C} {σ : Assignment V Q}
    (h : Φ.satisfies c σ = true) (n : ℕ) :
    ⟨none, n + 1, (n + 1) * (2 * (Φ.vbl c).card + 2) + 1⟩ ∈
      (initialPropPMF Φ 𝒞 c).support := by
  have hp := localExpPMF_retry_path Φ h n
  have hv : Φ.violates c σ = false := by simp [CSPFormula.violates, h]
  rw [localObservation, hv] at hp
  rw [initialPropPMF, lazyTreePMF, Nat.add_comm (_ * _) 1]
  conv => arg 2; arg 2; rw [← Nat.zero_add (n + 1)]
  refine path_bind _ hp ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact path_add 0 1 (path_pure (none : Option (Finset C)))

end LocalPaths

section ConditionalPaths

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

private lemma path_violation (Φ : CSPFormula V Q C) {c : C} {σ τ : Assignment V Q}
    (hs : Φ.satisfies c σ = false) (ht : Φ.satisfies c τ = true) (n : ℕ)
    (X : Assignment V Q) :
    ⟨patchAssign (Φ.vbl c) σ X, n + 1, (n + 1) * (2 * (Φ.vbl c).card + 1)⟩ ∈
      (drawViolation Φ c X).support := by
  have hv (Y : Assignment V Q) :
      ⟨if Φ.violates c Y then some (patchAssign (Φ.vbl c) Y X) else none, 1,
        2 * (Φ.vbl c).card + 1⟩ ∈ (violationTrial Φ c X).support :=
    path_map 0 (fun z : Bool × Assignment V Q => if z.1 then some z.2 else none)
      (drawChecked_path Φ c Y X)
  have hok := hv σ
  have hfail := hv τ
  simp only [CSPFormula.violates, hs, ht, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte] at hok hfail
  have hp := rejectLoop_retry_path hfail hok X n
  simpa only [drawViolation, mul_one, Nat.succ_mul n, Nat.add_comm 1 n,
    Nat.add_comm (2 * (Φ.vbl c).card + 1) (n * _)] using hp

omit [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] in
private lemma path_patch_union (S W : Finset V) (σ X : Assignment V Q) :
    patchAssign W σ (patchAssign S σ X) = patchAssign (S ∪ W) σ X := by
  funext v
  by_cases hs : v ∈ S <;> by_cases hw : v ∈ W <;> simp [patchAssign, hs, hw]

private lemma path_violations [DecidableEq C] (Φ : CSPFormula V Q C) {L : List C}
    (hl : L.Nodup) {σ τ : Assignment V Q} (hs : ∀ c ∈ L, Φ.satisfies c σ = false)
    (ht : ∀ c ∈ L, Φ.satisfies c τ = true) (n : C → ℕ) (X : Assignment V Q) :
    ⟨patchAssign (Φ.vblSet L.toFinset) σ X, ∑ c ∈ L.toFinset, (n c + 1),
      ∑ c ∈ L.toFinset, (n c + 1) * (2 * (Φ.vbl c).card + 1)⟩ ∈
      (costFold (drawViolation Φ) L X).support := by
  induction L generalizing X with
  | nil => simpa [CSPFormula.vblSet, patchAssign_empty, costFold] using path_pure X
  | cons c L ih =>
    obtain ⟨hc, hL⟩ := List.nodup_cons.mp hl
    have hne : c ∉ L.toFinset := by simpa only [List.mem_toFinset] using hc
    have h₁ := path_violation Φ (hs c List.mem_cons_self) (ht c List.mem_cons_self) (n c) X
    have h₂ := ih hL (fun d hd => hs d (List.mem_cons_of_mem c hd))
      (fun d hd => ht d (List.mem_cons_of_mem c hd)) (patchAssign (Φ.vbl c) σ X)
    have hp := path_bind (costFold (drawViolation Φ) L) h₁ h₂
    rw [path_patch_union, Nat.add_comm, Nat.add_comm (∑ d ∈ L.toFinset, _ * _)] at hp
    have hW : Φ.vblSet (insert c L.toFinset) = Φ.vbl c ∪ Φ.vblSet L.toFinset :=
      by simp [CSPFormula.vblSet]
    rw [costFold, List.toFinset_cons, hW, sum_insert hne, sum_insert hne]
    exact hp

omit [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] in
private lemma path_checks (Φ : CSPFormula V Q C) (L : List C) (X : Assignment V Q)
    (hs : ∀ c ∈ L, Φ.satisfies c X = true) :
    ⟨true, L.length, (L.map fun c => (Φ.vbl c).card + 1).sum⟩ ∈
      (checkFamily Φ L X).support := by
  induction L with
  | nil => exact path_pure true
  | cons c L ih =>
    have hv : Φ.violates c X = false := by simp [CSPFormula.violates, hs c List.mem_cons_self]
    have hc : ⟨false, 1, (Φ.vbl c).card + 1⟩ ∈ (checkConstraint Φ c X).support := by
      rw [checkConstraint, hv]
      simpa only [Nat.zero_add] using path_add 1 ((Φ.vbl c).card + 1) (path_pure false)
    have ht := ih fun d hd => hs d (List.mem_cons_of_mem c hd)
    rw [checkFamily, costFold, List.length_cons, List.map_cons, List.sum_cons,
      Nat.add_comm ((Φ.vbl c).card + 1)]
    exact path_bind _ (path_map 0 (fun b => true && !b) hc) ht

/-- With a witness of the conditioning event and one satisfying assignment for the tree,
any prescribed finite number of failed draws is possible at each tree constraint.
These paths succeed on the first boundary check. -/
theorem localCondDrawPMF_retry_path [Fintype V] [∀ v, DecidableEq (Q v)]
    [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {σ τ : Assignment V Q}
    (hE : σ ∈ treeEvent Φ 𝒞 c₀ T) (ht : τ ∈ Φ.solSet T) (n : C → ℕ) (X : Assignment V Q) :
    let F := freeOne Φ 𝒞 c₀ T
    let W := Φ.vblSet F \ Φ.vblSet T
    ⟨patchAssign (Φ.vblSet (T ∪ F)) σ X, F.card + ∑ c ∈ T, (n c + 1),
      (F.toList.map fun c => (Φ.vbl c).card + 1).sum + W.card +
        ∑ c ∈ T, (n c + 1) * (2 * (Φ.vbl c).card + 1)⟩ ∈
      (localCondDrawPMF Φ 𝒞 c₀ T X).support := by
  intro F W
  obtain ⟨hT, hF⟩ := Finset.mem_inter.mp hE
  have h₁ := path_violations Φ T.nodup_toList
    (fun c hc => (Φ.mem_allViolSet_iff T σ).mp hT c (mem_toList.mp hc))
    (fun c hc => (Φ.mem_solSet_iff T τ).mp ht c (mem_toList.mp hc)) n X
  rw [toList_toFinset] at h₁
  let Y := patchAssign (Φ.vblSet T) σ X
  let Z := patchAssign (Φ.vblSet (T ∪ F)) σ X
  have h₂ := path_scope W σ Y
  have hu : Φ.vblSet T ∪ W = Φ.vblSet (T ∪ F) := by
    simp only [W, CSPFormula.vblSet, Finset.union_biUnion]
    ext
    simp only [mem_union, mem_sdiff]
    tauto
  dsimp only [Y] at h₂
  rw [path_patch_union, hu] at h₂
  have h₃ := path_checks Φ F.toList Z fun c hc => by
    have hs := (Φ.mem_solSet_iff F σ).mp hF c (mem_toList.mp hc)
    have hsub : Φ.vbl c ⊆ Φ.vblSet (T ∪ F) :=
      fun v hv => mem_biUnion.mpr ⟨c, mem_union_right _ (mem_toList.mp hc), hv⟩
    have he := violates_patchAssign_of_subset Φ hsub σ X
    simpa only [CSPFormula.violates, hs, Bool.not_true, Bool.not_eq_false'] using he
  rw [length_toList] at h₃
  have hb := path_map 0 (fun ok : Bool => if ok then some Z else none) h₃
  let K := fun U => costMap 0 (fun ok : Bool => if ok then some U else none)
    (checkFamily Φ F.toList U)
  have ha := path_bind (fun U => costBind (drawVars W.toList U) K)
    h₁ (path_bind K h₂ hb)
  simp only [Nat.add_zero, ↓reduceIte] at ha
  let μ := localCondTrial Φ T F X
  let step := fun _ : Unit => costMap 0 (fun o => o.elim (Sum.inr ()) Sum.inl) μ
  refine Finishes.support (step := step) ?_ X
  exact path_finish (path_map 0 _ ha)

end ConditionalPaths

section WalkPaths

variable {𝒪 : CostedPMF Bool} {q t : ℕ}

private lemma path_coin_bit (h : ⟨false, q, t⟩ ∈ 𝒪.support) (b : Bool) :
    ⟨if b then Sum.inl false else Sum.inr (), q, 1 + t⟩ ∈ (coinStep 𝒪 ()).support := by
  rw [coinStep, ← Nat.zero_add q]
  refine path_bind _ h ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine path_bind _ (path_draw 1 b) ?_
  cases b <;> exact path_pure _

private lemma path_coin (h : ⟨false, q, t⟩ ∈ 𝒪.support) (n : ℕ) :
    ⟨false, (n + 1) * q, (n + 1) * (1 + t)⟩ ∈ (coinLoop 𝒪).support := by
  suffices Finishes (coinStep 𝒪) () false ((n + 1) * q) ((n + 1) * (1 + t)) from
    this.support true
  induction n with
  | zero =>
    rw [Nat.zero_add, one_mul, one_mul]
    exact path_finish (path_coin_bit h true)
  | succ n ih =>
    rw [Nat.succ_mul (n + 1), Nat.succ_mul (n + 1)]
    exact path_continue (path_coin_bit h false) ih

private lemma path_walk (h : ⟨false, q, t⟩ ∈ 𝒪.support) :
    ⟨false, q, 1 + ((1 + t) + 1)⟩ ∈ (loopPMF true (walkStep 𝒪) (1, 0)).support := by
  have h₀ : ⟨Sum.inl false, 0, 1⟩ ∈ (walkStep 𝒪 (0, 0)).support :=
    path_add 0 1 (path_pure _)
  have hc := path_coin h 0
  rw [Nat.zero_add, one_mul, one_mul] at hc
  have h₁ : ⟨Sum.inr (0, 0), q, (1 + t) + 1⟩ ∈ (walkStep 𝒪 (1, 0)).support := by
    rw [walkStep, ← Nat.zero_add q, ← Nat.zero_add (1 + t)]
    refine path_add 0 1 (path_bind _ hc ?_)
    exact path_pure _
  simpa only [Nat.zero_add] using (path_continue h₁ (path_finish h₀)).support true

/-- The first fair bit can accept before any call. On a path of repeated zero answers,
the walk can instead reject after exactly n+2 calls, paying for every answer. -/
theorem reciprocalTestCosted_retry_path (h : ⟨false, q, t⟩ ∈ 𝒪.support) (n : ℕ) :
    ⟨true, 0, 1⟩ ∈ (reciprocalTestCosted 𝒪).support ∧
    ⟨false, (n + 2) * q, (n + 2) * (t + 1) + 3⟩ ∈ (reciprocalTestCosted 𝒪).support := by
  rw [reciprocalTestCosted]
  constructor
  · exact path_bind _ (path_draw 1 true) (path_pure true)
  · rw [show (n + 2) * q = q + (n + 1) * q + 0 by ring,
      show (n + 2) * (t + 1) + 3 = 1 + (1 + t + 1) + (n + 1) * (1 + t) + 1 by ring]
    refine path_bind _ (path_draw 1 false) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine path_bind _ (path_coin h n) ?_
    exact path_walk h

private lemma path_coin_true (h : ⟨true, q, t⟩ ∈ 𝒪.support) :
    ⟨true, q, t⟩ ∈ (coinLoop 𝒪).support := by
  have hc : ⟨Sum.inl true, q, t⟩ ∈ (coinStep 𝒪 ()).support := by
    rw [coinStep, ← Nat.zero_add q, ← Nat.zero_add t]
    exact path_bind _ h (path_pure _)
  exact (path_finish hc).support true

private lemma path_walk_up (h : ⟨true, q, t⟩ ∈ 𝒪.support) (n : ℕ) :
    ⟨true, 2 * q, 2 * t + 2 * n + 5⟩ ∈ (loopPMF true (walkStep 𝒪) (3, 1)).support := by
  have hd : ⟨(0 : Fin 3), 0, 2 + n * 2⟩ ∈ (drawFromBits (Fin 3)).support := by
    have hh : Fintype.card (Fin 3) < binaryRange (Fintype.card (Fin 3)) := by
      rw [Fintype.card_fin]
      decide
    simpa only [Fintype.card_fin, show Nat.clog 2 3 = 2 by decide] using
      drawFromBits_retry_path hh 0 n
  apply Finishes.support
  apply path_finish
  have hw : walkWidth 1 = 2 := by decide
  rw [walkStep, hw, show 2 * q = (0 + 0 + q + q) + 0 by ring,
    show 2 * t + 2 * n + 5 = 0 + (2 + n * 2 + 1) + t + t + 2 by ring]
  refine path_add 0 2 (path_bind _ (path_coin_true h) ?_)
  simp only [↓reduceIte]
  refine path_bind _ (path_coin_true h) ?_
  simp only [↓reduceIte]
  exact path_bind _ (path_add 0 1 hd) (path_pure _)

/-- Three calls with a positive answer lead to the first up-step at j = 2.
A uniform draw from three indices can then pay for n discarded words before acceptance. -/
theorem reciprocalTestCosted_up_path (h : ⟨true, q, t⟩ ∈ 𝒪.support) (n : ℕ) :
    ⟨true, 3 * q, 3 * t + 2 * n + 7⟩ ∈ (reciprocalTestCosted 𝒪).support := by
  rw [reciprocalTestCosted, show 3 * q = 2 * q + 0 + q + 0 by ring,
    show 3 * t + 2 * n + 7 = 2 * t + 2 * n + 5 + 1 + t + 1 by ring]
  refine path_bind _ (path_draw 1 false) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine path_bind _ (path_coin_true h) ?_
  simp only [↓reduceIte]
  exact path_bind _ (path_draw 1 false) (path_walk_up h n)

end WalkPaths

end Papers.arxiv_2608_08616
