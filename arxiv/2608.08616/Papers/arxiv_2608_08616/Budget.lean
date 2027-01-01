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

public import Papers.arxiv_2608_08616.CostedPMF

/-!
# Interruptible oracle programs for Section 5.3

A program receives two remaining budgets. It either returns a result or reports exhaustion.
Both outcomes carry the work actually done. Sequential composition never starts the next
instruction after an exhaustion signal. A primitive checks that it can finish before it
draws a random value or calls an oracle.

The comparison with the unrestricted program forgets just the cost of an interrupted run.
On successful runs the joint distribution of result, queries, and steps is preserved exactly.
-/

public section

namespace Papers.arxiv_2608_08616

/-- A program with a separate oracle budget and step budget. -/
structure Budgeted (α : Type*) where
  /-- Execute until completion or the first instruction that would exceed a budget. -/
  run : ℕ → ℕ → CostedPMF (Option α)
  /-- The counts on success and on interruption both stay within the supplied budgets. -/
  bounded : ∀ q t, ∀ z ∈ (run q t).support, z.queries ≤ q ∧ z.steps ≤ t

namespace Budgeted

variable {α β : Type*}

/-- One instruction. The thunk is entered only after reserving the required resources. -/
@[expose] noncomputable def instruction (dq dt : ℕ) (draw : Unit → PMF α) : Budgeted α where
  run q t :=
    if dq ≤ q ∧ dt ≤ t then (draw ()).map fun x => ⟨some x, dq, dt⟩ else costPure none
  bounded q t z hz := by
    split_ifs at hz with h
    · obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      exact h
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Return a value without further work. -/
@[expose] noncomputable def ret (x : α) : Budgeted α :=
  instruction 0 0 (fun _ => PMF.pure x)

/-- A deterministic instruction such as reading a constraint on a prepared scope. -/
@[expose] noncomputable def compute (dq dt : ℕ) (f : Unit → α) : Budgeted α :=
  instruction dq dt (fun _ => PMF.pure (f ()))

/-- Sequential execution with the unused budgets passed to the continuation. -/
@[expose] noncomputable def bind (M : Budgeted α) (K : α → Budgeted β) : Budgeted β where
  run q t := (M.run q t).bind fun s =>
    match s.val with
    | none => PMF.pure ⟨none, s.queries, s.steps⟩
    | some x => addCost s.queries s.steps ((K x).run (q - s.queries) (t - s.steps))
  bounded q t z hz := by
    obtain ⟨s, hs, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨hq, ht⟩ := M.bounded q t s hs
    cases he : s.val with
    | none =>
      rw [he] at hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact ⟨hq, ht⟩
    | some x =>
      rw [he] at hz
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      obtain ⟨hyq, hyt⟩ := (K x).bounded _ _ y hy
      exact ⟨(Nat.add_le_add_right hyq _).trans_eq (Nat.sub_add_cancel hq),
        (Nat.add_le_add_right hyt _).trans_eq (Nat.sub_add_cancel ht)⟩

/-- Transform a successful result, charging the operation before evaluating it. -/
@[expose] noncomputable def map (M : Budgeted α) (dt : ℕ) (f : α → β) : Budgeted β :=
  M.bind fun x => compute 0 dt (fun _ => f x)

/-- Reserve a deterministic amount of work before starting a continuation. -/
@[expose] noncomputable def before (dq dt : ℕ) (K : Unit → Budgeted α) : Budgeted α :=
  (compute dq dt (fun _ => ())).bind K

/-- Comparison projection. The costs of completed runs remain visible. -/
@[expose] def completed (s : CostedOutcome (Option α)) : Option (CostedOutcome α) :=
  s.val.map fun x => ⟨x, s.queries, s.steps⟩

/-- The completed runs of the unrestricted law that fit both budgets. -/
@[expose] def within (q t : ℕ) (s : CostedOutcome α) : Option (CostedOutcome α) :=
  if s.queries ≤ q ∧ s.steps ≤ t then some s else none

/-- Exact comparison with an unrestricted law at the given budgets. -/
@[expose] def Agrees (M : Budgeted α) (μ : CostedPMF α) (q t : ℕ) : Prop :=
  (M.run q t).map completed = μ.map (within q t)

/-- A bounded implementation valid for every choice of budgets. -/
@[expose] def Implements (M : Budgeted α) (μ : CostedPMF α) : Prop :=
  ∀ q t, M.Agrees μ q t

lemma instruction_implements (dq dt : ℕ) (f : Unit → PMF α) :
    (instruction dq dt f).Implements ((f ()).map fun x => ⟨x, dq, dt⟩) := by
  intro q t
  simp only [Agrees, instruction, PMF.map_comp]
  split_ifs with h
  · rw [PMF.map_comp]
    exact congrArg (fun g => (f ()).map g) (funext fun x => by simp [completed, within, h])
  · rw [costPure, PMF.pure_map]
    have he : within q t ∘ (fun x : α => (⟨x, dq, dt⟩ : CostedOutcome α)) =
        Function.const α none := funext fun x => by simp [within, h]
    rw [he, PMF.map_const]
    rfl

lemma compute_implements (dq dt : ℕ) (f : Unit → α) :
    (compute dq dt f).Implements (addCost dq dt (costPure (f ()))) := by
  simpa only [compute, addCost, costPure, PMF.pure_map, zero_add] using
    instruction_implements dq dt (fun _ => PMF.pure (f ()))

lemma ret_implements (x : α) : (ret x).Implements (costPure x) := by
  unfold ret
  have h := instruction_implements 0 0 (fun _ => PMF.pure x)
  rwa [PMF.pure_map] at h

private def shift (s : CostedOutcome α) (y : CostedOutcome β) : CostedOutcome β :=
  ⟨y.val, y.queries + s.queries, y.steps + s.steps⟩

private noncomputable def next (K : α → Budgeted β) (q t : ℕ) :
    Option (CostedOutcome α) → PMF (Option (CostedOutcome β))
  | none => PMF.pure none
  | some s => (((K s.val).run (q - s.queries) (t - s.steps)).map completed).map
      (Option.map (shift s))

private lemma bind_completed (M : Budgeted α) (K : α → Budgeted β) (q t : ℕ) :
    ((M.bind K).run q t).map completed = ((M.run q t).map completed).bind (next K q t) := by
  rw [bind, PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  cases s with
  | mk x a b =>
    cases x with
    | none => rw [PMF.pure_map]; rfl
    | some x =>
      simp only [Function.comp_apply, completed, Option.map_some, next, addCost, PMF.map_comp]
      refine congrArg (fun f => PMF.map f _) (funext fun z => ?_)
      cases z with
      | mk o _ _ => cases o <;> rfl

private lemma bind_eq_on_support (μ : PMF α) {f g : α → PMF β}
    (h : ∀ s ∈ μ.support, f s = g s) : μ.bind f = μ.bind g := by
  refine PMF.ext fun y => ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun s => ?_
  by_cases hs : μ s = 0
  · simp [hs]
  · rw [h s hs]

/-- The second program needs to agree only on reachable inputs and remaining budgets. -/
theorem Agrees.bind {M : Budgeted α} {μ : CostedPMF α} {K : α → Budgeted β}
    {L : α → CostedPMF β} {q t : ℕ} (h : M.Agrees μ q t)
    (hk : ∀ s ∈ μ.support, s.queries ≤ q → s.steps ≤ t →
      (K s.val).Agrees (L s.val) (q - s.queries) (t - s.steps)) :
    (M.bind K).Agrees (costBind μ L) q t := by
  unfold Agrees at h ⊢
  rw [bind_completed, h, PMF.bind_map, costBind, PMF.map_bind]
  refine bind_eq_on_support μ fun s hs => ?_
  rw [Function.comp_apply, within]
  split_ifs with hf
  · rw [next, hk s hs hf.1 hf.2, PMF.map_comp, addCost, PMF.map_comp]
    refine congrArg (fun f => PMF.map f (L s.val)) (funext fun y => ?_)
    simp only [Function.comp_apply, within]
    split_ifs <;> first | rfl | omega
  · rw [next, addCost, PMF.map_comp]
    refine (PMF.map_const (L s.val) none).symm.trans ?_
    refine congrArg (fun f => PMF.map f (L s.val)) (funext fun y => ?_)
    simp only [Function.comp_apply, within]
    split_ifs <;> first | rfl | omega

theorem Implements.bind_support {M : Budgeted α} {μ : CostedPMF α} {K : α → Budgeted β}
    {L : α → CostedPMF β} (h : M.Implements μ)
    (hk : ∀ s ∈ μ.support, (K s.val).Implements (L s.val)) :
    (M.bind K).Implements (costBind μ L) :=
  fun q t => (h q t).bind fun s hs _ _ => hk s hs _ _

theorem Implements.bind {M : Budgeted α} {μ : CostedPMF α} {K : α → Budgeted β}
    {L : α → CostedPMF β} (h : M.Implements μ) (hk : ∀ x, (K x).Implements (L x)) :
    (M.bind K).Implements (costBind μ L) :=
  h.bind_support fun _ _ => hk _

private lemma costMap_as_bind (μ : CostedPMF α) (dt : ℕ) (f : α → β) :
    costMap dt f μ = costBind μ (fun x => addCost 0 dt (costPure (f x))) := by
  rw [costBind, costMap, PMF.map]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  simp only [Function.comp_apply, addCost, costPure, PMF.pure_map, zero_add]
  rw [Nat.add_comm dt]

theorem Implements.map {M : Budgeted α} {μ : CostedPMF α}
    (h : M.Implements μ) (dt : ℕ) (f : α → β) :
    (M.map dt f).Implements (costMap dt f μ) := by
  rw [Budgeted.map, costMap_as_bind]
  exact h.bind fun _ => compute_implements _ _ _

private lemma addCost_as_bind (dq dt : ℕ) (μ : CostedPMF α) :
    addCost dq dt μ = costBind (addCost dq dt (costPure ())) (fun _ => μ) := by
  simp [costBind, addCost, costPure]

theorem before_agrees {K : Unit → Budgeted α} {μ : CostedPMF α} {q t : ℕ} (dq dt : ℕ)
    (h : dq ≤ q → dt ≤ t → (K ()).Agrees μ (q - dq) (t - dt)) :
    (before dq dt K).Agrees (addCost dq dt μ) q t := by
  rw [before, addCost_as_bind]
  refine (compute_implements dq dt (fun _ => ()) q t).bind ?_
  intro s hs
  simp only [addCost, costPure, PMF.pure_map, PMF.mem_support_pure_iff, zero_add] at hs
  subst s
  exact h

theorem before_implements {K : Unit → Budgeted α} {μ : CostedPMF α} (dq dt : ℕ)
    (h : (K ()).Implements μ) : (before dq dt K).Implements (addCost dq dt μ) :=
  fun _ _ => before_agrees dq dt fun _ _ => h _ _

/-- Supply a fallback value at exhaustion. The work already incurred is retained. -/
@[expose] noncomputable def finish (M : Budgeted α) (q t : ℕ) (x : α) : CostedPMF α :=
  (M.run q t).map fun z => ⟨z.val.getD x, z.queries, z.steps⟩

theorem finish_bounded (M : Budgeted α) (q t : ℕ) (x : α)
    {z : CostedOutcome α} (hz : z ∈ (M.finish q t x).support) :
    z.queries ≤ q ∧ z.steps ≤ t := by
  obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact M.bounded q t s hs

/-- Forgetting the counters gives the same law as applying a cutoff to a completed run. -/
theorem Agrees.finish_prob {M : Budgeted α} {μ : CostedPMF α} {q t : ℕ}
    (h : M.Agrees μ q t) (x : α) (P : α → Prop) :
    pmfProb (M.finish q t x) (fun z => P z.val) =
      pmfProb μ (fun s => P (if s.queries ≤ q ∧ s.steps ≤ t then s.val else x)) := by
  let g := fun o : Option (CostedOutcome α) => P (o.elim x CostedOutcome.val)
  have h' := congrArg (fun p => pmfProb p g) h
  simp only [pmfProb_map] at h'
  rw [finish, pmfProb_map]
  refine Eq.trans ?_ (h'.trans ?_)
  · apply congrArg (pmfProb _)
    funext z
    cases z with
    | mk o _ _ => cases o <;> rfl
  · apply congrArg (pmfProb _)
    funext s
    unfold within
    split_ifs <;> rfl

end Budgeted

end Papers.arxiv_2608_08616
