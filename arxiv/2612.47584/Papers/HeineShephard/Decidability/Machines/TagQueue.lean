/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.NormNum
public import Papers.HeineShephard.Decidability.Machines.Computability

namespace Papers.HeineShephard

@[expose] public section IndexedExecution

/-!
# Exact finite executions

`Relation.ReachesIn relation steps before after` is the `steps`-fold relational composition.
Reflexive-transitive and positive-transitive closure are existential views of this indexed
evidence, not independent execution notions.
-/

namespace Relation

open _root_.Relation

/-- Reachability by exactly `steps` applications of `relation`. -/
inductive ReachesIn {α : Type*} (relation : α → α → Prop) : Nat → α → α → Prop
  | refl (state : α) : ReachesIn relation 0 state state
  | head {steps : Nat} {before middle after : α} :
      relation before middle →
      ReachesIn relation steps middle after →
      ReachesIn relation (steps + 1) before after

namespace ReachesIn

/-- Append one transition to an exact execution. -/
theorem tail {α : Type*} {relation : α → α → Prop} {steps : Nat}
    {before middle after : α} (execution : ReachesIn relation steps before middle)
    (step : relation middle after) :
    ReachesIn relation (steps + 1) before after := by
  induction execution with
  | refl => exact .head step (.refl _)
  | head first _ ih => exact .head first (ih step)

/-- Concatenate exact executions, adding their transition counts. -/
theorem trans {α : Type*} {relation : α → α → Prop} {leftSteps rightSteps : Nat}
    {before middle after : α} (left : ReachesIn relation leftSteps before middle)
    (right : ReachesIn relation rightSteps middle after) :
    ReachesIn relation (leftSteps + rightSteps) before after := by
  induction left with
  | refl => simpa using right
  | head step _ ih =>
      simpa [Nat.add_assoc, Nat.add_comm rightSteps 1] using
        ReachesIn.head step (ih right)

/-- Transport an exact execution through a relation homomorphism. -/
theorem map {α β : Type*} {source : α → α → Prop} {target : β → β → Prop}
    (mapState : α → β)
    (mapStep : ∀ {before after}, source before after →
      target (mapState before) (mapState after))
    {steps : Nat} {before after : α} (execution : ReachesIn source steps before after) :
    ReachesIn target steps (mapState before) (mapState after) := by
  induction execution with
  | refl => exact .refl _
  | head step _ ih => exact .head (mapStep step) ih

/-- Enlarge the one-step relation without changing an execution. -/
theorem mono {α : Type*} {source target : α → α → Prop}
    (embed : ∀ {before after}, source before after → target before after)
    {steps : Nat} {before after : α} (execution : ReachesIn source steps before after) :
    ReachesIn target steps before after :=
  execution.map id embed

/-- A relation-closed set contains the endpoint of every exact execution which starts in it. -/
theorem target_mem {α : Type*} {relation : α → α → Prop}
    {states : Set α} {steps : Nat} {before after : α}
    (closed : ∀ {source target}, source ∈ states →
      relation source target → target ∈ states)
    (source_mem : before ∈ states)
    (execution : ReachesIn relation steps before after) :
    after ∈ states := by
  induction execution with
  | refl => exact source_mem
  | head first _ induction =>
      exact induction (closed source_mem first)

/-- Forget the exact transition count. -/
theorem toReflTransGen {α : Type*} {relation : α → α → Prop} {steps : Nat}
    {before after : α} (execution : ReachesIn relation steps before after) :
    ReflTransGen relation before after := by
  induction execution with
  | refl => exact .refl
  | head step _ ih => exact .head step ih

/-- Forget a positive exact transition count. -/
theorem toTransGen {α : Type*} {relation : α → α → Prop} {steps : Nat}
    {before after : α} (execution : ReachesIn relation steps before after)
    (positive : 0 < steps) :
    TransGen relation before after := by
  cases execution with
  | refl => simp at positive
  | head step later => exact .head' step later.toReflTransGen

end ReachesIn

/-- Reflexive-transitive reachability is existential exact reachability. -/
theorem reflTransGen_iff_exists_reachesIn {α : Type*} {relation : α → α → Prop}
    {before after : α} :
    ReflTransGen relation before after ↔
      ∃ steps, ReachesIn relation steps before after := by
  constructor
  · intro reach
    induction reach using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl _⟩
    | @head before middle step _ ih =>
        obtain ⟨steps, later⟩ := ih
        exact ⟨steps + 1, .head step later⟩
  · rintro ⟨_, execution⟩
    exact execution.toReflTransGen

/-- Positive-transitive reachability is existential positive exact reachability. -/
theorem transGen_iff_exists_pos_reachesIn {α : Type*} {relation : α → α → Prop}
    {before after : α} :
    TransGen relation before after ↔
      ∃ steps, 0 < steps ∧ ReachesIn relation steps before after := by
  constructor
  · intro reach
    induction reach with
    | single step => exact ⟨1, by decide, .head step (.refl _)⟩
    | tail _ step ih =>
        obtain ⟨steps, _, earlier⟩ := ih
        exact ⟨steps + 1, Nat.zero_lt_succ _, earlier.tail step⟩
  · rintro ⟨_, positive, execution⟩
    exact execution.toTransGen positive

end Relation

end IndexedExecution

@[expose] public section TagQueue

/-!
# Fixed-width tag queues

A stroke records the block of symbols deleted by one tag step.
We track exact step counts, avoidance of the halting label and
the action of a change of alphabet on executions.
-/

namespace Machines

/-- One deletion block of width `β`, with its rule-selecting head exposed. -/
structure Stroke (α : Type*) (β : Nat) where
  /-- The first deleted symbol, which selects the tag rule. -/
  head : α
  /-- The remaining deleted symbols after the rule-selecting head. -/
  wake : List α
  /-- The head and wake together have deletion width `β`. -/
  width : wake.length + 1 = β

namespace Stroke

/-- Reassemble the complete deleted block represented by a stroke. -/
def letters {α : Type*} {β : Nat} (stroke : Stroke α β) : List α :=
  stroke.head :: stroke.wake

/-- Relabel every symbol of a deletion stroke. -/
def map {α γ : Type*} {β : Nat} (relabel : α → γ) (stroke : Stroke α β) :
    Stroke γ β where
  head := relabel stroke.head
  wake := stroke.wake.map relabel
  width := by simpa using stroke.width

@[simp] theorem head_map {α γ : Type*} {β : Nat} (relabel : α → γ)
    (stroke : Stroke α β) :
    (stroke.map relabel).head = relabel stroke.head := rfl

@[simp] theorem length_letters {α : Type*} {β : Nat} (stroke : Stroke α β) :
    stroke.letters.length = β := by
  simpa [letters, Nat.add_comm] using stroke.width

@[simp] theorem letters_map {α γ : Type*} {β : Nat} (relabel : α → γ)
    (stroke : Stroke α β) :
    (stroke.map relabel).letters = stroke.letters.map relabel := rfl

end Stroke

theorem common_prefix_of_length_le {α : Type*} {x y common : List α}
    (hx : x <+: common) (hy : y <+: common) (hlen : x.length ≤ y.length) : x <+: y := by
  obtain hxy | hyx := List.prefix_or_prefix_of_prefix hx hy
  · exact hxy
  · have heq : y = x := hyx.eq_of_length <| Nat.le_antisymm hyx.length_le hlen
    simp [heq]

/-- One lawful fixed-width tag step. -/
def TagStep {α : Type*} (β : Nat) (output : α → List α)
    (before after : List α) : Prop :=
  ∃ stroke : Stroke α β, ∃ rest,
    before = stroke.letters ++ rest ∧ after = rest ++ output stroke.head

/-- Relabel a tag system along an alphabet equivalence. -/
def relabelTagOutput {α γ : Type*} (relabel : α ≃ γ) (output : α → List α) :
    γ → List γ :=
  fun symbol => (output (relabel.symm symbol)).map relabel

@[simp] theorem relabelTagOutput_apply {α γ : Type*} (relabel : α ≃ γ)
    (output : α → List α) (symbol : α) :
    relabelTagOutput relabel output (relabel symbol) = (output symbol).map relabel := by
  simp [relabelTagOutput]

@[simp] theorem relabelTagOutput_symm {α γ : Type*} (relabel : α ≃ γ)
    (output : α → List α) :
    relabelTagOutput relabel.symm (relabelTagOutput relabel output) = output := by
  funext symbol
  simp [relabelTagOutput]

/-- Relabelling a lawful tag transition preserves its exact queue semantics. -/
theorem TagStep.relabel {α γ : Type*} {β : Nat} {output : α → List α}
    {before after : List α} (relabel : α ≃ γ) (step : TagStep β output before after) :
    TagStep β (relabelTagOutput relabel output)
      (before.map relabel) (after.map relabel) := by
  obtain ⟨stroke, rest, before_eq, after_eq⟩ := step
  refine ⟨stroke.map relabel, rest.map relabel, ?_, ?_⟩
  · simp [before_eq, List.map_append]
  · simp [after_eq, List.map_append]

/-- Tag transitions are conjugate under alphabet equivalence. -/
theorem tagStep_relabel_iff {α γ : Type*} {β : Nat} (relabel : α ≃ γ)
    (output : α → List α) (before after : List α) :
    TagStep β (relabelTagOutput relabel output)
        (before.map relabel) (after.map relabel) ↔
      TagStep β output before after := by
  constructor
  · intro step
    simpa [relabelTagOutput] using step.relabel relabel.symm
  · exact TagStep.relabel relabel

/-- A fixed-width tag system has at most one successor from each queue. -/
theorem tagStep_deterministic {α : Type*} {β : Nat} {output : α → List α}
    {before after₁ after₂ : List α} (first : TagStep β output before after₁)
    (second : TagStep β output before after₂) :
    after₁ = after₂ := by
  obtain ⟨stroke₁, rest₁, before₁, after₁_eq⟩ := first
  obtain ⟨stroke₂, rest₂, before₂, after₂_eq⟩ := second
  have prefix₁ : stroke₁.letters <+: before := ⟨rest₁, before₁.symm⟩
  have prefix₂ : stroke₂.letters <+: before := ⟨rest₂, before₂.symm⟩
  have letters_length : stroke₁.letters.length = stroke₂.letters.length := by
    simp
  have letters_eq : stroke₁.letters = stroke₂.letters :=
    (common_prefix_of_length_le prefix₁ prefix₂ (Nat.le_of_eq letters_length)).eq_of_length
      letters_length
  have heads_eq : stroke₁.head = stroke₂.head := by
    have := congrArg List.head? letters_eq
    simpa [Stroke.letters] using this
  have rests_eq : rest₁ = rest₂ := by
    have append_eq :
        stroke₁.letters ++ rest₁ = stroke₂.letters ++ rest₂ :=
      before₁.symm.trans before₂
    rw [letters_eq] at append_eq
    exact List.append_cancel_left append_eq
  rw [after₁_eq, after₂_eq, rests_eq, heads_eq]

/-- One lawful tag step whose rule-selecting head is not the distinguished symbol. -/
def HeadAvoidingTagStep {α : Type*} (β : Nat) (output : α → List α) (target : α)
    (before after : List α) : Prop :=
  ∃ stroke : Stroke α β, ∃ rest,
    stroke.head ≠ target ∧
      before = stroke.letters ++ rest ∧ after = rest ++ output stroke.head

/-- Relabelling preserves a tag transition and its distinguished-head exclusion. -/
theorem HeadAvoidingTagStep.relabel {α γ : Type*} {β : Nat} {output : α → List α}
    {target : α} {before after : List α} (relabel : α ≃ γ)
    (step : HeadAvoidingTagStep β output target before after) :
    HeadAvoidingTagStep β (relabelTagOutput relabel output) (relabel target)
      (before.map relabel) (after.map relabel) := by
  obtain ⟨stroke, rest, head_ne, before_eq, after_eq⟩ := step
  refine ⟨stroke.map relabel, rest.map relabel, ?_, ?_, ?_⟩
  · exact fun equality => head_ne (relabel.injective equality)
  · simp [before_eq, List.map_append]
  · simp [after_eq, List.map_append]

/-- Head-avoiding tag transitions are conjugate under alphabet equivalence. -/
theorem headAvoidingTagStep_relabel_iff {α γ : Type*} {β : Nat}
    (relabel : α ≃ γ) (output : α → List α) (target : α)
    (before after : List α) :
    HeadAvoidingTagStep β (relabelTagOutput relabel output) (relabel target)
        (before.map relabel) (after.map relabel) ↔
      HeadAvoidingTagStep β output target before after := by
  constructor
  · intro step
    simpa [relabelTagOutput] using step.relabel relabel.symm
  · exact HeadAvoidingTagStep.relabel relabel

/-- Reflexive-transitive reachability under one fixed-width tag step. -/
abbrev TagReaches {α : Type*} (β : Nat) (output : α → List α) : List α → List α → Prop :=
  Relation.ReflTransGen (TagStep β output)

/-- Reflexive-transitive tag execution that never reads the distinguished symbol. -/
abbrev HeadAvoidingTagReaches {α : Type*} (β : Nat) (output : α → List α) (target : α) :
    List α → List α → Prop :=
  Relation.ReflTransGen (HeadAvoidingTagStep β output target)

/-- A tag execution indexed by its exact number of transitions. -/
abbrev TagReachesIn {α : Type*} (β : Nat) (output : α → List α) :=
  Relation.ReachesIn (TagStep β output)

/-- A head-avoiding tag execution indexed by its exact number of transitions. -/
abbrev HeadAvoidingTagReachesIn {α : Type*} (β : Nat) (output : α → List α)
    (target : α) :=
  Relation.ReachesIn (HeadAvoidingTagStep β output target)

/-- Relabel an exact tag execution without changing its transition count. -/
theorem TagReachesIn.relabel {α γ : Type*} {β : Nat} {output : α → List α}
    {steps : Nat} {before after : List α} (relabel : α ≃ γ)
    (reach : TagReachesIn β output steps before after) :
    TagReachesIn β (relabelTagOutput relabel output) steps
      (before.map relabel) (after.map relabel) :=
  reach.map (List.map relabel) (TagStep.relabel relabel)

/-- Exact tag executions are conjugate under alphabet equivalence. -/
theorem tagReachesIn_relabel_iff {α γ : Type*} {β : Nat} (relabel : α ≃ γ)
    (output : α → List α) (steps : Nat) (before after : List α) :
    TagReachesIn β (relabelTagOutput relabel output) steps
        (before.map relabel) (after.map relabel) ↔
      TagReachesIn β output steps before after := by
  constructor
  · intro reach
    simpa [relabelTagOutput] using reach.relabel relabel.symm
  · exact TagReachesIn.relabel relabel

/-- Relabel a finite tag execution. -/
theorem TagReaches.relabel {α γ : Type*} {β : Nat} {output : α → List α}
    {before after : List α} (relabel : α ≃ γ)
    (reach : TagReaches β output before after) :
    TagReaches β (relabelTagOutput relabel output)
      (before.map relabel) (after.map relabel) := by
  induction reach with
  | refl => exact .refl
  | tail _ step earlier =>
      exact .tail earlier (step.relabel relabel)

/-- Finite tag executions are conjugate under alphabet equivalence. -/
theorem tagReaches_relabel_iff {α γ : Type*} {β : Nat} (relabel : α ≃ γ)
    (output : α → List α) (before after : List α) :
    TagReaches β (relabelTagOutput relabel output)
        (before.map relabel) (after.map relabel) ↔
      TagReaches β output before after := by
  constructor
  · intro reach
    simpa [relabelTagOutput] using reach.relabel relabel.symm
  · exact TagReaches.relabel relabel

/-- Relabel a finite head-avoiding tag execution. -/
theorem HeadAvoidingTagReaches.relabel {α γ : Type*} {β : Nat}
    {output : α → List α} {target : α} {before after : List α}
    (relabel : α ≃ γ) (reach : HeadAvoidingTagReaches β output target before after) :
    HeadAvoidingTagReaches β (relabelTagOutput relabel output) (relabel target)
      (before.map relabel) (after.map relabel) := by
  induction reach with
  | refl => exact .refl
  | tail _ step earlier =>
      exact .tail earlier (step.relabel relabel)

/-- Head-avoiding tag executions are conjugate under alphabet equivalence. -/
theorem headAvoidingTagReaches_relabel_iff {α γ : Type*} {β : Nat}
    (relabel : α ≃ γ) (output : α → List α) (target : α)
    (before after : List α) :
    HeadAvoidingTagReaches β (relabelTagOutput relabel output) (relabel target)
        (before.map relabel) (after.map relabel) ↔
      HeadAvoidingTagReaches β output target before after := by
  constructor
  · intro reach
    simpa [relabelTagOutput] using reach.relabel relabel.symm
  · exact HeadAvoidingTagReaches.relabel relabel

theorem HeadAvoidingTagStep.toTagStep {α : Type*} {β : Nat} {output : α → List α}
    {target : α} {before after : List α}
    (step : HeadAvoidingTagStep β output target before after) :
    TagStep β output before after := by
  obtain ⟨stroke, rest, _, before_eq, after_eq⟩ := step
  exact ⟨stroke, rest, before_eq, after_eq⟩

theorem tagStep_two_iff {α : Type*} (output : α → List α) (before after : List α) :
    TagStep 2 output before after ↔
      ∃ head wake tail,
        before = head :: wake :: tail ∧ after = tail ++ output head := by
  constructor
  · rintro ⟨⟨head, wake, width⟩, tail, before_eq, after_eq⟩
    have wake_length : wake.length = 1 := by omega
    obtain ⟨wakeHead, rfl⟩ := List.length_eq_one_iff.mp wake_length
    exact ⟨head, wakeHead, tail, before_eq, after_eq⟩
  · rintro ⟨head, wake, tail, rfl, rfl⟩
    exact ⟨⟨head, [wake], rfl⟩, tail, rfl, rfl⟩

theorem headAvoidingTagStep_two_iff {α : Type*} (output : α → List α) (target : α)
    (before after : List α) :
    HeadAvoidingTagStep 2 output target before after ↔
      ∃ head wake tail,
        head ≠ target ∧
          before = head :: wake :: tail ∧ after = tail ++ output head := by
  constructor
  · rintro ⟨⟨head, wake, width⟩, tail, head_ne, before_eq, after_eq⟩
    have wake_length : wake.length = 1 := by omega
    obtain ⟨wakeHead, rfl⟩ := List.length_eq_one_iff.mp wake_length
    exact ⟨head, wakeHead, tail, head_ne, before_eq, after_eq⟩
  · rintro ⟨head, wake, tail, head_ne, rfl, rfl⟩
    exact ⟨⟨head, [wake], rfl⟩, tail, head_ne, rfl, rfl⟩

theorem HeadAvoidingTagStep.source_ne_cons {α : Type*} {β : Nat}
    {output : α → List α} {target : α} {before after : List α}
    (step : HeadAvoidingTagStep β output target before after) (tail : List α) :
    before ≠ target :: tail := by
  obtain ⟨stroke, rest, head_ne, before_eq, _⟩ := step
  intro target_eq
  apply head_ne
  have heads := congrArg List.head? (before_eq.symm.trans target_eq)
  simpa [Stroke.letters] using heads

theorem HeadAvoidingTagReaches.toReaches {α : Type*} {β : Nat}
    {output : α → List α} {target : α} {before after : List α}
    (reach : HeadAvoidingTagReaches β output target before after) :
    TagReaches β output before after := by
  induction reach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact Relation.ReflTransGen.tail ih step.toTagStep

/-- Forget the exact transition count. -/
theorem TagReachesIn.toReaches {α : Type*} {β : Nat} {output : α → List α}
    {steps : Nat} {before after : List α} (reach : TagReachesIn β output steps before after) :
    TagReaches β output before after :=
  reach.toReflTransGen

/-- Every finite tag execution has an exact transition count. -/
theorem exists_tagReachesIn_of_reaches {α : Type*} {β : Nat} {output : α → List α}
    {before after : List α} (reach : TagReaches β output before after) :
    ∃ steps, TagReachesIn β output steps before after :=
  Relation.reflTransGen_iff_exists_reachesIn.mp reach

/-- Forget avoidance and the exact transition count. -/
theorem HeadAvoidingTagReachesIn.toTagReachesIn {α : Type*} {β : Nat}
    {output : α → List α} {target : α} {steps : Nat} {before after : List α}
    (reach : HeadAvoidingTagReachesIn β output target steps before after) :
    TagReachesIn β output steps before after :=
  reach.mono HeadAvoidingTagStep.toTagStep

theorem TagReachesIn.tail {α : Type*} {β : Nat} {output : α → List α}
    {steps : Nat} {before middle after : List α}
    (reach : TagReachesIn β output steps before middle)
    (step : TagStep β output middle after) :
    TagReachesIn β output (steps + 1) before after :=
  Relation.ReachesIn.tail reach step

theorem HeadAvoidingTagReachesIn.tail {α : Type*} {β : Nat}
    {output : α → List α} {target : α} {steps : Nat}
    {before middle after : List α}
    (reach : HeadAvoidingTagReachesIn β output target steps before middle)
    (step : HeadAvoidingTagStep β output target middle after) :
    HeadAvoidingTagReachesIn β output target (steps + 1) before after :=
  Relation.ReachesIn.tail reach step

/-- Every finite head-avoiding execution has an exact transition count. -/
theorem exists_headAvoidingTagReachesIn_of_reaches {α : Type*} {β : Nat}
    {output : α → List α} {target : α} {before after : List α}
    (reach : HeadAvoidingTagReaches β output target before after) :
    ∃ steps, HeadAvoidingTagReachesIn β output target steps before after :=
  Relation.reflTransGen_iff_exists_reachesIn.mp reach

/-- Every nonempty head-avoiding execution has a positive exact transition count. -/
theorem exists_headAvoidingTagReachesIn_of_transGen {α : Type*} {β : Nat}
    {output : α → List α} {target : α} {before after : List α}
    (reach : Relation.TransGen (HeadAvoidingTagStep β output target) before after) :
    ∃ steps, 0 < steps ∧
      HeadAvoidingTagReachesIn β output target steps before after :=
  Relation.transGen_iff_exists_pos_reachesIn.mp reach

/-- Compare a protected deterministic path with any path from the same source. -/
theorem HeadAvoidingTagReachesIn.compare {α : Type*} {β : Nat}
    {output : α → List α} {target : α} {safeSteps pathSteps : Nat}
    {before safeAfter pathAfter : List α}
    (safe : HeadAvoidingTagReachesIn β output target safeSteps before safeAfter)
    (path : TagReachesIn β output pathSteps before pathAfter) :
    (∃ remaining,
        pathSteps = safeSteps + remaining ∧
          TagReachesIn β output remaining safeAfter pathAfter) ∨
      (pathSteps < safeSteps ∧ ∀ tail, pathAfter ≠ target :: tail) := by
  induction safe generalizing pathSteps pathAfter with
  | refl =>
      exact Or.inl ⟨pathSteps, by simp, path⟩
  | @head safeSteps before middle safeAfter safeStep _ ih =>
      cases path with
      | refl =>
          exact Or.inr ⟨by omega, safeStep.source_ne_cons⟩
      | @head pathSteps _ pathMiddle pathAfter pathStep pathLater =>
          have middle_eq : pathMiddle = middle :=
            tagStep_deterministic pathStep safeStep.toTagStep
          subst pathMiddle
          rcases ih pathLater with
            ⟨remaining, steps_eq, later⟩ | ⟨steps_lt, avoids⟩
          · exact Or.inl ⟨remaining, by omega, later⟩
          · exact Or.inr ⟨by omega, avoids⟩

/-- A queue reaches a word shorter than the deletion width after finitely many lawful steps. -/
inductive TagHaltsFrom {α : Type*} (β : Nat) (output : α → List α) : List α → Prop
  | stop {queue} : queue.length < β → TagHaltsFrom β output queue
  | step {queue next} : TagStep β output queue next →
      TagHaltsFrom β output next → TagHaltsFrom β output queue

/-- Relabel a terminating tag execution. -/
theorem TagHaltsFrom.relabel {α γ : Type*} {β : Nat} {output : α → List α}
    {queue : List α} (relabel : α ≃ γ) (halts : TagHaltsFrom β output queue) :
    TagHaltsFrom β (relabelTagOutput relabel output) (queue.map relabel) := by
  induction halts with
  | stop short =>
      exact .stop <| by simpa using short
  | step step _ later =>
      exact .step (step.relabel relabel) later

/-- Tag termination is conjugate under alphabet equivalence. -/
theorem tagHaltsFrom_relabel_iff {α γ : Type*} {β : Nat} (relabel : α ≃ γ)
    (output : α → List α) (queue : List α) :
    TagHaltsFrom β (relabelTagOutput relabel output) (queue.map relabel) ↔
      TagHaltsFrom β output queue := by
  constructor
  · intro halts
    simpa [relabelTagOutput] using halts.relabel relabel.symm
  · exact TagHaltsFrom.relabel relabel

/-- Pull termination backward along a finite tag execution. -/
theorem TagHaltsFrom.before {α : Type*} {β : Nat} {output : α → List α}
    {before after : List α} (halts : TagHaltsFrom β output after)
    (reach : TagReaches β output before after) :
    TagHaltsFrom β output before := by
  induction reach with
  | refl => exact halts
  | tail _ step earlier => exact earlier (.step step halts)

end Machines

end TagQueue

end Papers.HeineShephard
