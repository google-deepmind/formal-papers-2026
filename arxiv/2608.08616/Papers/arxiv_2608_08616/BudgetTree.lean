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

public import Papers.arxiv_2608_08616.BudgetChoice
public import Papers.arxiv_2608_08616.TreeSelection

/-!
# Budgeted lazy selection in Algorithm 2

Draw one variable at a time. An oracle evaluation proceeds only after reserving the
query and the steps needed for its scope. A successful test expands the frontier and
copies the new coordinates. Each of these scans can be interrupted between entries.
-/

public section

namespace Papers.arxiv_2608_08616.Budgeted

variable {V : Type*} {Q : V → Type*} {C : Type*}

/-- Check both remaining budgets before an evaluation. -/
@[expose] noncomputable def evaluate (Φ : CSPFormula V Q C) (c : C)
    (X : Assignment V Q) : Budgeted Bool :=
  compute 1 ((Φ.vbl c).card + 1) (fun _ => Φ.violates c X)

lemma evaluate_implements (Φ : CSPFormula V Q C) (c : C) (X : Assignment V Q) :
    (evaluate Φ c X).Implements (checkConstraint Φ c X) :=
  compute_implements _ _ _

/-- Evaluate the listed constraints using their current scope values. -/
@[expose] noncomputable def checkList (Φ : CSPFormula V Q C) (L : List C) (X : Assignment V Q) :
    Budgeted Bool :=
  fold (fun c ok => (evaluate Φ c X).map 0 (fun bad => ok && !bad)) L true

lemma checkList_implements (Φ : CSPFormula V Q C) (L : List C) (X : Assignment V Q) :
    (checkList Φ L X).Implements (checkFamily Φ L X) :=
  fold_implements (fun c _ => (evaluate_implements Φ c X).map _ _) _ _

variable [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

variable {m : DrawMode}

/-- Draw a product assignment on the indicated coordinates. -/
@[expose] noncomputable def draw (m : DrawMode) (L : List V) (X : Assignment V Q) :
    Budgeted (Assignment V Q) :=
  fold (fun v Y => (sampleIndex (Q v) m).map 0 (Function.update Y v)) L X

lemma draw_realizes (hq : ∀ v, m.fits (Q v)) (L : List V) (X : Assignment V Q) :
    (draw m L X).Realizes m (drawVars L X) :=
  fold_realizes (fun v _ => (sampleIndex_realizes _ (hq v)).map _ _) _ _

/-- The local experiment used at the root and on every candidate. -/
@[expose] noncomputable def testScope (m : DrawMode) (Φ : CSPFormula V Q C) (c : C) :
    Budgeted (Bool × Assignment V Q) :=
  (draw m (Φ.vbl c).toList (blankAssign V Q)).bind fun X =>
    (evaluate Φ c X).map 0 (fun b => (b, X))

lemma testScope_realizes (hq : ∀ v, m.fits (Q v))
    (Φ : CSPFormula V Q C) (c : C) :
    (testScope m Φ c).Realizes m (drawChecked Φ c (blankAssign V Q)) :=
  (draw_realizes hq _ _).bind fun X => ((evaluate_implements Φ c X).map _ _).realizes _

variable [DecidableEq C]

/-- Complete and check the free boundary once the queue is empty. -/
@[expose] noncomputable def complete (m : DrawMode) (Φ : CSPFormula V Q C) (T R : Finset C)
    (s : TreeFrontier C) (X : Assignment V Q) : Budgeted (Option (Finset C)) :=
  (collect (fun c => c ∉ T ∧ c ∉ R) s.blocked.toList ∅).bind fun F =>
    (missing Φ T F).bind fun W =>
      (draw m W.toList X).bind fun Y =>
        (checkList Φ F.toList Y).map 0 (fun ok => if ok then some T else none)

lemma complete_realizes (hq : ∀ v, m.fits (Q v))
    (Φ : CSPFormula V Q C) (T R : Finset C) (s : TreeFrontier C)
    (X : Assignment V Q) :
    (complete m Φ T R s X).Realizes m (finishTree Φ T R s X) := by
  rw [complete, finishTree, boundaryScan, split_steps]
  refine (collect_computes _ _ _).then_realizes ?_
  refine (missing_computes _ _ _).then_realizes ?_
  exact (draw_realizes hq _ _).bind fun Y =>
    ((checkList_implements _ _ Y).map _ _).realizes _

/-- On acceptance, record the vertex, visit its neighborhood, then store its scope. -/
@[expose] noncomputable def accept {α : Type*} (Φ : CSPFormula V Q C) (𝒞 R : Finset C)
    (c : C) (s : TreeFrontier C) (σ X : Assignment V Q)
    (K : TreeFrontier C → Assignment V Q → Budgeted α) : Budgeted α :=
  before 0 1 fun _ =>
    (expand Φ 𝒞 R c s).bind fun e =>
      (scan (fun v Y => Function.update Y v (σ v)) (Φ.vbl c).toList X).bind (K e)

omit [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] in
lemma accept_realizes {α : Type*} (Φ : CSPFormula V Q C) (𝒞 R : Finset C)
    (c : C) (s : TreeFrontier C) (σ X : Assignment V Q)
    {K : TreeFrontier C → Assignment V Q → Budgeted α}
    {L : TreeFrontier C → Assignment V Q → CostedPMF α}
    (hk : ∀ e Y, (K e Y).Realizes m (L e Y)) :
    (accept Φ 𝒞 R c s σ X K).Realizes m
      (addCost 0 (1 + (expandFrontier Φ 𝒞 R c s).2 + (copyScope (Φ.vbl c) σ X).2)
        (L (expandFrontier Φ 𝒞 R c s).1 (copyScope (Φ.vbl c) σ X).1)) := by
  rw [accept, copyScope, Nat.add_assoc, split_steps, split_steps]
  refine before_realizes _ _ ?_
  refine (expand_computes _ _ _ _ _).then_realizes ?_
  exact (scan_computes _ _ _).then_realizes (hk _ _)

variable [LinearOrder C]

/-- Pop the first eligible constraint. Recurse only if the experiment and the subsequent
state update both completed within the remaining budgets. -/
@[expose] noncomputable def grow (m : DrawMode) (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    ℕ → Finset C → Finset C → TreeFrontier C → Assignment V Q → Budgeted (Option (Finset C))
  | 0, T, R, s, X => complete m Φ T R s X
  | n + 1, T, R, s, X =>
    if h : s.queue.Nonempty then
      let c := s.queue.min' h
      (testScope m Φ c).bind fun z =>
        if z.1 then accept Φ 𝒞 R c s z.2 X (grow m Φ 𝒞 n (insert c T) R)
        else before 0 1 fun _ => grow m Φ 𝒞 n T (insert c R) ⟨s.queue.erase c, s.blocked⟩ X
    else complete m Φ T R s X

private theorem grow_realizes (hq : ∀ v, m.fits (Q v))
    (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (n : ℕ) (T R : Finset C) (s : TreeFrontier C) (X : Assignment V Q) :
    (grow m Φ 𝒞 n T R s X).Realizes m
      (growTree Φ 𝒞 (fun c => drawChecked Φ c (blankAssign V Q)) drawVars n T R s X) := by
  induction n generalizing T R s X with
  | zero => exact complete_realizes hq _ _ _ _ _
  | succ n ih =>
    rw [grow, growTree]
    by_cases h : s.queue.Nonempty
    · simp only [dite_eq_left h]
      refine (testScope_realizes hq _ _).bind fun z => ?_
      split_ifs
      · exact accept_realizes _ _ _ _ _ _ _ (ih _ _)
      · exact before_realizes _ _ (ih _ _ _ _)
    · rw [dite_eq_right h, dite_eq_right h]
      exact complete_realizes hq _ _ _ _ _

/-- Root test and lazy search, with a separate signal for exhaustion and a failed test. -/
@[expose] noncomputable def select (m : DrawMode) (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (c₀ : C) : Budgeted (Option (Finset C)) :=
  (testScope m Φ c₀).bind fun z =>
    if z.1 then accept Φ 𝒞 ∅ c₀ ⟨∅, ∅⟩ z.2 (blankAssign V Q)
      (grow m Φ 𝒞 𝒞.card {c₀} ∅)
    else before 0 1 fun _ => ret none

theorem select_realizes (hq : ∀ v, m.fits (Q v))
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    (select m Φ 𝒞 c₀).Realizes m (selectTreePMF Φ 𝒞 c₀) := by
  rw [select, selectTreePMF, lazyTreePMF]
  refine (testScope_realizes hq _ _).bind fun z => ?_
  split_ifs
  · exact accept_realizes _ _ _ _ _ _ _ (grow_realizes hq _ _ _ _ _)
  · exact before_realizes _ _ ((ret_implements _).realizes _)

end Papers.arxiv_2608_08616.Budgeted
