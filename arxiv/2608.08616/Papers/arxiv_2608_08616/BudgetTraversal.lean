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

public import Papers.arxiv_2608_08616.BudgetLoop
public import Papers.arxiv_2608_08616.ChildTraversal

/-!
# Interruptible graph and scope scans

A scan reserves a step before visiting each entry. The comparison lemmas establish both
the exact result and the exact number of visits when the scan completes. The same scans
serve the frontier search, the trace replay, and the generation of recursive calls.
-/

public section

namespace Papers.arxiv_2608_08616.Budgeted

section Deterministic

variable {α β σ : Type*}

/-- Compare with a deterministic computation returning a value and its step count. -/
@[expose] def Computes (M : Budgeted α) (r : α × ℕ) : Prop :=
  M.Implements (addCost 0 r.2 (costPure r.1))

lemma ret_computes (x : α) : (ret x).Computes (x, 0) := by
  simpa only [Computes, addCost, costPure, PMF.pure_map, zero_add] using ret_implements x

lemma compute_computes (t : ℕ) (f : Unit → α) : (compute 0 t f).Computes (f (), t) :=
  compute_implements _ _ _

theorem Computes.then_run {M : Budgeted α} {r : α × ℕ} {K : α → Budgeted β}
    {μ : CostedPMF β} (h : M.Computes r) (hk : (K r.1).Implements μ) :
    (M.bind K).Implements (addCost 0 r.2 μ) := by
  have he : addCost 0 r.2 μ = costBind (addCost 0 r.2 (costPure r.1)) (fun _ => μ) := by
    simp only [costBind, addCost, costPure, PMF.pure_map, zero_add, PMF.pure_bind]
  rw [he]
  refine Implements.bind_support h fun z hz => ?_
  simp only [addCost, costPure, PMF.pure_map, PMF.mem_support_pure_iff, zero_add] at hz
  subst z
  exact hk

theorem Computes.bind {M : Budgeted α} {r : α × ℕ} {K : α → Budgeted β}
    {y : β} {n : ℕ} (h : M.Computes r) (hk : (K r.1).Computes (y, n)) :
    (M.bind K).Computes (y, r.2 + n) := by
  have hl := h.then_run (K := K) (μ := addCost 0 n (costPure y)) hk
  simpa only [Computes, addCost, costPure, PMF.pure_map, zero_add, Nat.add_comm n] using hl

theorem Computes.map {M : Budgeted α} {r : α × ℕ} (h : M.Computes r) (f : α → β) :
    (M.map 0 f).Computes (f r.1, r.2) := by
  rw [Budgeted.map]
  exact h.bind (n := 0) (K := fun a => compute 0 0 (fun _ => f a)) (compute_computes _ _)

/-- Each visited element pays a step before the state update. -/
@[expose] noncomputable def scan (f : α → σ → σ) (L : List α) (s : σ) : Budgeted σ :=
  fold (fun x y => compute 0 1 (fun _ => f x y)) L s

lemma scan_computes (f : α → σ → σ) (L : List α) (s : σ) :
    (scan f L s).Computes (stepScan f L s) := by
  induction L generalizing s with
  | nil => exact ret_computes s
  | cons x L ih =>
    rw [stepScan, Nat.add_comm]
    exact (compute_computes 1 (fun _ => f x s)).bind (ih _)

variable [DecidableEq α]

/-- Insert the selected entries as they are visited. -/
@[expose] noncomputable def collect (p : α → Prop) [DecidablePred p] (L : List α)
    (A : Finset α) : Budgeted (Finset α) :=
  scan (fun x B => if p x then insert x B else B) L A

lemma collect_computes (p : α → Prop) [DecidablePred p] (L : List α) (A : Finset α) :
    (collect p L A).Computes (collectScan p L A) := scan_computes _ _ _

/-- Delete the listed entries in order. -/
@[expose] noncomputable def delete (L : List α) (A : Finset α) : Budgeted (Finset α) :=
  scan (fun x B => B.erase x) L A

lemma delete_computes (L : List α) (A : Finset α) :
    (delete L A).Computes (deleteScan L A) := scan_computes _ _ _

/-- Insert and emit one prefix per step. -/
@[expose] noncomputable def children : List α → Finset α → Budgeted (List (Finset α × α))
  | [], _ => ret []
  | c :: L, A =>
    (compute 0 1 (fun _ => insert c A)).bind fun B =>
      (children L B).map 0 (fun l => (B, c) :: l)

lemma children_computes (L : List α) (A : Finset α) :
    (children L A).Computes (childScan L A) := by
  induction L generalizing A with
  | nil => exact ret_computes _
  | cons c L ih =>
    rw [children, childScan, Nat.add_comm]
    exact (compute_computes 1 _).bind ((ih _).map _)

end Deterministic

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [DecidableEq V] [DecidableEq C]

/-- Collect the coordinates still missing on the boundary. -/
@[expose] noncomputable def missing (Φ : CSPFormula V Q C) (T F : Finset C) :
    Budgeted (Finset V) :=
  (collect (fun _ => True) (scopeVisits Φ T) ∅).bind fun U =>
    collect (fun v => v ∉ U) (scopeVisits Φ F) ∅

omit [DecidableEq C] in
lemma missing_computes (Φ : CSPFormula V Q C) (T F : Finset C) :
    (missing Φ T F).Computes (scopePlan Φ T F false) := by
  unfold missing scopePlan
  exact (collect_computes _ _ _).bind (collect_computes _ _ _)

/-- The three list scans of an accepted vertex, each interruptible at every visit. -/
@[expose] noncomputable def expand (Φ : CSPFormula V Q C) (𝒞 R : Finset C) (c : C)
    (s : TreeFrontier C) : Budgeted (TreeFrontier C) :=
  let near := c :: depList Φ 𝒞 c
  (collect (fun _ => True) near s.blocked).bind fun mark =>
    (delete near s.queue).bind fun trim =>
      (collect (fun x => x ∉ mark ∧ x ∉ R) (twoHopList Φ 𝒞 c) trim).map 0 fun add =>
        ⟨add, mark⟩

lemma expand_computes (Φ : CSPFormula V Q C) (𝒞 R : Finset C) (c : C) (s : TreeFrontier C) :
    (expand Φ 𝒞 R c s).Computes (expandFrontier Φ 𝒞 R c s) := by
  rw [expand, expandFrontier, Nat.add_assoc]
  exact (collect_computes _ _ _).bind ((delete_computes _ _).bind
    ((collect_computes _ _ _).map _))

variable [LinearOrder C]

/-- Build the recursive subinstances, one neighborhood entry or prefix at a time. -/
@[expose] noncomputable def subproblems (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) : Budgeted (List (Finset C × C)) :=
  (collect (fun d => d ∈ 𝒞) (T.toList.flatMap (neighborhoodVisits Φ 𝒞)) ∅).bind fun N =>
    (delete N.toList 𝒞).bind fun base =>
      children ((N.erase c₀).sort (· ≤ ·)) base

theorem subproblems_computes (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    (subproblems Φ 𝒞 c₀ T).Computes (buildChildren Φ 𝒞 c₀ T) := by
  rw [subproblems, buildChildren, neighborhoodScan, Nat.add_assoc]
  exact (collect_computes _ _ _).bind ((delete_computes _ _).bind (children_computes _ _))

/-- Execute the trace stack construction, charging each candidate and frontier scan. -/
@[expose] noncomputable def trace (Φ : CSPFormula V Q C) (𝒞 S : Finset C) :
    ℕ → Finset C → TreeFrontier C → List C → Budgeted (List C)
  | 0, _, _, rev => ret rev
  | n + 1, R, s, rev =>
    if h : s.queue.Nonempty then
      let c := s.queue.min' h
      if c ∈ S then
        before 0 1 fun _ => (expand Φ 𝒞 R c s).bind fun e =>
          trace Φ 𝒞 S n R e (c :: rev)
      else
        before 0 1 fun _ =>
          trace Φ 𝒞 S n (insert c R) ⟨s.queue.erase c, s.blocked⟩ (c :: rev)
    else ret rev

private lemma trace_computes (Φ : CSPFormula V Q C) (𝒞 S : Finset C)
    (n : ℕ) (R : Finset C) (s : TreeFrontier C) (rev : List C) :
    (trace Φ 𝒞 S n R s rev).Computes (recordTrace Φ 𝒞 S n R s rev) := by
  induction n generalizing R s rev with
  | zero => exact ret_computes rev
  | succ n ih =>
    rw [trace, recordTrace]
    by_cases h : s.queue.Nonempty
    · simp only [dite_eq_left h]
      split_ifs
      · rw [before, Nat.add_comm _ 1, Nat.add_comm _ (expandFrontier _ _ _ _ _).2]
        exact (compute_computes 1 _).bind ((expand_computes _ _ _ _ _).bind (ih _ _ _))
      · rw [before, Nat.add_comm _ 1]
        exact (compute_computes 1 _).bind (ih _ _ _)
    · rw [dite_eq_right h, dite_eq_right h]
      exact ret_computes rev

/-- Recompute the rejection list, stopping immediately if a visit cannot be paid for. -/
@[expose] noncomputable def rejected (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) : Budgeted (Finset C) :=
  let stack := before 0 1 fun _ => (expand Φ 𝒞 ∅ c₀ ⟨∅, ∅⟩).bind fun e =>
    trace Φ 𝒞 T 𝒞.card ∅ e [c₀]
  stack.bind fun rev => collect (fun c => c ∉ T) rev ∅

theorem rejected_computes (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    (rejected Φ 𝒞 c₀ T).Computes (rejectedScan Φ 𝒞 c₀ T) := by
  have hstack :
      (before 0 1 fun _ => (expand Φ 𝒞 ∅ c₀ ⟨∅, ∅⟩).bind fun e =>
        trace Φ 𝒞 T 𝒞.card ∅ e [c₀]).Computes (routeTrace Φ 𝒞 c₀ T) := by
    rw [before, routeTrace, Nat.add_comm _ 1, Nat.add_comm _ (expandFrontier _ _ _ _ _).2]
    exact (compute_computes 1 _).bind
      ((expand_computes _ _ _ _ _).bind (trace_computes _ _ _ _ _ _ _))
  exact hstack.bind (collect_computes _ _ _)

/-- Reserve the steps of a sequence of deterministic operations in execution order. -/
lemma split_steps {α : Type*} (m n : ℕ) (μ : CostedPMF α) :
    addCost 0 (m + n) μ = addCost 0 m (addCost 0 n μ) := by
  rw [addCost, addCost, addCost, PMF.map_comp]
  refine congrArg (fun f => μ.map f) (funext fun x => ?_)
  simp only [Function.comp_apply, Nat.add_zero, Nat.add_assoc, Nat.add_comm m n]

end Papers.arxiv_2608_08616.Budgeted
