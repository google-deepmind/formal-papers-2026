/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Flow.EssentialCut
public import Papers.arxiv_2608_30945.RAM.Bridge.Instances
public import Papers.arxiv_2608_30945.RAM.Bridge.ReturnArc
public import Papers.arxiv_2608_30945.Statement.RunningTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Range
import Papers.arxiv_2608_30945.Cuts.Essential
import Papers.arxiv_2608_30945.Flow.Augment
import Papers.arxiv_2608_30945.Flow.EssentialFlow
import Papers.arxiv_2608_30945.Flow.EssentialNetwork
import Papers.arxiv_2608_30945.RAM.Call.Oracle

/-!
# Bridging minimum-cost flow answers for Proposition 3.2 (`essentialFlowInstance`)

Connects the minimum-cost flow instance `essentialFlowInstance adj ts v` (the vertex-splitting
network `H` of Proposition 3.2 with a return arc `(s_out, s_in)` of capacity `K = ts.length + 1`
and cost `-1`) to `Algorithm.essentialNetwork`, `Algorithm.residualReachSet`, and `IsEssential`.

## Main definitions

* `reachStep`, `reachOfFlow`: computable backward reachability to a target node in the residual
  graph given by an arc list and integer flow values.
* `essentialTerminalsOfFlow`: the terminals passing the Proposition 3.2 separator test on
  `reachOfFlow`.
* `essentialFlowOfFeasible`: aggregates an integral feasible flow of `essentialFlowInstance` into
  a `MaxFlow.network (essentialNetwork adj ts v)` flow.

## Main results

* `essentialFlowInstance_isValid`: well-formedness of `essentialFlowInstance adj ts v`.
* `essentialFlowInstance_zero_isFeasible`, `essentialFlowInstance_answer_exists_minCostFlow`,
  `essentialFlowInstance_answer_ne_zero`: zero flow is feasible, so a correct answer is never `[0]`
  and encodes an integral minimum-cost flow.
* `essentialFlowOfFeasible_isMaxFlow`: an integral minimum-cost flow of `essentialFlowInstance`
  aggregates to a maximum flow of `MaxFlow.network (essentialNetwork adj ts v)`.
* `getD_reachOfFlow_iff`: `reachOfFlow` decides `Relation.ReflTransGen (HasResidualArc ...)`.
* `reachOfFlow_iff_mem_residualReachSet`: `reachOfFlow` on the non-return arcs agrees with
  `Algorithm.residualReachSet` of the aggregated flow.
* `essential_mem_test_iff`, `mem_essentialTerminalsOfFlow_iff`,
  `essentialInput_isEssentialList_of_minCostFlow`: the separator membership test on `reachOfFlow`
  decides `IsEssential` (Proposition 3.2).

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open MinCostFlow MaxFlow Cslib.Algorithms.Lean.MaxFlow

section ReachDefs

/-- One pass of backward residual reachability propagation over `(edges, flows)`: if a node can
reach the target along a forward or backward residual arc to an already-marked node, mark it. -/
@[expose] def reachStep (edges : List Edge) (flows : List ℤ) (reached : List Bool) : List Bool :=
  (edges.zip flows).foldl (fun acc ef =>
    let e := ef.1
    let val := ef.2
    let acc₁ := if val < e.upper && acc.getD e.head false then acc.set e.tail true else acc
    if 0 < val && acc₁.getD e.tail false then acc₁.set e.head true else acc₁) reached

/-- Computable residual reachability to `target` in an `N`-node graph given by `edges` and integer
flow values `flows`: entry `z` is `true` iff `target` is reachable from `z` in the residual graph.
-/
@[expose] def reachOfFlow (N : ℕ) (edges : List Edge) (flows : List ℤ) (target : ℕ) :
    List Bool :=
  (reachStep edges flows)^[N] ((List.replicate N false).set target true)

/-- The terminals passing the Proposition 3.2 separator test (`t_out ∈ Reach` and `t_in ∉ Reach`)
for an integer flow `flows` on `essentialFlowInstance adj ts v`. -/
@[expose] def essentialTerminalsOfFlow (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ)
    (flows : List ℤ) : List ℕ :=
  let R := reachOfFlow (2 * adj.length + 2)
    (essentialFlowInstance adj ts v).edges.dropLast flows (2 * adj.length + 1)
  ts.filter fun t => R.getD (2 * t + 1) false && !R.getD (2 * t) false

end ReachDefs

section Reachability

private theorem getD_set_bool {bs : List Bool} {w x : ℕ} (hw : w < bs.length) (d : Bool) :
    (bs.set w true).getD x d = if x = w then true else bs.getD x d := by
  by_cases hx : x < bs.length
  · have hx' : x < (bs.set w true).length := by rw [List.length_set]; exact hx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some, List.getElem_set]
    by_cases hxw : x = w
    · subst hxw; simp only [↓reduceIte]
    · have hwx : w ≠ x := Ne.symm hxw
      simp only [hxw, hwx, ↓reduceIte]
  · have hge : bs.length ≤ x := Nat.le_of_not_lt hx
    have hge' : (bs.set w true).length ≤ x := by rw [List.length_set]; exact hge
    have hxw : x ≠ w := by omega
    simp only [List.getD, List.getElem?_eq_none hge', List.getElem?_eq_none hge, Option.getD_none,
      hxw, ↓reduceIte]

private def stepPair (acc : List Bool) (ef : Edge × ℤ) : List Bool :=
  let e := ef.1
  let val := ef.2
  let acc₁ := if val < e.upper && acc.getD e.head false then acc.set e.tail true else acc
  if 0 < val && acc₁.getD e.tail false then acc₁.set e.head true else acc₁

private theorem length_stepPair (acc : List Bool) (ef : Edge × ℤ) :
    (stepPair acc ef).length = acc.length := by
  unfold stepPair
  dsimp only
  split_ifs <;> simp only [List.length_set]

private theorem set_getD_mono (bs : List Bool) (w x : ℕ) (h : bs.getD x false = true) :
    (bs.set w true).getD x false = true := by
  by_cases hw : w < bs.length
  · rw [getD_set_bool hw]; split_ifs
    · rfl
    · exact h
  · rw [List.getD_eq_getElem?_getD] at h ⊢
    rw [List.getElem?_set]
    split_ifs with heq
    · subst heq
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hw)] at h
      exact absurd h (by decide)
    · exact h

private theorem set_getD_sound {P : ℕ → Prop} {bs : List Bool} {w : ℕ}
    (hP : ∀ x, bs.getD x false = true → P x) (hw : P w) :
    ∀ x, (bs.set w true).getD x false = true → P x := by
  intro x hx
  by_cases hlt : w < bs.length
  · rw [getD_set_bool hlt] at hx
    by_cases hxw : x = w
    · exact hxw ▸ hw
    · rw [ite_eq_right hxw] at hx; exact hP x hx
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set] at hx
    split_ifs at hx with heq
    · exact heq ▸ hw
    · exact hP x (by rwa [List.getD_eq_getElem?_getD])

private def stepFwd (acc : List Bool) (ef : Edge × ℤ) : List Bool :=
  if ef.2 < ef.1.upper && acc.getD ef.1.head false then acc.set ef.1.tail true else acc

private theorem stepPair_eq (acc : List Bool) (ef : Edge × ℤ) :
    stepPair acc ef =
      if 0 < ef.2 && (stepFwd acc ef).getD ef.1.tail false then
        (stepFwd acc ef).set ef.1.head true
      else stepFwd acc ef :=
  rfl

private theorem stepPair_mono (acc : List Bool) (ef : Edge × ℤ) {x : ℕ}
    (hx : acc.getD x false = true) : (stepPair acc ef).getD x false = true := by
  have h1 : (stepFwd acc ef).getD x false = true := by
    unfold stepFwd
    split_ifs
    · exact set_getD_mono acc ef.1.tail x hx
    · exact hx
  rw [stepPair_eq]
  split_ifs
  · exact set_getD_mono (stepFwd acc ef) ef.1.head x h1
  · exact h1

private theorem foldl_stepPair_length (l : List (Edge × ℤ)) (acc : List Bool) :
    (l.foldl stepPair acc).length = acc.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons ef rest ih =>
    simp only [List.foldl_cons, ih, length_stepPair]

private theorem foldl_stepPair_mono (l : List (Edge × ℤ)) (acc : List Bool) {x : ℕ}
    (hx : acc.getD x false = true) : (l.foldl stepPair acc).getD x false = true := by
  induction l generalizing acc with
  | nil => exact hx
  | cons ef rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (stepPair_mono acc ef hx)

/-- `reachStep` preserves the length of the reached-flags list. -/
theorem length_reachStep (edges : List Edge) (flows : List ℤ) (reached : List Bool) :
    (reachStep edges flows reached).length = reached.length :=
  foldl_stepPair_length (edges.zip flows) reached

/-- `reachOfFlow N edges flows target` has length `N`. -/
theorem length_reachOfFlow (N : ℕ) (edges : List Edge) (flows : List ℤ) (target : ℕ) :
    (reachOfFlow N edges flows target).length = N := by
  have hiter : ∀ k (l : List Bool), ((reachStep edges flows)^[k] l).length = l.length := by
    intro k
    induction k with
    | zero => intro l; rfl
    | succ k ih =>
      intro l
      rw [Function.iterate_succ_apply', length_reachStep, ih]
  unfold reachOfFlow
  rw [hiter, List.length_set, List.length_replicate]

private theorem reachStep_mono (edges : List Edge) (flows : List ℤ) (reached : List Bool) {x : ℕ}
    (hx : reached.getD x false = true) : (reachStep edges flows reached).getD x false = true :=
  foldl_stepPair_mono (edges.zip flows) reached hx

private theorem reachStep_iterate_mono (edges : List Edge) (flows : List ℤ) {k m : ℕ} (hkm : k ≤ m)
    (init : List Bool) {x : ℕ} (hx : ((reachStep edges flows)^[k] init).getD x false = true) :
    ((reachStep edges flows)^[m] init).getD x false = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => exact hx
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact reachStep_mono edges flows _ ih

private theorem stepPair_sound {edges : List Edge} {flows : List ℤ} {target : ℕ}
    {acc : List Bool} {ef : Edge × ℤ} (hef : ef ∈ edges.zip flows)
    (hsound : ∀ x, acc.getD x false = true →
      Relation.ReflTransGen (HasResidualArc edges flows) x target) :
    ∀ x, (stepPair acc ef).getD x false = true →
      Relation.ReflTransGen (HasResidualArc edges flows) x target := by
  have h1_sound : ∀ x, (stepFwd acc ef).getD x false = true →
      Relation.ReflTransGen (HasResidualArc edges flows) x target := by
    unfold stepFwd
    split_ifs with hcond
    · obtain ⟨hlt, hhead⟩ := Bool.and_eq_true_iff.mp hcond
      exact set_getD_sound hsound
        (Relation.ReflTransGen.head ⟨ef, hef, Or.inl ⟨rfl, rfl, decide_eq_true_eq.mp hlt⟩⟩
          (hsound _ hhead))
    · exact hsound
  intro x hx
  rw [stepPair_eq] at hx
  split_ifs at hx with hcond
  · obtain ⟨hpos, htail⟩ := Bool.and_eq_true_iff.mp hcond
    exact set_getD_sound h1_sound
      (Relation.ReflTransGen.head ⟨ef, hef, Or.inr ⟨rfl, rfl, decide_eq_true_eq.mp hpos⟩⟩
        (h1_sound _ htail)) x hx
  · exact h1_sound x hx

private theorem reachStep_sound {edges : List Edge} {flows : List ℤ} {target : ℕ}
    {acc : List Bool}
    (hsound : ∀ x, acc.getD x false = true →
      Relation.ReflTransGen (HasResidualArc edges flows) x target) :
    ∀ x, (reachStep edges flows acc).getD x false = true →
      Relation.ReflTransGen (HasResidualArc edges flows) x target := by
  have hfold : ∀ (l : List (Edge × ℤ)) (a : List Bool),
      (∀ ef ∈ l, ef ∈ edges.zip flows) →
      (∀ x, a.getD x false = true →
        Relation.ReflTransGen (HasResidualArc edges flows) x target) →
      ∀ x, (l.foldl stepPair a).getD x false = true →
        Relation.ReflTransGen (HasResidualArc edges flows) x target := by
    intro l
    induction l with
    | nil => intro a _ ha; exact ha
    | cons ef rest ih =>
      intro a hmem ha
      simp only [List.foldl_cons]
      exact ih (stepPair a ef)
        (fun y hy => hmem y (List.mem_cons_of_mem ef hy))
        (stepPair_sound (hmem ef List.mem_cons_self) ha)
  exact hfold (edges.zip flows) acc (fun _ h => h) hsound

private theorem stepPair_marks {N : ℕ} {acc : List Bool} (hlen : acc.length = N)
    {ef : Edge × ℤ} (hends : ef.1.tail < N ∧ ef.1.head < N) {a b : ℕ}
    (hb : acc.getD b false = true)
    (hstep : IsFwdResidualArc ef.1 ef.2 a b ∨ IsBwdResidualArc ef.1 ef.2 a b) :
    (stepPair acc ef).getD a false = true := by
  have hlen₁ : (stepFwd acc ef).length = N := by
    unfold stepFwd; split_ifs <;> simp only [List.length_set, hlen]
  rw [stepPair_eq]
  rcases hstep with ⟨rfl, rfl, hlt⟩ | ⟨rfl, rfl, hpos⟩
  · have hcond : (decide (ef.2 < ef.1.upper) && acc.getD ef.1.head false) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, hlt, hb, and_self]
    have hacc₁ : stepFwd acc ef = acc.set ef.1.tail true := by
      unfold stepFwd; rw [ite_eq_left hcond]
    have h1 : (stepFwd acc ef).getD ef.1.tail false = true := by
      rw [hacc₁, getD_set_bool (hlen.symm ▸ hends.left), ite_eq_left rfl]
    split_ifs
    · exact set_getD_mono (stepFwd acc ef) ef.1.head ef.1.tail h1
    · exact h1
  · have hb₁ : (stepFwd acc ef).getD ef.1.tail false = true := by
      unfold stepFwd
      split_ifs
      · exact set_getD_mono acc ef.1.tail ef.1.tail hb
      · exact hb
    have hcond : (decide (0 < ef.2) && (stepFwd acc ef).getD ef.1.tail false) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, hpos, hb₁, and_self]
    rw [ite_eq_left hcond, getD_set_bool (hlen₁.symm ▸ hends.right), ite_eq_left rfl]

private theorem reachStep_backward_step {N : ℕ} {edges : List Edge} {flows : List ℤ}
    (hends : ∀ e ∈ edges, e.tail < N ∧ e.head < N) {acc : List Bool} (hlen : acc.length = N)
    {a b : ℕ} (hb : acc.getD b false = true) (hab : HasResidualArc edges flows a b) :
    (reachStep edges flows acc).getD a false = true := by
  obtain ⟨ef, hef, hstep⟩ := hab
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hef
  have hef_ends : ef.1.tail < N ∧ ef.1.head < N := hends ef.1 (List.of_mem_zip hef).left
  unfold reachStep
  rw [hsplit, List.foldl_append, List.foldl_cons]
  have hlen₁ : (l₁.foldl stepPair acc).length = N := by rw [foldl_stepPair_length, hlen]
  have hb₁ : (l₁.foldl stepPair acc).getD b false = true := foldl_stepPair_mono l₁ acc hb
  have ha₁ : (stepPair (l₁.foldl stepPair acc) ef).getD a false = true :=
    stepPair_marks hlen₁ hef_ends hb₁ hstep
  exact foldl_stepPair_mono l₂ _ ha₁

private theorem reachOfFlow_complete_chain {N : ℕ} {edges : List Edge} {flows : List ℤ}
    (hends : ∀ e ∈ edges, e.tail < N ∧ e.head < N) {target : ℕ} (ht : target < N) :
    ∀ p : List ℕ, ∀ z : ℕ, p.head? = some z → p.getLast? = some target →
      (∀ e ∈ pathArcs p, HasResidualArc edges flows e.1 e.2) →
      ((reachStep edges flows)^[p.length - 1]
        ((List.replicate N false).set target true)).getD z false = true
  | [], _, hhead, _, _ => by simp only [List.head?_nil, reduceCtorEq] at hhead
  | [x], z, hhead, hlast, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    simp only [List.length_singleton, Nat.sub_self, Function.iterate_zero, id_eq]
    rw [getD_set_bool (by rw [List.length_replicate]; exact ht), ite_eq_left rfl]
  | x :: y :: rest, z, hhead, hlast, hchain => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hxy : HasResidualArc edges flows x y := hchain (x, y) List.mem_cons_self
    have hrest : ∀ e ∈ pathArcs (y :: rest), HasResidualArc edges flows e.1 e.2 :=
      fun e he => hchain e (List.mem_cons_of_mem _ he)
    have hlast' : (y :: rest).getLast? = some target := by
      simpa only [List.getLast?_cons_cons] using hlast
    have ih := reachOfFlow_complete_chain hends ht (y :: rest) y rfl hlast' hrest
    have hlen_eq : (x :: y :: rest).length - 1 = (y :: rest).length - 1 + 1 := by
      simp only [List.length_cons]; omega
    rw [hlen_eq, Function.iterate_succ_apply']
    have hlen_acc : ((reachStep edges flows)^[(y :: rest).length - 1]
        ((List.replicate N false).set target true)).length = N := by
      have hiter : ∀ k (l : List Bool), ((reachStep edges flows)^[k] l).length = l.length := by
        intro k; induction k with
        | zero => intro l; rfl
        | succ k ihk => intro l; rw [Function.iterate_succ_apply', length_reachStep, ihk]
      rw [hiter, List.length_set, List.length_replicate]
    exact reachStep_backward_step hends hlen_acc ih hxy

private theorem mem_path_lt {N : ℕ} {edges : List Edge} {flows : List ℤ}
    (hends : ∀ e ∈ edges, e.tail < N ∧ e.head < N) {target : ℕ} (ht : target < N)
    {q : List ℕ} (hlast : q.getLast? = some target)
    (harcs : ∀ e ∈ pathArcs q, HasResidualArc edges flows e.1 e.2) :
    ∀ x ∈ q, x < N := by
  have hmem_or : ∀ r : List ℕ, r.getLast? = some target →
      (∀ e ∈ pathArcs r, HasResidualArc edges flows e.1 e.2) →
      ∀ x ∈ r, x = target ∨ ∃ y, HasResidualArc edges flows x y := by
    intro r
    induction r with
    | nil => intro _ _ _ hx; simp only [List.not_mem_nil] at hx
    | cons a rest ih =>
      intro hr_last hr_arcs x hx
      cases rest with
      | nil =>
        simp only [List.mem_singleton] at hx
        simp only [List.getLast?_singleton, Option.some.injEq] at hr_last
        exact Or.inl (hx.trans hr_last)
      | cons b rest' =>
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Or.inr ⟨b, hr_arcs (x, b) List.mem_cons_self⟩
        · exact ih (by simpa only [List.getLast?_cons_cons] using hr_last)
            (fun e he => hr_arcs e (List.mem_cons_of_mem _ he)) x hmem
  intro x hx
  rcases hmem_or q hlast harcs x hx with rfl | ⟨_, ef, hef, hst⟩
  · exact ht
  · have hmem_e := (List.of_mem_zip hef).left
    rcases hst with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · exact (hends ef.1 hmem_e).left
    · exact (hends ef.1 hmem_e).right

/-- `reachOfFlow N edges flows target` marks `z` as `true` if and only if `target` is reachable
from `z` via `HasResidualArc edges flows`. -/
theorem getD_reachOfFlow_iff {N : ℕ} {edges : List Edge} {flows : List ℤ}
    (hends : ∀ e ∈ edges, e.tail < N ∧ e.head < N) {target : ℕ} (ht : target < N) (z : ℕ) :
    (reachOfFlow N edges flows target).getD z false = true ↔
      Relation.ReflTransGen (HasResidualArc edges flows) z target := by
  constructor
  · intro hz
    have hinit : ∀ x, ((List.replicate N false).set target true).getD x false = true →
        Relation.ReflTransGen (HasResidualArc edges flows) x target := by
      intro x hx
      rw [getD_set_bool (by rw [List.length_replicate]; exact ht)] at hx
      by_cases hxt : x = target
      · exact hxt ▸ Relation.ReflTransGen.refl
      · rw [ite_eq_right hxt] at hx
        by_cases hxN : x < N
        · rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hxN),
            Option.getD_some, List.getElem_replicate] at hx
          exact absurd hx (by decide)
        · rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [List.length_replicate]; omega),
            Option.getD_none] at hx
          exact absurd hx (by decide)
    have hiter : ∀ k, ∀ x,
        ((reachStep edges flows)^[k] ((List.replicate N false).set target true)).getD x false =
          true →
        Relation.ReflTransGen (HasResidualArc edges flows) x target := by
      intro k
      induction k with
      | zero => exact hinit
      | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply'] at hx
        exact reachStep_sound ih x hx
    exact hiter N z hz
  · intro hreach
    obtain ⟨p, hnd, hhead, hlast, hchain⟩ := exists_nodup_list_of_reflTransGen hreach
    have hp_lt := mem_path_lt hends ht hlast hchain
    have hlen_le : p.length ≤ N := by
      have hsub : p.toFinset ⊆ Finset.range N := fun x hx =>
        Finset.mem_range.mpr (hp_lt x (List.mem_toFinset.mp hx))
      calc p.length = p.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (Finset.range N).card := Finset.card_le_card hsub
        _ = N := Finset.card_range N
    have hmarked := reachOfFlow_complete_chain hends ht p z hhead hlast hchain
    exact reachStep_iterate_mono edges flows (by omega) _ hmarked

end Reachability

section EssentialInstance

/-- The forward arc list of `essentialFlowInstance adj ts v`, matching `Algorithm.essentialNetwork`.
-/
private def essentialArcTriples (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : List (ℕ × ℕ × ℕ) :=
  let n := adj.length
  let K := ts.length + 1
  (List.range n).map (fun x => (2 * x, 2 * x + 1, if x = v then K else 1)) ++
    [(2 * n, 2 * v, K)] ++
    (List.range n).flatMap (fun x => (adj.getD x []).map fun y => (2 * x + 1, 2 * y, K)) ++
    ts.map fun t => (2 * t + 1, 2 * n + 1, K)

private theorem essentialFlowInstance_eq_returnArc (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    essentialFlowInstance adj ts v =
      returnArcInstance (2 * adj.length + 2) (essentialArcTriples adj ts v)
        (2 * adj.length) (2 * adj.length + 1) (ts.length + 1) := by
  unfold essentialFlowInstance returnArcInstance essentialArcTriples
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_flatMap,
    Function.comp_def]

private theorem essentialArcTriples_lt {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hts_lt : ∀ t ∈ ts, t < adj.length) (hv : v < adj.length) :
    ∀ a ∈ essentialArcTriples adj ts v,
      a.1 < 2 * adj.length + 2 ∧ a.2.1 < 2 * adj.length + 2 := by
  intro a ha
  unfold essentialArcTriples at ha
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    List.mem_flatMap] at ha
  rcases ha with (((⟨x, hx, rfl⟩ | rfl) | ⟨x, hx, y, hy, rfl⟩) | ⟨t, ht, rfl⟩)
  · dsimp only; omega
  · dsimp only; omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some] at hy
    have hy_lt := hadj adj[x] (List.getElem_mem hx) y hy
    dsimp only; omega
  · have ht_lt := hts_lt t ht
    dsimp only; omega

/-- `essentialFlowInstance adj ts v` is a valid minimum-cost flow instance. -/
theorem essentialFlowInstance_isValid {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hts_lt : ∀ t ∈ ts, t < adj.length) (hv : v < adj.length) :
    (essentialFlowInstance adj ts v).IsValid := by
  rw [essentialFlowInstance_eq_returnArc]
  exact returnArcInstance_isValid (essentialArcTriples_lt hadj hts_lt hv) (by omega) (by omega)

/-- The zero flow is feasible for `essentialFlowInstance adj ts v`. -/
theorem essentialFlowInstance_zero_isFeasible (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    (essentialFlowInstance adj ts v).IsFeasible (fun _ => 0) := by
  rw [essentialFlowInstance_eq_returnArc]
  exact returnArcInstance_zero_isFeasible _ _ _ _ _

/-- A correct answer for `essentialFlowInstance adj ts v` is never `[0]` and encodes an integral
minimum-cost flow. -/
theorem essentialFlowInstance_answer_exists_minCostFlow {adj : List (List ℕ)} {ts : List ℕ}
    {v : ℕ} {out : List ℕ} (hout : (essentialFlowInstance adj ts v).IsCorrectAnswer out) :
    ∃ f : Fin (essentialFlowInstance adj ts v).m → ℤ,
      (essentialFlowInstance adj ts v).IsMinCostFlow (fun j => (f j : ℝ)) ∧
        out = 1 :: (List.finRange (essentialFlowInstance adj ts v).m).flatMap
          fun j => encodeInt (essentialFlowInstance adj ts v).limbWidth (f j) := by
  rcases hout with ⟨_, hno⟩ | hsome
  · exact absurd (essentialFlowInstance_zero_isFeasible adj ts v) (hno _)
  · exact hsome

/-- A correct answer for `essentialFlowInstance adj ts v` is never `[0]`. -/
theorem essentialFlowInstance_answer_ne_zero {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    {out : List ℕ} (hout : (essentialFlowInstance adj ts v).IsCorrectAnswer out) :
    out ≠ [0] := by
  obtain ⟨_, _, hout_eq⟩ := essentialFlowInstance_answer_exists_minCostFlow hout
  rw [hout_eq]
  intro h
  cases h

/-- Number of edges in `essentialFlowInstance adj ts v`. -/
theorem essentialFlowInstance_m (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    (essentialFlowInstance adj ts v).m =
      adj.length + 1 + (adj.map List.length).sum + ts.length + 1 := by
  have hflat : ((List.range adj.length).flatMap fun x =>
      (adj.getD x []).map fun y => arc (2 * x + 1) (2 * y) (ts.length + 1) 0).length =
      (adj.map List.length).sum := by
    rw [List.length_flatMap]
    have hmap : ((List.range adj.length).map fun x =>
        ((adj.getD x []).map fun y => arc (2 * x + 1) (2 * y) (ts.length + 1) 0).length) =
        adj.map List.length := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.length_map,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hmap]
  simp only [MinCostFlow.Instance.m, essentialFlowInstance, List.length_append, List.length_map,
    List.length_range, List.length_singleton, hflat]

/-- Every capacity and demand in `essentialFlowInstance adj ts v` has absolute value at most
`ts.length + 1`. -/
theorem essentialFlowInstance_maxCapacity_le (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    (essentialFlowInstance adj ts v).maxCapacity ≤ ts.length + 1 := by
  unfold MinCostFlow.Instance.maxCapacity
  refine foldr_max_le_of_forall fun x hx => ?_
  simp only [essentialFlowInstance, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton, List.mem_flatMap, List.mem_replicate] at hx
  rcases hx with ⟨e, he, rfl⟩ | ⟨d, ⟨_, rfl⟩, rfl⟩
  · rcases he with ((((⟨u, _, rfl⟩ | rfl) | ⟨u, _, y, _, rfl⟩) | ⟨t, _, rfl⟩) | rfl) <;>
      simp only [arc, Int.natAbs_zero, Int.natAbs_natCast]
    · split_ifs <;> omega
    · omega
    · omega
    · omega
    · omega
  · omega

/-- Every cost in `essentialFlowInstance adj ts v` has absolute value at most `1`. -/
theorem essentialFlowInstance_maxCost_le (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    (essentialFlowInstance adj ts v).maxCost ≤ 1 := by
  unfold MinCostFlow.Instance.maxCost
  refine foldr_max_le_of_forall fun x hx => ?_
  simp only [essentialFlowInstance, List.mem_map, List.mem_append, List.mem_range,
    List.mem_singleton, List.mem_flatMap] at hx
  obtain ⟨e, he, rfl⟩ := hx
  rcases he with ((((⟨u, _, rfl⟩ | rfl) | ⟨u, _, y, _, rfl⟩) | ⟨t, _, rfl⟩) | rfl) <;>
    simp only [arc] <;> decide

/-- Every flow in `essentialNetwork adj ts v` has value in `[0, ts.length + 1]`. -/
private theorem essentialNetwork_flow_value_bounds {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length) (hv : v < adj.length)
    (g : (network (Algorithm.essentialNetwork adj ts v)
      (Algorithm.essSrcNode adj ts v) (Algorithm.essSinkNode adj ts v)).Flow) :
    0 ≤ g.value ∧ g.value ≤ (ts.length + 1 : ℕ) := by
  have hlen : (Algorithm.essentialNetwork adj ts v).length = 2 * adj.length + 2 :=
    Algorithm.length_essentialNetwork adj ts v
  have hin : ∑ u : Fin (Algorithm.essentialNetwork adj ts v).length,
      (g u (Algorithm.essSrcNode adj ts v) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hle := g.le_cap u (Algorithm.essSrcNode adj ts v)
    dsimp only [network, Algorithm.essSrcNode] at hle
    rw [Algorithm.entry_essentialNetwork_into_src hadj ts hv u.1] at hle
    have h0 : g u (Algorithm.essSrcNode adj ts v) = 0 := Nat.eq_zero_of_le_zero hle
    rw [h0, Nat.cast_zero]
  let vIn : Fin (Algorithm.essentialNetwork adj ts v).length :=
    ⟨2 * v, by rw [hlen]; omega⟩
  have hout : ∑ w : Fin (Algorithm.essentialNetwork adj ts v).length,
      (g (Algorithm.essSrcNode adj ts v) w : ℤ) = (g (Algorithm.essSrcNode adj ts v) vIn : ℤ) := by
    rw [Finset.sum_eq_single vIn]
    · intro w _ hne
      have hle := g.le_cap (Algorithm.essSrcNode adj ts v) w
      dsimp only [network, Algorithm.essSrcNode] at hle
      rw [Algorithm.entry_essentialNetwork_src adj ts v (Nat.lt_of_lt_of_eq w.2 hlen),
        ite_eq_right (fun h => hne (Fin.ext h))] at hle
      have h0 : g (Algorithm.essSrcNode adj ts v) w = 0 := Nat.eq_zero_of_le_zero hle
      rw [h0, Nat.cast_zero]
    · intro h; exact absurd (Finset.mem_univ vIn) h
  have hval : g.value = (g (Algorithm.essSrcNode adj ts v) vIn : ℤ) := by
    unfold Network.Flow.value Network.Flow.netOut
    dsimp only [network]
    rw [hin, hout, sub_zero]
  have hle_K : g (Algorithm.essSrcNode adj ts v) vIn ≤ ts.length + 1 := by
    have hle := g.le_cap (Algorithm.essSrcNode adj ts v) vIn
    dsimp only [network, Algorithm.essSrcNode, vIn] at hle
    rw [Algorithm.entry_essentialNetwork_src adj ts v (by omega), ite_eq_left rfl] at hle
    exact hle
  rw [hval]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr hle_K⟩

/-- Aggregate an integral feasible flow `f` of `essentialFlowInstance adj ts v` into a flow of
`MaxFlow.network (essentialNetwork adj ts v)`. -/
def essentialFlowOfFeasible {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hts_lt : ∀ t ∈ ts, t < adj.length) (hv : v < adj.length)
    (f : Fin (essentialFlowInstance adj ts v).m → ℤ)
    (hf : (essentialFlowInstance adj ts v).IsFeasible (fun j => (f j : ℝ))) :
    (network (Algorithm.essentialNetwork adj ts v)
      (Algorithm.essSrcNode adj ts v) (Algorithm.essSinkNode adj ts v)).Flow :=
  let heq := essentialFlowInstance_eq_returnArc adj ts v
  returnArcAggFlow (essentialArcTriples_lt hadj hts_lt hv) rfl rfl
    (f := fun j => f (j.cast (congrArg MinCostFlow.Instance.m heq).symm))
    (isFeasible_of_eq heq hf)

/-- If `f` is an integral minimum-cost flow of `essentialFlowInstance adj ts v`, then its
aggregation `essentialFlowOfFeasible` is a maximum flow of `essentialNetwork adj ts v`. -/
theorem essentialFlowOfFeasible_isMaxFlow {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hts_lt : ∀ t ∈ ts, t < adj.length) (hv : v < adj.length)
    (f : Fin (essentialFlowInstance adj ts v).m → ℤ)
    (hf : (essentialFlowInstance adj ts v).IsMinCostFlow (fun j => (f j : ℝ))) :
    (essentialFlowOfFeasible hadj hts_lt hv f hf.left).IsMaxFlow := by
  unfold essentialFlowOfFeasible
  have heq := essentialFlowInstance_eq_returnArc adj ts v
  exact returnArcAggFlow_isMaxFlow (s := 2 * adj.length) (t := 2 * adj.length + 1)
    (essentialArcTriples_lt hadj hts_lt hv) (by omega) rfl rfl
    (essentialNetwork_flow_value_bounds hadj hv) (isMinCostFlow_of_eq heq hf)

/-- Residual reachability `reachOfFlow` on the non-return arcs of `essentialFlowInstance adj ts v`
agrees with `Algorithm.residualReachSet` of the aggregated flow. -/
theorem reachOfFlow_iff_mem_residualReachSet {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hts_lt : ∀ t ∈ ts, t < adj.length) (hv : v < adj.length)
    (f : Fin (essentialFlowInstance adj ts v).m → ℤ)
    (hf : (essentialFlowInstance adj ts v).IsFeasible (fun j => (f j : ℝ)))
    (z : Fin (Algorithm.essentialNetwork adj ts v).length) :
    (reachOfFlow (2 * adj.length + 2)
      (essentialFlowInstance adj ts v).edges.dropLast
      ((List.finRange (essentialFlowInstance adj ts v).m).map f)
      (2 * adj.length + 1)).getD z.1 false = true ↔
      z ∈ Algorithm.residualReachSet (essentialFlowOfFeasible hadj hts_lt hv f hf) := by
  have hvalid := essentialFlowInstance_isValid hadj hts_lt hv
  have hends : ∀ e ∈ (essentialFlowInstance adj ts v).edges.dropLast,
      e.tail < 2 * adj.length + 2 ∧ e.head < 2 * adj.length + 2 := fun e he =>
    hvalid.left e (List.dropLast_subset _ he)
  rw [getD_reachOfFlow_iff hends (by omega) z.1, Algorithm.mem_residualReachSet]
  have hstep : ∀ a b : Fin (Algorithm.essentialNetwork adj ts v).length,
      HasResidualArc (essentialFlowInstance adj ts v).edges.dropLast
        ((List.finRange (essentialFlowInstance adj ts v).m).map f) a.1 b.1 ↔
        0 < (essentialFlowOfFeasible hadj hts_lt hv f hf).resCap a b := by
    intro a b
    have heq := essentialFlowInstance_eq_returnArc adj ts v
    have hres := hasResidualArc_iff_resCap_pos (s := 2 * adj.length) (t := 2 * adj.length + 1)
      (essentialArcTriples_lt hadj hts_lt hv)
      (sF := Algorithm.essSrcNode adj ts v) (tF := Algorithm.essSinkNode adj ts v) rfl rfl
      (f := fun j => f (j.cast (congrArg MinCostFlow.Instance.m heq).symm))
      (isFeasible_of_eq heq hf) a b
    have hmap_eq := zip_dropLast_of_eq heq f
    rw [HasResidualArc, hmap_eq]
    exact hres
  have hlen : (Algorithm.essentialNetwork adj ts v).length = 2 * adj.length + 2 :=
    Algorithm.length_essentialNetwork adj ts v
  constructor
  · intro hrt
    have hlift : ∀ a : ℕ, (ha : a < (Algorithm.essentialNetwork adj ts v).length) →
        Relation.ReflTransGen
          (HasResidualArc (essentialFlowInstance adj ts v).edges.dropLast
            ((List.finRange (essentialFlowInstance adj ts v).m).map f))
          a (2 * adj.length + 1) →
        Relation.ReflTransGen
          (fun u w => 0 < (essentialFlowOfFeasible hadj hts_lt hv f hf).resCap u w)
          ⟨a, ha⟩ (Algorithm.essSinkNode adj ts v) := by
      intro a ha h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head x y hxy _ ih =>
        have hy_lt : y < (Algorithm.essentialNetwork adj ts v).length := by
          obtain ⟨ef, hef, hst⟩ := hxy
          have he := hends ef.1 (List.of_mem_zip hef).left
          rcases hst with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
        exact Relation.ReflTransGen.head ((hstep ⟨x, ha⟩ ⟨y, hy_lt⟩).mp hxy) (ih hy_lt)
    exact hlift z.1 z.2 hrt
  · intro hrt
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hab _ ih =>
      exact Relation.ReflTransGen.head ((hstep a b).mpr hab) ih

/-- **Proposition 3.2** (membership test on `reachOfFlow`): under the hypotheses of
`essentialTerminals_spec`, a terminal `t` satisfies `t ∈ ts`, `t_out ∈ Reach`, and `t_in ∉ Reach`
for `Reach = reachOfFlow ...` of an integral minimum-cost flow of `essentialFlowInstance` if and
only if `t` is essential for `v`. -/
theorem essential_mem_test_iff {adj : List (List ℕ)} {ts : List ℕ} {v t : Fin adj.length}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = [])
    (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts)
    (f : Fin (essentialFlowInstance adj ts v).m → ℤ)
    (hf : (essentialFlowInstance adj ts v).IsMinCostFlow (fun j => (f j : ℝ))) :
    let R := reachOfFlow (2 * adj.length + 2)
      (essentialFlowInstance adj ts v).edges.dropLast
      ((List.finRange (essentialFlowInstance adj ts v).m).map f)
      (2 * adj.length + 1)
    ((t : ℕ) ∈ ts ∧ R.getD (2 * (t : ℕ) + 1) false = true ∧ R.getD (2 * (t : ℕ)) false = false) ↔
      IsEssential (graphOf adj) (terminalSetOf adj.length ts) t v := by
  intro R
  have hf_max := essentialFlowOfFeasible_isMaxFlow hadj hts_lt v.isLt f hf
  have hcut := Algorithm.proposition_3_2_cut_eq_tightestMinCut hadj hterm hts_lt hv rfl rfl hf_max
  have hout : R.getD (2 * (t : ℕ) + 1) false = true ↔
      Algorithm.essOutNode adj ts v t ∈
        Algorithm.residualReachSet (essentialFlowOfFeasible hadj hts_lt v.isLt f hf.left) :=
    reachOfFlow_iff_mem_residualReachSet hadj hts_lt v.isLt f hf.left
      (Algorithm.essOutNode adj ts v t)
  have hin : R.getD (2 * (t : ℕ)) false = false ↔
      Algorithm.essInNode adj ts v t ∉
        Algorithm.residualReachSet (essentialFlowOfFeasible hadj hts_lt v.isLt f hf.left) := by
    rw [Bool.eq_false_iff]
    exact not_congr
      (reachOfFlow_iff_mem_residualReachSet hadj hts_lt v.isLt f hf.left
        (Algorithm.essInNode adj ts v t))
  have hv_nt : v ∉ terminalSetOf adj.length ts := by
    simpa only [terminalSetOf, Finset.mem_filter, Finset.mem_univ, true_and] using hv
  rw [hout, hin]
  constructor
  · rintro ⟨ht_mem, hout_r, hin_nr⟩
    have htT : t ∈ terminalSetOf adj.length ts := by
      simp only [terminalSetOf, Finset.mem_filter, Finset.mem_univ, true_and]; exact ht_mem
    have htS : t ∈ (tightestMinCut (graphOf adj) (terminalSetOf adj.length ts) v).S := by
      rw [← hcut, Algorithm.mem_prop32Cut_S]
      exact ⟨hin_nr, hout_r⟩
    exact (lemma_3_1 (graphOf adj) (terminalSetOf adj.length ts) hv_nt htT).mpr htS
  · intro hess
    have htS : t ∈ (tightestMinCut (graphOf adj) (terminalSetOf adj.length ts) v).S :=
      (lemma_3_1 (graphOf adj) (terminalSetOf adj.length ts) hv_nt hess.mem).mp hess
    rw [← hcut, Algorithm.mem_prop32Cut_S] at htS
    have ht_mem : (t : ℕ) ∈ ts := by
      simpa only [terminalSetOf, Finset.mem_filter, Finset.mem_univ, true_and] using hess.mem
    exact ⟨ht_mem, htS.right, htS.left⟩

/-- Membership in `essentialTerminalsOfFlow` characterizes `IsEssential`. -/
theorem mem_essentialTerminalsOfFlow_iff {adj : List (List ℕ)} {ts : List ℕ} {v t : Fin adj.length}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = [])
    (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts)
    (f : Fin (essentialFlowInstance adj ts v).m → ℤ)
    (hf : (essentialFlowInstance adj ts v).IsMinCostFlow (fun j => (f j : ℝ))) :
    (t : ℕ) ∈ essentialTerminalsOfFlow adj ts v
        ((List.finRange (essentialFlowInstance adj ts v).m).map f) ↔
      IsEssential (graphOf adj) (terminalSetOf adj.length ts) t v := by
  unfold essentialTerminalsOfFlow
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
  exact essential_mem_test_iff hadj hterm hts_lt hv f hf

/-- For a valid `EssentialInput` and any integral minimum-cost flow of `essentialFlowInstance`,
`essentialTerminalsOfFlow` satisfies `EssentialInput.IsEssentialList`. -/
theorem essentialInput_isEssentialList_of_minCostFlow {x : EssentialInput} (hx : x.IsValid)
    (f : Fin (essentialFlowInstance x.adj x.terminals x.vertex).m → ℤ)
    (hf : (essentialFlowInstance x.adj x.terminals x.vertex).IsMinCostFlow (fun j => (f j : ℝ))) :
    x.IsEssentialList (essentialTerminalsOfFlow x.adj x.terminals x.vertex
      ((List.finRange (essentialFlowInstance x.adj x.terminals x.vertex).m).map f)) where
  nodup := hx.terminals_nodup.filter _
  lt t ht := hx.terminals_lt t (List.mem_filter.mp ht).left
  mem_iff t v hv := by
    have hv_eq : v = ⟨x.vertex, hx.vertex_lt⟩ := Fin.ext hv
    rw [hv_eq]
    exact mem_essentialTerminalsOfFlow_iff (v := ⟨x.vertex, hx.vertex_lt⟩) (t := t)
      hx.adj_lt hx.terminals_sink hx.terminals_lt hx.vertex_not_mem f hf

end EssentialInstance

end Papers.arxiv_2608_30945.RAM

end
