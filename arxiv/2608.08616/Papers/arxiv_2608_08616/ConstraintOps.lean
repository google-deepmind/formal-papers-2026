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

public import Papers.arxiv_2608_08616.BasicCore
public import Papers.arxiv_2608_08616.CostedLoop

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive Operations on Assignments and Constraints

This module defines the cost-tracked primitive operations from which the algorithms of
Sections 5 and 6 of Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`) are composed
(Section 2, `sec:computational-model`):

1. **Costed list traversal (`costFold`)**: run a cost-tracked body once for every list entry.
2. **Scope draws (`drawVars`)**: draw a fresh uniform value for every listed variable, one step
   per variable. Its output law is the product law on the listed coordinates
   (`costExp_drawVars`), written through the coordinate patching `patchAssign`.
3. **Constraint evaluation (`checkConstraint`)**: one oracle query, preceded by one step for every
   scope variable to prepare the query and followed by one step to read the answer.
4. **Families and local draws**: `checkFamily` runs each requested test, and `drawChecked`
   returns the freshly drawn configuration together with its already computed violation bit.
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_08616

/-! ### 1. Costed List Traversal -/

section CostFold

variable {α σ : Type*}

/-- Run the cost-tracked `body` once for every entry of a list, threading a state. -/
@[expose] noncomputable def costFold (body : α → σ → CostedPMF σ) : List α → σ → CostedPMF σ
  | [], s => costPure s
  | x :: L, s => costBind (body x s) (costFold body L)

lemma costExp_costFold_nil (a b : ℝ≥0∞) (body : α → σ → CostedPMF σ) (s : σ) (g : σ → ℝ≥0∞) :
    costExp a b (costFold body [] s) g = g s := costExp_costPure a b s g

lemma costExp_costFold_cons (a b : ℝ≥0∞) (body : α → σ → CostedPMF σ) (x : α) (L : List α) (s : σ)
    (g : σ → ℝ≥0∞) :
    costExp a b (costFold body (x :: L) s) g =
      costExp a b (body x s) fun s' => costExp a b (costFold body L s') g :=
  costExp_costBind a b (body x s) (costFold body L) g

lemma costExp_costFold_append (a b : ℝ≥0∞) (body : α → σ → CostedPMF σ) (L₁ L₂ : List α) (s : σ)
    (g : σ → ℝ≥0∞) :
    costExp a b (costFold body (L₁ ++ L₂) s) g =
      costExp a b (costFold body L₁ s) fun s' => costExp a b (costFold body L₂ s') g := by
  induction L₁ generalizing s with
  | nil => rw [List.nil_append, costExp_costFold_nil]
  | cons x L ih =>
    rw [List.cons_append, costExp_costFold_cons, costExp_costFold_cons]
    exact costExp_congr _ _ _ ih

/-- A traversal whose body is deterministic with `q x` queries and `t x` steps at entry `x`. -/
lemma costExp_costFold_det (a b : ℝ≥0∞) (f : α → σ → σ) (q t : α → ℕ) (L : List α) (s : σ)
    (g : σ → ℝ≥0∞) :
    costExp a b (costFold (fun x s => addCost (q x) (t x) (costPure (f x s))) L s) g =
      a * ((L.map q).sum : ℕ) + b * ((L.map t).sum : ℕ) + g (L.foldl (fun s x => f x s) s) := by
  induction L generalizing s with
  | nil =>
    rw [costExp_costFold_nil]
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero, mul_zero, zero_add, List.foldl_nil]
  | cons x L ih =>
    rw [costExp_costFold_cons, costExp_addCost, costExp_costPure, ih]
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    push_cast
    ring

end CostFold

/-! ### 2. Coordinate Patching and Uniform Averages -/

section PatchCore

variable {V : Type*} {Q : V → Type*} [DecidableEq V]

/-- Replace coordinates on `W ⊆ V` with `σ` and keep `X` outside `W`. -/
@[expose] def patchAssign (W : Finset V) (σ X : Assignment V Q) : Assignment V Q :=
  fun v => if v ∈ W then σ v else X v

lemma patchAssign_of_mem {W : Finset V} {v : V} (h : v ∈ W) (σ X : Assignment V Q) :
    patchAssign W σ X v = σ v := ite_eq_left h

lemma patchAssign_of_notMem {W : Finset V} {v : V} (h : v ∉ W) (σ X : Assignment V Q) :
    patchAssign W σ X v = X v := ite_eq_right h

lemma patchAssign_empty (σ X : Assignment V Q) : patchAssign ∅ σ X = X :=
  funext fun v => patchAssign_of_notMem (Finset.notMem_empty v) σ X

private lemma patchAssign_insert_update {W : Finset V} {v : V} (hv : v ∉ W) (σ X : Assignment V Q)
    (x : Q v) :
    patchAssign W σ (Function.update X v x) =
      patchAssign (insert v W) (Function.update σ v x) X := by
  funext w
  by_cases hw : w = v
  · subst hw
    rw [patchAssign_of_notMem hv, patchAssign_of_mem (Finset.mem_insert_self w W),
      Function.update_self, Function.update_self]
  · rw [patchAssign, patchAssign, Function.update_of_ne hw, Function.update_of_ne hw]
    simp only [Finset.mem_insert, hw, false_or]

omit [DecidableEq V] in
/-- Constraint values only depend on the scope coordinates. -/
lemma violates_congr {C : Type*} (Φ : CSPFormula V Q C) {c : C} {σ τ : Assignment V Q}
    (h : ∀ v ∈ Φ.vbl c, σ v = τ v) : Φ.violates c σ = Φ.violates c τ := by
  have hr : restrictAssign σ (Φ.vbl c) = restrictAssign τ (Φ.vbl c) := funext fun v => h v.1 v.2
  rw [CSPFormula.violates, CSPFormula.violates, CSPFormula.satisfies, CSPFormula.satisfies, hr]

lemma violates_patchAssign_of_subset {C : Type*} (Φ : CSPFormula V Q C) {c : C} {W : Finset V}
    (h : Φ.vbl c ⊆ W) (σ X : Assignment V Q) :
    Φ.violates c (patchAssign W σ X) = Φ.violates c σ :=
  violates_congr Φ fun _ hv => patchAssign_of_mem (h hv) σ X

lemma violates_patchAssign_of_disjoint {C : Type*} (Φ : CSPFormula V Q C) {c : C} {W : Finset V}
    (h : Disjoint (Φ.vbl c) W) (σ X : Assignment V Q) :
    Φ.violates c (patchAssign W σ X) = Φ.violates c X :=
  violates_congr Φ fun _ hv => patchAssign_of_notMem (Finset.disjoint_left.mp h hv) σ X

end PatchCore

section UniformAverage

variable {V : Type*} {Q : V → Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

/-- Expectation in `ℝ≥0∞` under the uniform product law on assignments. -/
@[expose] noncomputable def unifAvg (g : Assignment V Q → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ σ, (Fintype.card (Assignment V Q) : ℝ≥0∞)⁻¹ * g σ

omit [∀ v, Nonempty (Q v)] in
lemma unifAvg_def (g : Assignment V Q → ℝ≥0∞) :
    unifAvg g = ∑ σ, (Fintype.card (Assignment V Q) : ℝ≥0∞)⁻¹ * g σ := rfl

lemma unifAvg_const (c : ℝ≥0∞) : unifAvg (fun _ : Assignment V Q => c) = c := by
  rw [unifAvg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

omit [∀ v, Nonempty (Q v)] in
lemma unifAvg_add (g h : Assignment V Q → ℝ≥0∞) :
    unifAvg (fun σ => g σ + h σ) = unifAvg g + unifAvg h := by
  simp only [unifAvg, mul_add, Finset.sum_add_distrib]

omit [∀ v, Nonempty (Q v)] in
lemma unifAvg_mul_left (c : ℝ≥0∞) (g : Assignment V Q → ℝ≥0∞) :
    unifAvg (fun σ => c * g σ) = c * unifAvg g := by
  rw [unifAvg, unifAvg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

omit [∀ v, Nonempty (Q v)] in
lemma unifAvg_mono {g h : Assignment V Q → ℝ≥0∞} (hgh : ∀ σ, g σ ≤ h σ) :
    unifAvg g ≤ unifAvg h :=
  Finset.sum_le_sum fun σ _ => mul_le_mul_right (hgh σ) _

omit [∀ v, Nonempty (Q v)] in
lemma unifAvg_congr {g h : Assignment V Q → ℝ≥0∞} (hgh : ∀ σ, g σ = h σ) :
    unifAvg g = unifAvg h := by rw [funext hgh]

/-- The uniform average of an event indicator is its uniform probability. -/
lemma unifAvg_indicator (E : Finset (Assignment V Q)) [DecidablePred (· ∈ E)] :
    unifAvg (fun σ => if σ ∈ E then 1 else 0) = ENNReal.ofReal (uniformProb E) := by
  have hpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [unifAvg, ← Finset.mul_sum, Finset.sum_boole, uniformProb, div_eq_inv_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  congr 3
  ext σ
  simp

/-- Resampling one coordinate preserves the uniform product law. -/
private lemma unifAvg_update (v : V) (h : Assignment V Q → ℝ≥0∞) :
    ∑ x : Q v, (Fintype.card (Q v) : ℝ≥0∞)⁻¹ * unifAvg (fun σ => h (Function.update σ v x)) =
      unifAvg h := by
  have hswap : ∑ p : Q v × Assignment V Q, h (Function.update p.2 v p.1) =
      ∑ p : Q v × Assignment V Q, h p.2 := by
    refine Finset.sum_nbij' (fun p => (p.2 v, Function.update p.2 v p.1))
      (fun p => (p.2 v, Function.update p.2 v p.1)) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    all_goals
      rintro ⟨x, σ⟩ _
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hswap
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hswap
  simp only [unifAvg, ← Finset.mul_sum]
  rw [hswap, mul_left_comm, ← mul_assoc (Fintype.card (Q v) : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

end UniformAverage

/-! ### 3. Drawing Scopes and Evaluating Constraints -/

section Primitives

variable {V : Type*} {Q : V → Type*} [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

/-- Draw a fresh uniform value for every listed variable, one step per variable, keeping the other
coordinates of `X`. -/
@[expose] noncomputable def drawVars (L : List V) (X : Assignment V Q) :
    CostedPMF (Assignment V Q) :=
  costFold (fun v Y => costMap 0 (Function.update Y v) (costDraw 1 (uniformPMF (Q v)))) L X

/-- Output law and cost of `drawVars`: the listed coordinates follow the uniform product law. -/
lemma costExp_drawVars [Fintype V] (a b : ℝ≥0∞) {L : List V} (hL : L.Nodup) (X : Assignment V Q)
    (g : Assignment V Q → ℝ≥0∞) :
    costExp a b (drawVars L X) g =
      b * L.length + unifAvg fun σ => g (patchAssign L.toFinset σ X) := by
  induction L generalizing X with
  | nil =>
    rw [drawVars, costExp_costFold_nil, List.toFinset_nil, List.length_nil, Nat.cast_zero,
      mul_zero, zero_add]
    simp only [patchAssign_empty, unifAvg_const]
  | cons v L ih =>
    obtain ⟨hv, hL'⟩ := List.nodup_cons.mp hL
    have hv' : v ∉ L.toFinset := fun h => hv (List.mem_toFinset.mp h)
    rw [drawVars, costExp_costFold_cons, costExp_costMap, Nat.cast_zero, mul_zero, zero_add,
      costExp_costDraw, Nat.cast_one, mul_one, tsum_fintype]
    have hstep : ∀ x : Q v, uniformPMF (Q v) x *
        costExp a b (costFold (fun v Y => costMap 0 (Function.update Y v)
          (costDraw 1 (uniformPMF (Q v)))) L (Function.update X v x)) g =
        (Fintype.card (Q v) : ℝ≥0∞)⁻¹ * (b * L.length) +
          (Fintype.card (Q v) : ℝ≥0∞)⁻¹ * unifAvg fun σ =>
            g (patchAssign (insert v L.toFinset) (Function.update σ v x) X) := fun x => by
      have h := ih hL' (Function.update X v x)
      rw [drawVars] at h
      rw [h, uniformPMF_apply, mul_add]
      simp only [patchAssign_insert_update hv']
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul,
      unifAvg_update v fun σ => g (patchAssign (insert v L.toFinset) σ X), List.toFinset_cons,
      List.length_cons]
    push_cast
    ring

/-- Two successive draws on disjoint scopes form one draw on their union. -/
lemma unifAvg_patchAssign_union [Fintype V] {W₁ W₂ : Finset V} (h : Disjoint W₁ W₂)
    (X : Assignment V Q) (g : Assignment V Q → ℝ≥0∞) :
    unifAvg (fun σ => unifAvg fun τ => g (patchAssign W₂ τ (patchAssign W₁ σ X))) =
      unifAvg fun σ => g (patchAssign (W₁ ∪ W₂) σ X) := by
  have hnodup : (W₁.toList ++ W₂.toList).Nodup :=
    List.nodup_append'.mpr ⟨W₁.nodup_toList, W₂.nodup_toList, fun v h₁ h₂ =>
      Finset.disjoint_left.mp h (Finset.mem_toList.mp h₁) (Finset.mem_toList.mp h₂)⟩
  have h1 := costExp_drawVars 0 0 hnodup X g
  rw [drawVars, costExp_costFold_append] at h1
  have h2 := costExp_drawVars 0 0 W₁.nodup_toList X
    fun Y => costExp 0 0 (drawVars W₂.toList Y) g
  simp only [drawVars] at h2
  rw [h2] at h1
  have h3 : ∀ Y : Assignment V Q, costExp 0 0 (costFold (fun v Y => costMap 0 (Function.update Y v)
      (costDraw 1 (uniformPMF (Q v)))) W₂.toList Y) g =
      unifAvg fun τ => g (patchAssign W₂ τ Y) := fun Y => by
    have h := costExp_drawVars 0 0 W₂.nodup_toList Y g
    rw [drawVars] at h
    rw [h, zero_mul, zero_add, Finset.toList_toFinset]
  simp only [h3, zero_mul, zero_add, List.toFinset_append, Finset.toList_toFinset] at h1
  exact h1

/-- Evaluate constraint `c` on `X`: one oracle query, one step for every scope variable to prepare
it, and one step to read the answer. Returns whether `X` violates `c`. -/
@[expose] noncomputable def checkConstraint {C : Type*} (Φ : CSPFormula V Q C) (c : C)
    (X : Assignment V Q) : CostedPMF Bool :=
  addCost 1 ((Φ.vbl c).card + 1) (costPure (Φ.violates c X))

omit [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] in
lemma costExp_checkConstraint {C : Type*} (a b : ℝ≥0∞) (Φ : CSPFormula V Q C) (c : C)
    (X : Assignment V Q) (g : Bool → ℝ≥0∞) :
    costExp a b (checkConstraint Φ c X) g =
      a + b * ((Φ.vbl c).card + 1 : ℕ) + g (Φ.violates c X) := by
  rw [checkConstraint, costExp_addCost, costExp_costPure, Nat.cast_one, mul_one]

/-- Scratch storage for a local configuration. Only freshly drawn coordinates are used. -/
@[expose] noncomputable def blankAssign (V : Type*) (Q : V → Type*) [∀ v, Nonempty (Q v)] :
    Assignment V Q := fun _ => Classical.choice inferInstance

/-- A variable-draw implementation. Both the unit-cost version and its fair-bit
refinement use the same control flow for the algorithms that call this operation. -/
abbrev ScopeDraw (V : Type*) (Q : V → Type*) :=
  List V → Assignment V Q → CostedPMF (Assignment V Q)

/-- Draw the indicated scope, ask the oracle once and retain the answer. -/
@[expose] noncomputable def drawChecked {C : Type*} (Φ : CSPFormula V Q C) (c : C)
    (X : Assignment V Q)
    (redraw : ScopeDraw V Q := drawVars) : CostedPMF (Bool × Assignment V Q) :=
  costBind (redraw (Φ.vbl c).toList X) fun Y =>
    costMap 0 (fun b => (b, Y)) (checkConstraint Φ c Y)

lemma costExp_drawChecked [Fintype V] {C : Type*} (a b : ℝ≥0∞) (Φ : CSPFormula V Q C) (c : C)
    (X : Assignment V Q) (g : Bool × Assignment V Q → ℝ≥0∞) :
    costExp a b (drawChecked Φ c X) g =
      a + b * (2 * (Φ.vbl c).card + 1 : ℕ) +
        unifAvg fun σ => g (Φ.violates c σ, patchAssign (Φ.vbl c) σ X) := by
  rw [drawChecked, costExp_costBind, costExp_drawVars a b (Φ.vbl c).nodup_toList]
  simp only [Finset.length_toList, Finset.toList_toFinset, costExp_costMap, Nat.cast_zero,
    mul_zero, zero_add, costExp_checkConstraint,
    violates_patchAssign_of_subset Φ (Finset.Subset.refl _)]
  rw [unifAvg_add, unifAvg_const]
  push_cast
  ring

end Primitives

section Family

variable {V : Type*} {Q : V → Type*} {C : Type*}

/-- Test a family of constraints, recording the conjunction of the satisfaction bits. We make
one query per entry, including entries after a failed test. -/
@[expose] noncomputable def checkFamily (Φ : CSPFormula V Q C) (L : List C)
    (X : Assignment V Q) : CostedPMF Bool :=
  costFold (fun c ok => costMap 0 (fun bad => ok && !bad) (checkConstraint Φ c X)) L true

private lemma costExp_checkFamily_aux (a b : ℝ≥0∞) (Φ : CSPFormula V Q C) (L : List C)
    (X : Assignment V Q) (ok : Bool) (g : Bool → ℝ≥0∞) :
    costExp a b (costFold (fun c ok =>
        costMap 0 (fun bad => ok && !bad) (checkConstraint Φ c X)) L ok) g =
      a * L.length + b * ((L.map fun c => (Φ.vbl c).card + 1).sum : ℕ) +
        g (ok && L.all fun c => Φ.satisfies c X) := by
  induction L generalizing ok with
  | nil => simp [costExp_costFold_nil]
  | cons c L ih =>
    rw [costExp_costFold_cons, costExp_costMap, costExp_checkConstraint, ih]
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.all_cons, CSPFormula.violates,
      Bool.not_not, Bool.and_assoc]
    push_cast
    ring

lemma costExp_checkFamily [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] (a b : ℝ≥0∞) (Φ : CSPFormula V Q C) (F : Finset C)
    (X : Assignment V Q) (g : Bool → ℝ≥0∞) :
    costExp a b (checkFamily Φ F.toList X) g =
      a * F.card + b * (∑ c ∈ F, ((Φ.vbl c).card + 1 : ℕ)) +
        g (decide (X ∈ Φ.solSet F)) := by
  rw [checkFamily, costExp_checkFamily_aux, Finset.length_toList, Finset.sum_map_toList,
    Bool.true_and]
  have h : (F.toList.all fun c => Φ.satisfies c X) = decide (X ∈ Φ.solSet F) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq, CSPFormula.mem_solSet_iff]
    simp
  rw [h]

/-- The number of different coordinates drawn is at most the sum of the scope sizes. -/
lemma card_vblSet_le_width [DecidableEq V] (Φ : CSPFormula V Q C) {T : Finset C} {k : ℕ}
    (hk : ∀ c ∈ T, (Φ.vbl c).card ≤ k) :
    (Φ.vblSet T).card ≤ k * T.card := by
  refine Finset.card_biUnion_le.trans ?_
  simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using
    Finset.sum_le_sum (s := T) (f := fun c => (Φ.vbl c).card) (g := fun _ => k) hk

lemma checkFamily_steps_le (Φ : CSPFormula V Q C) {T : Finset C} {k : ℕ}
    (hk : ∀ c ∈ T, (Φ.vbl c).card ≤ k) :
    (∑ c ∈ T, ((Φ.vbl c).card + 1 : ℕ)) ≤ (k + 1) * T.card := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using
    Finset.sum_le_sum (s := T) (f := fun c => (Φ.vbl c).card + 1) (g := fun _ => k + 1)
      (fun c hc => Nat.add_le_add_right (hk c hc) 1)

end Family

end Papers.arxiv_2608_08616
