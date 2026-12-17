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

public import Papers.arxiv_2608_08616.TreeFrontier
public import Papers.arxiv_2608_08616.TreeTape

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lazy local search in Algorithms 2 and 5

The parameter `draw` supplies a local configuration and its violation bit. The search first
checks the root. Only the minimum candidate is examined at each subsequent step. Acceptance
updates the frontier by two graph layers and writes that configuration into the working array.
Once the queue empties we generate the missing variables and query the boundary constraints.

The second half of the file relates this execution, including its costs, to an analysis on a
product space. The proof swaps one unused coordinate at a time. It applies both to a single
uniform draw and to the local experiment with arbitrarily many retries.
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_08616

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C]

section Programs

/-- Transfer the accepted coordinates to the working array, one write per variable. -/
@[expose] noncomputable def copyScope (W : Finset V) (σ X : Assignment V Q) :
    Assignment V Q × ℕ :=
  stepScan (fun v Y => Function.update Y v (σ v)) W.toList X

omit [DecidableEq C] in
lemma copyScope_val (W : Finset V) (σ X : Assignment V Q) :
    (copyScope W σ X).1 = patchAssign W σ X := by
  have h : ∀ (L : List V) (Y : Assignment V Q),
      (stepScan (fun v Z => Function.update Z v (σ v)) L Y).1 = patchAssign L.toFinset σ Y := by
    intro L
    induction L with
    | nil => intro Y; simp [stepScan, patchAssign_empty]
    | cons v L ih =>
      intro Y
      rw [stepScan, ih, List.toFinset_cons]
      funext u
      by_cases hu : u = v
      · subst u
        simp [patchAssign]
      · simp [patchAssign, hu]
  rw [copyScope, h, Finset.toList_toFinset]

omit [DecidableEq C] in
lemma copyScope_steps (W : Finset V) (σ X : Assignment V Q) :
    (copyScope W σ X).2 = W.card := by rw [copyScope, stepScan_steps, Finset.length_toList]

variable [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

/-- Complete just the missing coordinates of the boundary, then test that boundary. -/
@[expose] noncomputable def finishTree (Φ : CSPFormula V Q C) (T R : Finset C)
    (s : TreeFrontier C) (X : Assignment V Q)
    (redraw : ScopeDraw V Q := drawVars) : CostedPMF (Option (Finset C)) :=
  let F := boundaryScan T R s
  let W := scopePlan Φ T F.1 false
  addCost 0 (F.2 + W.2) <| costBind (redraw W.1.toList X) fun Y =>
    costMap 0 (fun ok => if ok then some T else none) (checkFamily Φ F.1.toList Y)

/-- The finite number of unexamined constraints is a fuel bound. The proof of the search law
shows that the zero-fuel branch can only be reached with an empty queue. -/
@[expose] noncomputable def growTree [LinearOrder C] (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (draw : C → CostedPMF (Bool × Assignment V Q)) (redraw : ScopeDraw V Q) :
    ℕ → Finset C → Finset C → TreeFrontier C → Assignment V Q → CostedPMF (Option (Finset C))
  | 0, T, R, s, X => finishTree Φ T R s X redraw
  | n + 1, T, R, s, X =>
    if h : s.queue.Nonempty then
      let c := s.queue.min' h
      costBind (draw c) fun z =>
        if z.1 then
          let e := expandFrontier Φ 𝒞 R c s
          let y := copyScope (Φ.vbl c) z.2 X
          addCost 0 (1 + e.2 + y.2) (growTree Φ 𝒞 draw redraw n (insert c T) R e.1 y.1)
        else
          addCost 0 1 (growTree Φ 𝒞 draw redraw n T (insert c R) ⟨s.queue.erase c, s.blocked⟩ X)
    else finishTree Φ T R s X redraw

/-- Root test and lazy generation. Neither the output law nor any moments of `draw` are inputs. -/
@[expose] noncomputable def lazyTreePMF [LinearOrder C] (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (c₀ : C) (draw : C → CostedPMF (Bool × Assignment V Q))
    (redraw : ScopeDraw V Q := drawVars) : CostedPMF (Option (Finset C)) :=
  costBind (draw c₀) fun z =>
    if z.1 then
      let e := expandFrontier Φ 𝒞 ∅ c₀ ⟨∅, ∅⟩
      let y := copyScope (Φ.vbl c₀) z.2 (blankAssign V Q)
      addCost 0 (1 + e.2 + y.2) (growTree Φ 𝒞 draw redraw 𝒞.card {c₀} ∅ e.1 y.1)
    else addCost 0 1 (costPure none)

end Programs

section Replay

variable [Fintype V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] [∀ v, DecidableEq (Q v)]

/-- The last part of the analysis on a tape. The completion coordinates outside the boundary
are ignored, just as in `finishTree`. -/
@[expose] noncomputable def finishPayoff (a b : ℝ≥0∞) (g : Option (Finset C) → ℝ≥0∞)
    (Φ : CSPFormula V Q C) (T R : Finset C) (s : TreeFrontier C) (X τ : Assignment V Q) :
    ℝ≥0∞ :=
  let F := (boundaryScan T R s).1
  let W := Φ.vblSet F \ Φ.vblSet T
  let Y := patchAssign W τ X
  b * (s.blocked.card + (scopePlan Φ T F false).2 : ℕ) + (b * W.card +
    (a * F.card + b * (∑ c ∈ F, ((Φ.vbl c).card + 1 : ℕ)) +
      g (if Y ∈ Φ.solSet F then some T else none)))

variable [LinearOrder C]

/-- Price of the actual call at the next vertex, plus one queue operation. -/
@[expose] noncomputable def examineCost (a b : ℝ≥0∞)
    (draw : C → CostedPMF (Bool × Assignment V Q)) (c : C) : ℝ≥0∞ :=
  costExp a b (draw c) (fun _ => 0) + b

/-- Number of steps for expanding a vertex and copying its configuration. -/
@[expose] noncomputable def acceptSteps (Φ : CSPFormula V Q C) (𝒞 T R : Finset C) (c : C) : ℕ :=
  (expandFrontier Φ 𝒞 R c (treeFrontierOf Φ 𝒞 T R)).2 + (Φ.vbl c).card

/-- Replay the search in the proof space. Each reveal costs the unconditional expectation of
the next call, since the choice of vertex precedes that call. -/
@[expose] noncomputable def treePayoff (a b : ℝ≥0∞) (g : Option (Finset C) → ℝ≥0∞)
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (draw : C → CostedPMF (Bool × Assignment V Q)) :
    ℕ → Finset C → Finset C → Assignment V Q → LocalSampleSpace V Q C → ℝ≥0∞
  | 0, T, R, X, ω => finishPayoff a b g Φ T R (treeFrontierOf Φ 𝒞 T R) X ω.completion
  | n + 1, T, R, X, ω =>
    if h : (distTwoCandidates Φ 𝒞 T R).Nonempty then
      let c := (distTwoCandidates Φ 𝒞 T R).min' h
      examineCost a b draw c +
        if Φ.violates c (ω.localAssign c) then
          b * acceptSteps Φ 𝒞 T R c + treePayoff a b g Φ 𝒞 draw n (insert c T) R
            (patchAssign (Φ.vbl c) (ω.localAssign c) X) ω
        else treePayoff a b g Φ 𝒞 draw n T (insert c R) X ω
    else finishPayoff a b g Φ T R (treeFrontierOf Φ 𝒞 T R) X ω.completion

/-- The root case of `treePayoff`. -/
@[expose] noncomputable def rootPayoff (a b : ℝ≥0∞) (g : Option (Finset C) → ℝ≥0∞)
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (draw : C → CostedPMF (Bool × Assignment V Q))
    (ω : LocalSampleSpace V Q C) : ℝ≥0∞ :=
  examineCost a b draw c₀ +
    if Φ.violates c₀ (ω.localAssign c₀) then
      b * acceptSteps Φ 𝒞 ∅ ∅ c₀ + treePayoff a b g Φ 𝒞 draw 𝒞.card {c₀} ∅
        (patchAssign (Φ.vbl c₀) (ω.localAssign c₀) (blankAssign V Q)) ω
    else g none

omit [∀ v, Nonempty (Q v)] in
private lemma treePayoff_writeLocal (a b : ℝ≥0∞) (g : Option (Finset C) → ℝ≥0∞)
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (draw : C → CostedPMF (Bool × Assignment V Q))
    (n : ℕ) {T R : Finset C} {c : C} (hc : c ∈ T ∪ R) (X : Assignment V Q)
    (ω : LocalSampleSpace V Q C) (σ : Assignment V Q) :
    treePayoff a b g Φ 𝒞 draw n T R X (writeLocal ω c σ) =
      treePayoff a b g Φ 𝒞 draw n T R X ω := by
  induction n generalizing T R X with
  | zero => rw [treePayoff, treePayoff]; rfl
  | succ n ih =>
    rw [treePayoff, treePayoff]
    split
    · rename_i h
      let d := (distTwoCandidates Φ 𝒞 T R).min' h
      obtain ⟨_, hdR, hdT, _, _⟩ := (mem_distTwoCandidates_iff Φ 𝒞 T R d).mp
        (Finset.min'_mem _ h)
      have hdc : d ≠ c := fun he => (not_or.mpr ⟨hdT, hdR⟩) (Finset.mem_union.mp (he.symm ▸ hc))
      have heq : (writeLocal ω c σ).localAssign d = ω.localAssign d :=
        Function.update_of_ne hdc _ _
      have hT := (Finset.union_subset_union (Finset.subset_insert d T) (Finset.Subset.refl R)) hc
      have hR := (Finset.union_subset_union (Finset.Subset.refl T) (Finset.subset_insert d R)) hc
      dsimp only
      erw [heq, ih hT, ih hR]
    · rfl

variable [Fintype C] {Φ : CSPFormula V Q C} {draw : C → CostedPMF (Bool × Assignment V Q)}
  {μ : PMF (LocalSampleSpace V Q C)} {w : C → Assignment V Q → ℝ}

omit [LinearOrder C] in
private lemma finishTree_eq (h : LocalTapeSpec Φ draw μ w) (a b : ℝ≥0∞)
    (g : Option (Finset C) → ℝ≥0∞) (T R : Finset C) (s : TreeFrontier C)
    (X : Assignment V Q) :
    costExp a b (finishTree Φ T R s X) g =
      tapeAvg μ fun ω => finishPayoff a b g Φ T R s X ω.completion := by
  rw [h.completion (finishPayoff a b g Φ T R s X)]
  unfold finishPayoff
  simp only [finishTree, scopePlan_val, Bool.false_eq_true, ↓reduceIte, costExp_addCost,
    boundaryScan_steps, Nat.cast_zero,
    mul_zero, zero_add, costExp_costBind, costExp_drawVars _ _ (Finset.nodup_toList _),
    Finset.length_toList, Finset.toList_toFinset, costExp_costMap, costExp_checkFamily,
    decide_eq_true_eq]
  rw [unifAvg_add, unifAvg_const, unifAvg_add, unifAvg_const, unifAvg_add, unifAvg_const,
    unifAvg_add, unifAvg_const]

omit [∀ v, DecidableEq (Q v)] [LinearOrder C] in
private lemma revealTree (h : LocalTapeSpec Φ draw μ w) (a b : ℝ≥0∞)
    (g : Option (Finset C) → ℝ≥0∞) (c : C)
    (K : Bool × Assignment V Q → CostedPMF (Option (Finset C)))
    (f : Bool × Assignment V Q → LocalSampleSpace V Q C → ℝ≥0∞)
    (hK : ∀ z, costExp a b (K z) g = b + tapeAvg μ (f z))
    (hf : ∀ z ω σ, f z (writeLocal ω c σ) = f z ω) :
    costExp a b (costBind (draw c) K) g =
      tapeAvg μ (fun ω => examineCost a b draw c +
        f (localObservation Φ c (ω.localAssign c)) ω) := by
  rw [costExp_costBind]
  simp_rw [hK]
  rw [costExp_add, costExp_const, h.step 0 0 c f hf, costExp_zero_const, tapeAvg_add,
    tapeAvg_const, zero_add, tapeAvg_add, tapeAvg_const]
  rfl

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] [∀ v, DecidableEq (Q v)] in
private lemma patch_twice (W : Finset V) (σ X Y : Assignment V Q) :
    patchAssign W (patchAssign W σ X) Y = patchAssign W σ Y := by
  funext v
  by_cases hv : v ∈ W <;> simp [patchAssign, hv]

private lemma growTree_eq (h : LocalTapeSpec Φ draw μ w) (a b : ℝ≥0∞)
    (g : Option (Finset C) → ℝ≥0∞) (𝒞 : Finset C) (n : ℕ) (T R : Finset C)
    (X : Assignment V Q) :
    costExp a b (growTree Φ 𝒞 draw drawVars n T R (treeFrontierOf Φ 𝒞 T R) X) g =
      tapeAvg μ (treePayoff a b g Φ 𝒞 draw n T R X) := by
  induction n generalizing T R X with
  | zero =>
    rw [growTree, finishTree_eq h]
    exact tapeAvg_congr _ fun ω => (treePayoff.eq_1 ..).symm
  | succ n ih =>
    by_cases hn : (distTwoCandidates Φ 𝒞 T R).Nonempty
    · let c := (distTwoCandidates Φ 𝒞 T R).min' hn
      have hc := ((mem_distTwoCandidates_iff Φ 𝒞 T R c).mp (Finset.min'_mem _ hn)).1
      let f := fun (z : Bool × Assignment V Q) (ω : LocalSampleSpace V Q C) =>
        if z.1 then
          b * acceptSteps Φ 𝒞 T R c +
            treePayoff a b g Φ 𝒞 draw n (insert c T) R (patchAssign (Φ.vbl c) z.2 X) ω
        else treePayoff a b g Φ 𝒞 draw n T (insert c R) X ω
      have hf : ∀ z ω σ, f z (writeLocal ω c σ) = f z ω := by
        intro z ω σ
        dsimp only [f]
        split
        · rw [treePayoff_writeLocal _ _ _ _ _ _ _
            (Finset.mem_union_left _ (Finset.mem_insert_self c T))]
        · rw [treePayoff_writeLocal _ _ _ _ _ _ _
            (Finset.mem_union_right _ (Finset.mem_insert_self c R))]
      have hs : (treeFrontierOf Φ 𝒞 T R).queue.Nonempty := hn
      rw [growTree, dite_eq_left hs]
      have hmin : (treeFrontierOf Φ 𝒞 T R).queue.min' hs = c := rfl
      refine (revealTree h a b g c _ f ?_ hf).trans ?_
      · rintro ⟨bit, σ⟩
        cases bit
        · simp only [Bool.false_eq_true, ↓reduceIte, costExp_addCost, Nat.cast_zero,
            mul_zero, Nat.cast_one, mul_one, zero_add, f]
          have he : TreeFrontier.mk ((treeFrontierOf Φ 𝒞 T R).queue.erase c)
              (treeFrontierOf Φ 𝒞 T R).blocked = treeFrontierOf Φ 𝒞 T (insert c R) :=
            (treeFrontierOf_reject Φ 𝒞 T R c).symm
          rw [hmin, he, ih]
        · simp only [↓reduceIte, costExp_addCost, Nat.cast_zero, mul_zero, zero_add,
            copyScope_steps, copyScope_val, f, tapeAvg_add, tapeAvg_const]
          rw [hmin, expandFrontier_val Φ hc T R, ih]
          unfold acceptSteps
          push_cast
          ring
      · refine tapeAvg_congr _ fun ω => ?_
        rw [treePayoff, dite_eq_left hn]
        simp only [f, localObservation, patch_twice, c]
    · have hs : ¬(treeFrontierOf Φ 𝒞 T R).queue.Nonempty := hn
      rw [growTree, dite_eq_right hs, finishTree_eq h]
      exact tapeAvg_congr _ fun ω => by rw [treePayoff, dite_eq_right hn]

/-- Exact coupling of the lazy program with the product tape, for the marginal and for expected
costs. There is no independence assumption between a local call's outcome and its cost. -/
theorem lazyTreePMF_eq (h : LocalTapeSpec Φ draw μ w) (a b : ℝ≥0∞)
    (g : Option (Finset C) → ℝ≥0∞) {𝒞 : Finset C} {c₀ : C} (hc₀ : c₀ ∈ 𝒞) :
    costExp a b (lazyTreePMF Φ 𝒞 c₀ draw) g =
      tapeAvg μ (rootPayoff a b g Φ 𝒞 c₀ draw) := by
  let f := fun (z : Bool × Assignment V Q) (ω : LocalSampleSpace V Q C) =>
    if z.1 then
      b * acceptSteps Φ 𝒞 ∅ ∅ c₀ + treePayoff a b g Φ 𝒞 draw 𝒞.card {c₀} ∅
        (patchAssign (Φ.vbl c₀) z.2 (blankAssign V Q)) ω
    else g none
  have hf : ∀ z ω σ, f z (writeLocal ω c₀ σ) = f z ω := by
    intro z ω σ
    dsimp only [f]
    rw [treePayoff_writeLocal _ _ _ _ _ _ _
      (Finset.mem_union_left _ (Finset.mem_singleton_self c₀))]
  rw [lazyTreePMF, ← treeFrontierOf_empty Φ 𝒞]
  refine (revealTree h a b g c₀ _ f ?_ hf).trans ?_
  · rintro ⟨bit, σ⟩
    cases bit
    · simp [costExp_addCost, costExp_costPure, f, tapeAvg_const]
    · simp only [↓reduceIte, costExp_addCost, Nat.cast_zero, mul_zero, zero_add, copyScope_steps,
        copyScope_val, expandFrontier_val Φ hc₀, f, tapeAvg_add, tapeAvg_const]
      erw [growTree_eq h a b g 𝒞 𝒞.card {c₀} ∅]
      unfold acceptSteps
      push_cast
      ring
  · exact tapeAvg_congr _ fun ω => by simp only [rootPayoff, f, localObservation, patch_twice]

end Replay

end Papers.arxiv_2608_08616
