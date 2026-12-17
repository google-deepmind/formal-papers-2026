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

public import Papers.arxiv_2608_08616.AlternateExpansion
public import Papers.arxiv_2608_08616.ConstraintOps

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local conditioning in Algorithm 4 (Section 6.2)

Each constraint of the selected independent set has a separate rejection loop. Once all these
loops have returned, the remaining coordinates are filled in and the boundary is tested. A failed
test restarts the whole attempt. The proofs first establish the conditional product law on the
disjoint scopes, then compute the acceptance probability and both costs of an attempt. All
probabilities and costs in the programs arise from individual draws and constraint evaluations.
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_08616

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

section Programs

/-- One draw and evaluation on a single scope. Rejection is local to this constraint. -/
@[expose] noncomputable def violationTrial (Φ : CSPFormula V Q C) (c : C)
    (X : Assignment V Q)
    (redraw : ScopeDraw V Q := drawVars) : CostedPMF (Option (Assignment V Q)) :=
  costMap 0 (fun z => if z.1 then some z.2 else none) (drawChecked Φ c X redraw)

/-- Redraw a scope until the constraint is violated, keeping all other coordinates. -/
@[expose] noncomputable def drawViolation (Φ : CSPFormula V Q C) (c : C)
    (X : Assignment V Q)
    (redraw : ScopeDraw V Q := drawVars) : CostedPMF (Assignment V Q) :=
  rejectLoop X (violationTrial Φ c X redraw)

/-- One attempt on precomputed constraint and coordinate lists in Algorithm 4. -/
@[expose] noncomputable def localAttemptOn (Φ : CSPFormula V Q C) (T F : Finset C)
    (W : Finset V) (X : Assignment V Q)
    (redraw : ScopeDraw V Q := drawVars) : CostedPMF (Option (Assignment V Q)) :=
  costBind (costFold (fun c Y => drawViolation Φ c Y redraw) T.toList X) fun Y =>
    costBind (redraw W.toList Y) fun Z =>
      costMap 0 (fun ok => if ok then some Z else none) (checkFamily Φ F.toList Z)

/-- One complete attempt before the outer repeat, with the boundary scopes filled last. -/
@[expose] noncomputable def localCondTrial (Φ : CSPFormula V Q C) (T F : Finset C)
    (X : Assignment V Q) : CostedPMF (Option (Assignment V Q)) :=
  localAttemptOn Φ T F (Φ.vblSet F \ Φ.vblSet T) X

/-- Forward local draw in Algorithm 4. No membership check or probability is used to start it. -/
@[expose] noncomputable def localCondDrawPMF [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (X : Assignment V Q) : CostedPMF (Assignment V Q) :=
  rejectLoop X (localCondTrial Φ T (freeOne Φ 𝒞 c₀ T) X)

/-- Reverse local product redraw in Line 14, drawing each variable in the union exactly once. -/
@[expose] noncomputable def localUnifRedrawPMF [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (X : Assignment V Q) : CostedPMF (Assignment V Q) :=
  drawVars (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)).toList X

end Programs

section ScopeLaws

variable [∀ v, DecidableEq (Q v)]

/-- The unnormalized product integral over a local event. -/
private noncomputable def eventAvg (W : Finset V) (E : Finset (Assignment V Q))
    (X : Assignment V Q) (g : Assignment V Q → ℝ≥0∞) : ℝ≥0∞ :=
  unifAvg fun σ => if σ ∈ E then g (patchAssign W σ X) else 0

private lemma eventAvg_union {W U : Finset V} {E F : Finset (Assignment V Q)}
    (h : Disjoint W U) (hE : DependsOnlyOn E W) (hF : DependsOnlyOn F U)
    (X : Assignment V Q) (g : Assignment V Q → ℝ≥0∞) :
    eventAvg W E X (fun Y => eventAvg U F Y g) = eventAvg (W ∪ U) (E ∩ F) X g := by
  let f := fun Z => if Z ∈ E ∩ F then g Z else 0
  have hp (Z : Assignment V Q) : f (patchAssign (W ∪ U) Z X) =
      if Z ∈ E ∩ F then g (patchAssign (W ∪ U) Z X) else 0 := by
    have hf := dependsOnlyOn_inter hE hF
    unfold f
    simp only [hf _ Z (fun _ hv => patchAssign_of_mem hv Z X)]
  unfold eventAvg
  simp_rw [← hp]
  rw [← unifAvg_patchAssign_union h X f]
  refine unifAvg_congr fun σ => ?_
  have heq (τ : Assignment V Q) :
      f (patchAssign U τ (patchAssign W σ X)) =
        if σ ∈ E then
          if τ ∈ F then g (patchAssign U τ (patchAssign W σ X)) else 0
        else 0 := by
    unfold f
    simp only [Finset.mem_inter, hE _ σ (fun v hv =>
      (patchAssign_of_notMem (Finset.disjoint_left.mp h hv) _ _).trans
        (patchAssign_of_mem hv _ _)), hF _ τ (fun _ hv => patchAssign_of_mem hv τ _)]
    by_cases he : σ ∈ E <;> simp [he]
  simp_rw [heq]
  by_cases hs : σ ∈ E <;> simp only [hs, ↓reduceIte, unifAvg_const]

omit [∀ v, DecidableEq (Q v)] in
private lemma violationTrial_cost (a b : ℝ≥0∞) (Φ : CSPFormula V Q C) (c : C)
    (X : Assignment V Q) (g : Assignment V Q → ℝ≥0∞) :
    costExp a b (violationTrial Φ c X) (fun o => o.elim 0 g) =
      a + b * (2 * (Φ.vbl c).card + 1 : ℕ) +
        unifAvg fun σ => if Φ.violates c σ then g (patchAssign (Φ.vbl c) σ X) else 0 := by
  rw [violationTrial, costExp_costMap, costExp_drawChecked, Nat.cast_zero, mul_zero, zero_add]
  congr 1
  refine unifAvg_congr fun σ => ?_
  cases Φ.violates c σ <;> rfl

omit [∀ v, DecidableEq (Q v)] in
lemma violationTrial_success (Φ : CSPFormula V Q C) (c : C) (X : Assignment V Q) :
    trialSuccess (violationTrial Φ c X) = ENNReal.ofReal (Φ.violProb c) := by
  classical
  rw [trialSuccess, violationTrial_cost, zero_mul, zero_add, zero_add, CSPFormula.violProb,
    ← unifAvg_indicator]
  exact unifAvg_congr fun σ => by simp [CSPFormula.violSet]

private lemma drawViolation_law (Φ : CSPFormula V Q C) {c : C} (hp : 0 < Φ.violProb c)
    (X : Assignment V Q) (g : Assignment V Q → ℝ≥0∞) :
    costExp 0 0 (drawViolation Φ c X) g =
      (ENNReal.ofReal (Φ.violProb c))⁻¹ * eventAvg (Φ.vbl c) (Φ.violSet c) X g := by
  have hs : trialSuccess (violationTrial Φ c X) ≠ 0 :=
    (violationTrial_success Φ c X).trans_ne (ENNReal.ofReal_pos.mpr hp).ne'
  rw [drawViolation, costExp_rejectLoop _ _ _ hs, violationTrial_cost, zero_mul, zero_add,
    zero_add, violationTrial_success, ENNReal.div_eq_inv_mul, eventAvg]
  congr 1
  exact unifAvg_congr fun σ => by simp [CSPFormula.violSet]

omit [∀ v, DecidableEq (Q v)] in
private lemma drawViolation_cost (a b : ℝ≥0∞) (Φ : CSPFormula V Q C) {c : C}
    (hp : 0 < Φ.violProb c) (X : Assignment V Q) :
    costExp a b (drawViolation Φ c X) (fun _ => 0) =
      (a + b * (2 * (Φ.vbl c).card + 1 : ℕ)) * ENNReal.ofReal (Φ.violProb c)⁻¹ := by
  have hs : trialSuccess (violationTrial Φ c X) ≠ 0 :=
    (violationTrial_success Φ c X).trans_ne (ENNReal.ofReal_pos.mpr hp).ne'
  rw [drawViolation, costExp_rejectLoop _ _ _ hs, violationTrial_cost, violationTrial_success,
    ENNReal.ofReal_inv_of_pos hp, div_eq_mul_inv]
  simp only [ite_self, unifAvg_const, add_zero]

omit [∀ v, Nonempty (Q v)] in
private lemma eventAvg_mul (W : Finset V) (E : Finset (Assignment V Q)) (X : Assignment V Q)
    (a : ℝ≥0∞) (g : Assignment V Q → ℝ≥0∞) :
    eventAvg W E X (fun Y => a * g Y) = a * eventAvg W E X g := by
  rw [eventAvg, eventAvg, ← unifAvg_mul_left]
  exact unifAvg_congr fun σ => by split_ifs <;> simp

variable [DecidableEq C]

private lemma drawViolations_law (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    (L : List C) (hL : L.Nodup) (hsub : L.toFinset ⊆ 𝒞)
    (hind : ∀ u ∈ L.toFinset, ∀ v ∈ L.toFinset, ¬(Φ.depGraph 𝒞).Adj u v)
    (hp : ∀ c ∈ L.toFinset, 0 < Φ.violProb c)
    (X : Assignment V Q) (g : Assignment V Q → ℝ≥0∞) :
    costExp 0 0 (costFold (drawViolation Φ) L X) g =
      (ENNReal.ofReal (∏ c ∈ L.toFinset, Φ.violProb c))⁻¹ *
        eventAvg (Φ.vblSet L.toFinset) (Φ.allViolSet L.toFinset) X g := by
  induction L generalizing X with
  | nil =>
    have he : Φ.allViolSet ∅ = Finset.univ := by ext; simp [CSPFormula.allViolSet]
    simp [costExp_costFold_nil, eventAvg, he, CSPFormula.vblSet, patchAssign_empty,
      unifAvg_const]
  | cons c L ih =>
    rw [List.toFinset_cons] at hsub hind hp ⊢
    have hc : c ∉ L.toFinset := by simpa using (List.nodup_cons.mp hL).1
    have hsub' := (Finset.subset_insert c L.toFinset).trans hsub
    have hi := ih (List.nodup_cons.mp hL).2 hsub'
      (fun u hu v hv => hind u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
      (fun u hu => hp u (Finset.mem_insert_of_mem hu))
    have hd : Disjoint (Φ.vbl c) (Φ.vblSet L.toFinset) := by
      refine Finset.disjoint_left.mpr fun v hv h => ?_
      obtain ⟨d, hd, hvd⟩ := Finset.mem_biUnion.mp h
      exact hind c (Finset.mem_insert_self _ _) d (Finset.mem_insert_of_mem hd)
        ⟨hsub (Finset.mem_insert_self _ _), hsub' hd, fun he => hc (he ▸ hd),
          v, Finset.mem_inter.mpr ⟨hv, hvd⟩⟩
    have hW : Φ.vblSet (insert c L.toFinset) = Φ.vbl c ∪ Φ.vblSet L.toFinset :=
      by simp [CSPFormula.vblSet]
    have hE : Φ.allViolSet (insert c L.toFinset) =
        Φ.violSet c ∩ Φ.allViolSet L.toFinset := by
      ext σ
      simp [CSPFormula.mem_allViolSet_iff, CSPFormula.mem_violSet_iff]
    have hcpos := hp c (Finset.mem_insert_self _ _)
    rw [costExp_costFold_cons, drawViolation_law Φ hcpos, hW, hE, Finset.prod_insert hc,
      ENNReal.ofReal_mul hcpos.le, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
        (Or.inl ENNReal.ofReal_ne_top)]
    simp_rw [hi]
    rw [eventAvg_mul, eventAvg_union hd (dependsOnlyOn_violSet Φ c)
      (dependsOnlyOn_allViolSet Φ L.toFinset), mul_assoc]

omit [∀ v, DecidableEq (Q v)] in
private lemma drawViolations_cost (a b : ℝ≥0∞) (Φ : CSPFormula V Q C) (L : List C)
    (hL : L.Nodup) (hp : ∀ c ∈ L.toFinset, 0 < Φ.violProb c) (X : Assignment V Q) :
    costExp a b (costFold (drawViolation Φ) L X) (fun _ => 0) =
      ∑ c ∈ L.toFinset,
        (a + b * (2 * (Φ.vbl c).card + 1 : ℕ)) * ENNReal.ofReal (Φ.violProb c)⁻¹ := by
  induction L generalizing X with
  | nil => simp [costExp_costFold_nil]
  | cons c L ih =>
    rw [List.toFinset_cons] at hp ⊢
    have hi := ih (List.nodup_cons.mp hL).2 (fun u hu => hp u (Finset.mem_insert_of_mem hu))
    have hc : c ∉ L.toFinset := by simpa using (List.nodup_cons.mp hL).1
    rw [costExp_costFold_cons, Finset.sum_insert hc]
    simp_rw [hi]
    rw [costExp_const, drawViolation_cost a b Φ (hp c (Finset.mem_insert_self _ _)) X]

end ScopeLaws

section OuterLoop

variable [∀ v, DecidableEq (Q v)] [DecidableEq C]

omit [DecidableEq C] in
private lemma completeScopes_law (Φ : CSPFormula V Q C) (T F : Finset C)
    (Y : Assignment V Q) (g : Assignment V Q → ℝ≥0∞) :
    costExp 0 0 (costBind (drawVars (Φ.vblSet F \ Φ.vblSet T).toList Y) fun Z =>
        costMap 0 (fun ok => if ok then some Z else none) (checkFamily Φ F.toList Z))
      (fun o => o.elim 0 g) =
    eventAvg (Φ.vblSet F \ Φ.vblSet T) Finset.univ Y
      (fun Z => if Z ∈ Φ.solSet F then g Z else 0) := by
  rw [costExp_costBind, costExp_drawVars _ _ (Finset.nodup_toList _),
    Finset.toList_toFinset, zero_mul, zero_add, eventAvg]
  refine unifAvg_congr fun σ => ?_
  rw [costExp_costMap, costExp_checkFamily]
  simp only [zero_mul, zero_add, Finset.mem_univ, ↓reduceIte, decide_eq_true_eq]
  split_ifs <;> rfl

private lemma localCondTrial_law (Φ : CSPFormula V Q C) {𝒞 T : Finset C} (F : Finset C)
    (hsub : T ⊆ 𝒞) (hind : ∀ u ∈ T, ∀ v ∈ T, ¬(Φ.depGraph 𝒞).Adj u v)
    (hp : ∀ c ∈ T, 0 < Φ.violProb c) (X : Assignment V Q) (g : Assignment V Q → ℝ≥0∞) :
    costExp 0 0 (localCondTrial Φ T F X) (fun o => o.elim 0 g) =
      (ENNReal.ofReal (∏ c ∈ T, Φ.violProb c))⁻¹ *
        eventAvg (Φ.vblSet (T ∪ F)) (Φ.allViolSet T ∩ Φ.solSet F) X g := by
  rw [localCondTrial, localAttemptOn, costExp_costBind, drawViolations_law Φ T.toList T.nodup_toList
    (by simpa using hsub : T.toList.toFinset ⊆ 𝒞) (by simpa using hind) (by simpa using hp),
    Finset.toList_toFinset]
  simp_rw [completeScopes_law]
  have hdisj : Disjoint (Φ.vblSet T) (Φ.vblSet F \ Φ.vblSet T) :=
    Finset.disjoint_left.mpr fun _ h hh => (Finset.mem_sdiff.mp hh).2 h
  have hW : Φ.vblSet T ∪ (Φ.vblSet F \ Φ.vblSet T) = Φ.vblSet (T ∪ F) := by
    rw [Finset.union_sdiff_self_eq_union]
    ext v
    simp [CSPFormula.vblSet, or_and_right, exists_or]
  rw [eventAvg_union hdisj (dependsOnlyOn_allViolSet Φ T) (F := Finset.univ)
      (fun _ _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)),
    Finset.inter_univ, hW, eventAvg, eventAvg]
  have hF : Φ.vblSet F ⊆ Φ.vblSet (T ∪ F) :=
    Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_right
  congr 1
  refine unifAvg_congr fun σ => ?_
  have h := dependsOnlyOn_solSet Φ F (patchAssign (Φ.vblSet (T ∪ F)) σ X) σ
    (fun _ hv => patchAssign_of_mem (hF hv) σ X)
  by_cases hs : σ ∈ Φ.allViolSet T <;> simp [hs, h]

omit [DecidableEq C] in
/-- The time of one attempt consists of the separate rejection loops, the remaining variable
draws, and a single traversal of the boundary. -/
@[expose] noncomputable def localAttemptSteps (Φ : CSPFormula V Q C) (T F : Finset C) : ℝ :=
  (∑ c ∈ T, (2 * ((Φ.vbl c).card : ℝ) + 1) * (Φ.violProb c)⁻¹) +
    (((Φ.vblSet F \ Φ.vblSet T).card : ℝ) + (∑ c ∈ F, ((Φ.vbl c).card + 1 : ℕ) : ℕ))

omit [DecidableEq C] [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] in
lemma localAttemptSteps_nonneg (Φ : CSPFormula V Q C) (T F : Finset C) :
    0 ≤ localAttemptSteps Φ T F := by
  unfold localAttemptSteps
  refine add_nonneg (Finset.sum_nonneg fun c _ => ?_) (by positivity)
  have h : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  positivity

omit [DecidableEq C] [∀ v, DecidableEq (Q v)] in
private lemma localCondTrial_cost (a b : ℝ≥0∞) (Φ : CSPFormula V Q C) (T F : Finset C)
    (hp : ∀ c ∈ T, 0 < Φ.violProb c) (X : Assignment V Q) :
    costExp a b (localCondTrial Φ T F X) (fun _ => 0) =
      (∑ c ∈ T, (a + b * (2 * (Φ.vbl c).card + 1 : ℕ)) * ENNReal.ofReal (Φ.violProb c)⁻¹) +
      (b * (Φ.vblSet F \ Φ.vblSet T).card +
        (a * F.card + b * (∑ c ∈ F, ((Φ.vbl c).card + 1 : ℕ)))) := by
  classical
  rw [localCondTrial, localAttemptOn, costExp_costBind]
  simp only [costExp_costBind, costExp_drawVars a b (Finset.nodup_toList _),
    costExp_costMap, costExp_checkFamily, Nat.cast_zero, mul_zero, zero_add, add_zero,
    Finset.length_toList, unifAvg_const]
  rw [costExp_const, drawViolations_cost a b Φ _ T.nodup_toList (by simpa using hp),
    Finset.toList_toFinset]

variable [LinearOrder C]

/-- Positive mass of the tree event guarantees that all inner loops and the outer loop can
succeed. No lower bound on individual positive violation probabilities is required. -/
lemma localCond_pos (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) :
    (∀ c ∈ T, 0 < Φ.violProb c) ∧ 0 < uniformProb (treeEvent Φ 𝒞 c₀ T) := by
  refine ⟨fun c hc => ?_, div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hE)) (by positivity)⟩
  obtain ⟨σ, hσ⟩ := hE
  have hm := (Φ.mem_allViolSet_iff T σ).mp (Finset.mem_inter.mp hσ).1 c hc
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, (Φ.mem_violSet_iff c σ).mpr hm⟩))
    (by positivity)

/-- Exact probability of passing the boundary test in a full attempt. -/
theorem localCondTrial_success (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) (X : Assignment V Q) :
    trialSuccess (localCondTrial Φ T (freeOne Φ 𝒞 c₀ T) X) =
      ENNReal.ofReal (uniformProb (treeEvent Φ 𝒞 c₀ T) / ∏ c ∈ T, Φ.violProb c) := by
  obtain ⟨hsub, _, ht⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
  have hp := (localCond_pos Φ hE).1
  rw [trialSuccess, localCondTrial_law Φ _ hsub ht.indep hp, eventAvg, unifAvg_indicator,
    ENNReal.ofReal_div_of_pos (Finset.prod_pos hp), ENNReal.div_eq_inv_mul]
  rfl

private lemma localCondTrial_ne_zero (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) (X : Assignment V Q) :
    trialSuccess (localCondTrial Φ T (freeOne Φ 𝒞 c₀ T) X) ≠ 0 := by
  obtain ⟨hp, he⟩ := localCond_pos Φ hE
  rw [localCondTrial_success Φ hT hE]
  exact (ENNReal.ofReal_pos.mpr (div_pos he (Finset.prod_pos hp))).ne'

/-- Exact conditional law of the nested rejection loops. -/
theorem localCondDrawPMF_prob_eq (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty)
    (X Y : Assignment V Q) :
    pmfProb (localCondDrawPMF Φ 𝒞 c₀ T X) (fun s => s.val = Y) =
      (((treeEvent Φ 𝒞 c₀ T).filter
        (fun σ => patchAssign (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)) σ X = Y)).card : ℝ) /
        ((treeEvent Φ 𝒞 c₀ T).card : ℝ) := by
  obtain ⟨hsub, _, ht⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
  obtain ⟨hp, he⟩ := localCond_pos Φ hE
  let E := treeEvent Φ 𝒞 c₀ T
  let W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  let A := E.filter (fun σ => patchAssign W σ X = Y)
  have hA : eventAvg W E X (fun Z => if Z = Y then 1 else 0) = ENNReal.ofReal (uniformProb A) := by
    rw [eventAvg, ← unifAvg_indicator]
    refine unifAvg_congr fun σ => ?_
    by_cases hσ : σ ∈ E <;> simp [A, hσ]
  have hprod := Finset.prod_pos hp
  rw [pmfProb_eq_costExp (localCondDrawPMF Φ 𝒞 c₀ T X) (fun Z => Z = Y),
    localCondDrawPMF, costExp_rejectLoop _ _ _ (localCondTrial_ne_zero Φ hT hE X),
    localCondTrial_law Φ _ hsub ht.indep hp, localCondTrial_success Φ hT hE]
  have hAf := hA
  unfold E W treeEvent at hAf
  rw [hAf, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hprod.le, ENNReal.toReal_ofReal (uniformProb_nonneg A),
    ENNReal.toReal_ofReal (div_pos he hprod).le]
  rw [div_div_eq_mul_div, mul_right_comm, inv_mul_cancel₀ hprod.ne', one_mul]
  unfold uniformProb
  have hN : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by positivity
  exact div_div_div_cancel_right₀ hN _ _

omit [∀ v, Nonempty (Q v)] in
/-- Expected oracle query count for the local rejection-sampling draw on `T` in Section 6.2
(proof of **Lemma 6.2**, `lem:samp-insert-erase-completed`):
`(∑_{c ∈ T} p_c⁻¹ + |free^(1)(T)|) * (∏_{c ∈ T} p_c) / ℙ[ℰ_T]`. -/
@[expose] noncomputable def localCondDrawExpQueries
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) : ℝ :=
  ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒞 c₀ T).card : ℝ)) *
    (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒞 c₀ T)

omit [∀ v, Nonempty (Q v)] in
lemma localCondDrawExpQueries_nonneg
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    0 ≤ localCondDrawExpQueries Φ 𝒞 c₀ T := by
  unfold localCondDrawExpQueries
  have h1 : 0 ≤ ∑ c ∈ T, (Φ.violProb c)⁻¹ :=
    Finset.sum_nonneg fun c _ => inv_nonneg.mpr (uniformProb_nonneg _)
  have h2 : 0 ≤ ∏ c ∈ T, Φ.violProb c :=
    Finset.prod_nonneg fun c _ => uniformProb_nonneg _
  have h3 : 0 ≤ uniformProb (treeEvent Φ 𝒞 c₀ T) := uniformProb_nonneg _
  positivity

/-- Expected steps, with the cost of each individual scope and each boundary test. -/
@[expose] noncomputable def localCondDrawExpSteps (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (c₀ : C) (T : Finset C) : ℝ :=
  localAttemptSteps Φ T (freeOne Φ 𝒞 c₀ T) *
    (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒞 c₀ T)

private lemma localCondDraw_cost_of_attempt (a b : ℝ≥0∞) (Φ : CSPFormula V Q C)
    {𝒞 T : Finset C} {c₀ : C} (hT : T ∈ Φ.twoTrees 𝒞 c₀)
    (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) (X : Assignment V Q) (r : ℝ)
    (hr : costExp a b (localCondTrial Φ T (freeOne Φ 𝒞 c₀ T) X) (fun _ => 0) =
      ENNReal.ofReal r) :
    costExp a b (localCondDrawPMF Φ 𝒞 c₀ T X) (fun _ => 0) =
      ENNReal.ofReal (r * (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒞 c₀ T)) := by
  obtain ⟨hp, he⟩ := localCond_pos Φ hE
  have hprod := Finset.prod_pos hp
  have h0 : (fun o : Option (Assignment V Q) => o.elim (0 : ℝ≥0∞) fun _ => 0) =
      fun _ => 0 := funext fun o => by cases o <;> rfl
  rw [localCondDrawPMF, costExp_rejectLoop _ _ _ (localCondTrial_ne_zero Φ hT hE X), h0,
    hr, localCondTrial_success Φ hT hE, ← ENNReal.ofReal_div_of_pos (div_pos he hprod),
    div_div_eq_mul_div]

/-- Exact resource counts of the nested loops, obtained from the queries and draws in each
attempt and the exact renewal identity. -/
theorem localCondDrawPMF_cost (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty)
    (X : Assignment V Q) :
    HasFiniteCost (localCondDrawPMF Φ 𝒞 c₀ T X) ∧
    pmfExpQueries (localCondDrawPMF Φ 𝒞 c₀ T X) = localCondDrawExpQueries Φ 𝒞 c₀ T ∧
    pmfExpSteps (localCondDrawPMF Φ 𝒞 c₀ T X) = localCondDrawExpSteps Φ 𝒞 c₀ T := by
  obtain ⟨hp, he⟩ := localCond_pos Φ hE
  let F := freeOne Φ 𝒞 c₀ T
  have hq : costExp 1 0 (localCondDrawPMF Φ 𝒞 c₀ T X) (fun _ => 0) =
      ENNReal.ofReal (localCondDrawExpQueries Φ 𝒞 c₀ T) := by
    refine localCondDraw_cost_of_attempt 1 0 Φ hT hE X _ ?_
    have hn : ∀ c ∈ T, 0 ≤ (Φ.violProb c)⁻¹ := fun c hc => (inv_pos.mpr (hp c hc)).le
    rw [localCondTrial_cost _ _ _ _ _ hp, ENNReal.ofReal_add (Finset.sum_nonneg hn)
      (by positivity), ENNReal.ofReal_sum_of_nonneg hn, ENNReal.ofReal_natCast]
    simp
  have ht : costExp 0 1 (localCondDrawPMF Φ 𝒞 c₀ T X) (fun _ => 0) =
      ENNReal.ofReal (localCondDrawExpSteps Φ 𝒞 c₀ T) := by
    refine localCondDraw_cost_of_attempt 0 1 Φ hT hE X _ ?_
    have hn : ∀ c ∈ T, 0 ≤ (2 * ((Φ.vbl c).card : ℝ) + 1) * (Φ.violProb c)⁻¹ :=
      fun c hc => mul_nonneg (by positivity) (inv_pos.mpr (hp c hc)).le
    rw [localCondTrial_cost _ _ _ _ _ hp, localAttemptSteps,
      ENNReal.ofReal_add (Finset.sum_nonneg hn) (by positivity), ENNReal.ofReal_sum_of_nonneg hn,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [zero_mul, one_mul, zero_add, ENNReal.ofReal_natCast]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_mul (by positivity)]
    simp
  have hf := hasFiniteCost_of_costExp (hq.trans_ne ENNReal.ofReal_ne_top)
    (ht.trans_ne ENNReal.ofReal_ne_top)
  rw [hf.costExp_queries] at hq
  rw [hf.costExp_steps] at ht
  have ht0 : 0 ≤ localCondDrawExpSteps Φ 𝒞 c₀ T :=
    div_nonneg (mul_nonneg (localAttemptSteps_nonneg Φ T F) (Finset.prod_pos hp).le) he.le
  exact ⟨hf, (ENNReal.ofReal_eq_ofReal_iff (pmfExpQueries_nonneg _)
    (localCondDrawExpQueries_nonneg Φ 𝒞 c₀ T)).mp hq,
    (ENNReal.ofReal_eq_ofReal_iff (pmfExpSteps_nonneg _) ht0).mp ht⟩

end OuterLoop

section StepBounds

variable [DecidableEq C] [LinearOrder C]

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] in
lemma freeOne_subset (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    freeOne Φ 𝒞 c₀ T ⊆ 𝒞 :=
  (Finset.filter_subset _ _).trans Finset.sdiff_subset

omit [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C] in
private lemma localAttemptSteps_le (Φ : CSPFormula V Q C) {T F : Finset C} {k : ℕ}
    (hT : ∀ c ∈ T, (Φ.vbl c).card ≤ k) (hF : ∀ c ∈ F, (Φ.vbl c).card ≤ k) :
    localAttemptSteps Φ T F ≤
      (2 * (k : ℝ) + 1) * ((∑ c ∈ T, (Φ.violProb c)⁻¹) + (F.card : ℝ)) := by
  rw [localAttemptSteps, mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun c hc => ?_) ?_
  · have h : ((Φ.vbl c).card : ℝ) ≤ k := by exact_mod_cast hT c hc
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (uniformProb_nonneg _))
  · have hdraw := (Finset.card_le_card
        (Finset.sdiff_subset : Φ.vblSet F \ Φ.vblSet T ⊆ Φ.vblSet F)).trans
          (card_vblSet_le_width Φ hF)
    have hle := Nat.add_le_add hdraw (checkFamily_steps_le Φ hF)
    have heq : k * F.card + (k + 1) * F.card = (2 * k + 1) * F.card := by ring
    rw [heq] at hle
    exact_mod_cast hle

omit [∀ v, Nonempty (Q v)] in
/-- A uniform upper bound on the expected work of Algorithm 4's local conditioning. -/
theorem localCondDrawExpSteps_le [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C)
    {𝒞 T : Finset C} {c₀ : C} {k : ℕ} (hT : T ⊆ 𝒞) (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    localCondDrawExpSteps Φ 𝒞 c₀ T ≤ (2 * (k : ℝ) + 1) * localCondDrawExpQueries Φ 𝒞 c₀ T := by
  rw [localCondDrawExpSteps, localCondDrawExpQueries, ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (localAttemptSteps_le Φ (fun c hc => hk c (hT hc))
        (fun c hc => hk c (freeOne_subset Φ 𝒞 c₀ T hc)))
      (Finset.prod_nonneg fun _ _ => uniformProb_nonneg _)) (uniformProb_nonneg _)

lemma localUnifRedrawPMF_prob_eq [∀ v, DecidableEq (Q v)]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (X Y : Assignment V Q) :
    pmfProb (localUnifRedrawPMF Φ 𝒞 c₀ T X) (fun s => s.val = Y) =
      ((Finset.univ.filter
        (fun σ => patchAssign (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)) σ X = Y)).card : ℝ) /
      (Fintype.card (Assignment V Q) : ℝ) := by
  let W := Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)
  let A := Finset.univ.filter (fun σ => patchAssign W σ X = Y)
  have h : unifAvg (fun σ => if patchAssign W σ X = Y then 1 else 0) =
      ENNReal.ofReal (uniformProb A) := by
    rw [← unifAvg_indicator]
    exact unifAvg_congr fun σ => by simp [A]
  rw [pmfProb_eq_costExp (localUnifRedrawPMF Φ 𝒞 c₀ T X) (fun Z => Z = Y), localUnifRedrawPMF,
    costExp_drawVars _ _ W.nodup_toList, zero_mul, zero_add, Finset.toList_toFinset, h,
    ENNReal.toReal_ofReal (uniformProb_nonneg A)]
  rfl

omit [Fintype V] [DecidableEq C] [LinearOrder C] in
lemma drawVars_cost [Finite V] (W : Finset V) (X : Assignment V Q) :
    HasFiniteCost (drawVars W.toList X) ∧ pmfExpQueries (drawVars W.toList X) = 0 ∧
    pmfExpSteps (drawVars W.toList X) = (W.card : ℝ) := by
  let _ := Fintype.ofFinite V
  have h (a b : ℝ≥0∞) : costExp a b (drawVars W.toList X) (fun _ => 0) =
      b * W.card := by
    rw [costExp_drawVars _ _ W.nodup_toList, Finset.length_toList,
      unifAvg_const, add_zero]
  have hq := h 1 0
  have ht := h 0 1
  rw [zero_mul] at hq
  rw [one_mul] at ht
  have hf := hasFiniteCost_of_costExp (hq.trans_ne ENNReal.zero_ne_top)
    (ht.trans_ne (ENNReal.natCast_ne_top _))
  rw [hf.costExp_queries] at hq
  rw [hf.costExp_steps] at ht
  refine ⟨hf, ?_, ?_⟩
  · rw [← ENNReal.toReal_ofReal (pmfExpQueries_nonneg _), hq, ENNReal.toReal_zero]
  · rw [← ENNReal.toReal_ofReal (pmfExpSteps_nonneg _), ht, ENNReal.toReal_natCast]

omit [Fintype V] in
lemma localUnifRedrawPMF_cost [Finite V] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (X : Assignment V Q) :
    HasFiniteCost (localUnifRedrawPMF Φ 𝒞 c₀ T X) ∧
    pmfExpQueries (localUnifRedrawPMF Φ 𝒞 c₀ T X) = 0 ∧
    pmfExpSteps (localUnifRedrawPMF Φ 𝒞 c₀ T X) =
      ((Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)).card : ℝ) :=
  drawVars_cost _ X

end StepBounds

end Papers.arxiv_2608_08616
