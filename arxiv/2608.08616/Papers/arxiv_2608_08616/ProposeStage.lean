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

public import Papers.arxiv_2608_08616.ProposeStageCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3: Stages 2 & 3 of Algorithm 5 (`Propose`)

This module completes the analysis of Stages 2 and 3 (`proposeStage23PMF`) of **Algorithm 5**
(`Propose`, `alg:samp-propose`, **Lemma 6.3** `lem:samp-tree-law`, Eq. 39) from Hongyang Liu,
Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou, "A Counting and Sampling Lovász Local
Lemma" (`arXiv:2608.08616v3`), building on `Papers.arxiv_2608_08616.ProposeStageCore`:

1. **Named Stage 2–3 specification (`ProposeStage23Spec`)**: bundles the exact acceptance law,
   finite expected cost (`HasFiniteCost`), and short-circuiting expected query/step bounds for a
   fixed tentative $2$-tree `T ∈ 𝔗_{𝒟, c₀}`.
2. **Stage 2–3 assembly helpers**: partition identities over `assignedRejected` and
   `assignedNbrTwo`, per-vertex `ReciprocalTest(𝒪_{T, c})` (**Algorithm 6**
   `alg:samp-reciprocal-test`, **Lemma 6.5** `lem:samp-reciprocal-test`) and Stage 3 final parity
   check (`finalCheckPMF`) specifications, and `costMap` collapse of the final output selection.
3. **Main theorem (`proposeStage23_spec`)**: proves `ProposeStage23Spec` for
   `proposeStage23PMF Φ 𝒟 c₀ T childRaw` assuming every recursive child `childRaw i` satisfies
   `ProposeLawSpec` under **Condition 1.1** (`cond:sym-counting-LLL`).
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Named Specification for Stages 2 & 3 -/

section Stage23SpecDef

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

/-- Exact acceptance law, finite expected cost, and expected query/step bounds for Stages 2 and 3
of **Algorithm 5** (`Propose`, `alg:samp-propose`, **Lemma 6.3** `lem:samp-tree-law`, Eq. 39) on a
fixed tentative $2$-tree `T ∈ 𝔗_{𝒟, c₀}`. -/
structure ProposeStage23Spec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (T : Finset C)
    (p : ℝ) (D k : ℕ) (μ : CostedPMF (Option (Finset C))) : Prop where
  /-- Exact probability of accepting and outputting `some T` (and `0` for `T' ≠ T`). -/
  prob_some :
    ∀ T' : Finset C,
      pmfProb μ (fun s => s.val = some T') =
        if T' = T then
          (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
          (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
          (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹)
        else 0
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost μ
  /-- Expected oracle queries bounded by Stage 2 plus Stage 3 short-circuiting budgets. -/
  expQueries_le :
    pmfExpQueries μ ≤
      (T.card : ℝ) *
        (10 * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * 200) +
      (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
          (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) * 200
  /-- Expected time steps bounded by Stage 2 plus Stage 3 short-circuiting budgets. -/
  expSteps_le :
    pmfExpSteps μ ≤
      (T.card : ℝ) *
        (37 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) *
            (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
              ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) + 1)) +
      (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
          (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) *
        (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) + 1)

end Stage23SpecDef

/-! ### 2. Stage 2 & Stage 3 Assembly Helpers -/

section Stage23Helpers

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] in
private lemma prod_assignedRejected_eq (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) (f : C → ℝ) :
    ∏ c ∈ T, ∏ b ∈ assignedRejected Φ 𝒟 c₀ T c, f b =
      ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, f b := by
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  rw [← Finset.prod_biUnion]
  · congr 1; ext b
    simp only [Finset.mem_biUnion, assignedRejected, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hbR, _⟩; exact hbR
    · intro hbR
      have hspec := canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T
      have hfix := canonicalTree_fixed_point Φ hT
      have hb_nb : b ∈ Φ.inclNbrTwo 𝒟 T := by
        rw [CSPFormula.inclNbrTwo, Finset.mem_filter]
        refine ⟨hspec.rejected_sub hbR, ?_⟩
        rcases hspec.rejected_nbr b hbR with ⟨u, hu, hadj⟩
        rw [hfix] at hu
        exact Or.inr ⟨u, hu, hadj⟩
      obtain ⟨c, hcT, hass⟩ := assignRoot_some_of_mem_inclNbrTwo Φ hb_nb
      exact ⟨c, hcT, hbR, hass⟩
  · intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb1 hb2
    have h1 := (Finset.mem_filter.mp hb1).2
    have h2 := (Finset.mem_filter.mp hb2).2
    rw [h1] at h2
    exact hne (Option.some.inj h2)

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] in
private lemma prod_assignedNbrTwo_eq (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (T : Finset C)
    (f : Fin (nbrTwoList Φ 𝒟 c₀ T).length → ℝ) :
    ∏ c ∈ T, ∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset, f i =
      ∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length, f i := by
  rw [← Finset.prod_biUnion]
  · congr 1; ext i
    simp only [Finset.mem_biUnion, List.mem_toFinset, assignedNbrTwo, List.mem_filter,
      List.mem_reverse, List.mem_finRange, true_and, beq_iff_eq, Finset.mem_univ, iff_true]
    have hd_nb : (nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2 ∈ Φ.inclNbrTwo 𝒟 T := by
      have hmem := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.2)
      exact (Finset.mem_erase.mp hmem).2
    exact assignRoot_some_of_mem_inclNbrTwo Φ hd_nb
  · intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : assignRoot Φ 𝒟 T ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) = some c₁ := by
      simpa only [assignedNbrTwo, List.mem_toFinset, List.mem_filter, List.mem_reverse,
        List.mem_finRange, true_and, beq_iff_eq] using hi1
    have h2 : assignRoot Φ 𝒟 T ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) = some c₂ := by
      simpa only [assignedNbrTwo, List.mem_toFinset, List.mem_filter, List.mem_reverse,
        List.mem_finRange, true_and, beq_iff_eq] using hi2
    rw [h1] at h2
    exact hne (Option.some.inj h2)

private lemma costBind_costPure_eq_costMap {α β : Type*} (μ : CostedPMF α) (f : α → β) :
    costBind μ (fun a => costPure (f a)) = costMap 0 f μ := by
  ext z
  simp only [costBind_def, costPure_def, addCost_def, costMap_def, PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (⟨f x.val, 0, 0⟩ : CostedOutcome β)]
  · simp only [PMF.pure_apply_self, mul_ite, mul_one, mul_zero]
    rw [Nat.zero_add, Nat.zero_add, Nat.add_zero]
  · intro a ha
    simp only [PMF.pure_apply, ha, ↓reduceIte, ite_self]

omit [∀ v, DecidableEq (Q v)] [Fintype V] in
private lemma proposeStage23PMF_eq_costMap (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C)
    (T : Finset C)
    (childRaw : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C))) :
    let childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)) := fun i =>
      addCost 0 1 (childRaw i)
    let stage2List : List (CostedPMF Bool) := (T.sort (· ≤ ·)).map fun c =>
      costMap 0 Bool.not (reciprocalTestCosted (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c))
    let stage3List : List (CostedPMF Bool) :=
      (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).reverse.map fun i =>
        finalCheckPMF (childProp i)
    proposeStage23PMF Φ 𝒟 c₀ T childRaw =
      addCost 0 (prepareProposal Φ 𝒟 c₀ T).steps
        (costMap 0 (fun failed => if failed then none else some T)
          (shortCircuitPassPMF (stage2List ++ stage3List))) := by
  intro childProp stage2List stage3List
  rw [proposeStage23PMF]
  have hfun : (fun failed : Bool => if failed then costPure (none : Option (Finset C))
      else costPure (some T)) = fun failed => costPure (if failed then none else some T) := by
    funext failed; cases failed <;> rfl
  rw [hfun, costBind_costPure_eq_costMap]

private structure Stage2ItemSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (T : Finset C)
    (p : ℝ) (D k : ℕ)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (c : C) : Prop where
  passProb :
    pmfProb (costMap 0 Bool.not (reciprocalTestCosted
        (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c))) (fun z => z.val = false) =
      (2 * pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false))⁻¹
  finiteCost :
    HasFiniteCost (costMap 0 Bool.not (reciprocalTestCosted
      (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c)))
  expQueries_le :
    pmfExpQueries (costMap 0 Bool.not (reciprocalTestCosted
        (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c))) ≤
      10 * ((D : ℝ) + 1) ^ 2 +
        3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * 200
  expSteps_le :
    pmfExpSteps (costMap 0 Bool.not (reciprocalTestCosted
        (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c))) ≤
      25 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
        3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) *
          (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) + 1)

private lemma stage2Item_spec (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ}
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    {c : C} (h𝒪 : ProposeStageOracleSpec Φ 𝒟 c₀ T p D k childProp c) :
    Stage2ItemSpec Φ 𝒟 c₀ T p D k childProp c := by
  set 𝒪 := proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c
  have hrt := reciprocalTestCosted_spec 𝒪 h𝒪.passProb_ge h𝒪.finiteCost
  refine
    { passProb := ?_
      finiteCost := costMap_hasFiniteCost 0 Bool.not hrt.finiteCost
      expQueries_le := ?_
      expSteps_le := ?_ }
  · rw [pmfProb_costMap (P := fun b => b = false)]
    have hnot : pmfProb (reciprocalTestCosted 𝒪) (fun z => (!z.val) = false) =
        pmfProb (reciprocalTestCosted 𝒪) (fun z => z.val = true) :=
      pmfProb_congr _ fun z => by
        cases z.val <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
          Bool.true_eq_false]
    rw [hnot, hrt.acceptProb, one_div]
  · rw [(costMap_queries 0 Bool.not hrt.finiteCost.summable_queries).2]
    exact hrt.expQueries_le.trans h𝒪.scaledQueries_le
  · rw [(costMap_steps 0 Bool.not hrt.finiteCost.summable_steps).2, Nat.cast_zero, add_zero]
    exact hrt.expSteps_le.trans h𝒪.scaledSteps_le

private lemma stage2List_prod_passProb (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (h𝒪 : ∀ c ∈ T, ProposeStageOracleSpec Φ 𝒟 c₀ T p D k childProp c) :
    let S2 : List (CostedPMF Bool) := (T.sort (· ≤ ·)).map fun c =>
      costMap 0 Bool.not (reciprocalTestCosted (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c))
    (S2.map (fun μ => pmfProb μ (fun z => z.val = false))).prod =
      (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
      (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
      (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
        (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
        (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
          treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) := by
  intro S2
  simp only [S2, List.map_map]
  have hm : (T.sort (· ≤ ·)).map
      ((fun μ => pmfProb μ (fun z => z.val = false)) ∘ fun c =>
        costMap 0 Bool.not (reciprocalTestCosted (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c))) =
      (T.sort (· ≤ ·)).map (fun c =>
        (2 * pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false))⁻¹) :=
    List.map_congr_left fun c hcS =>
      (stage2Item_spec Φ childProp (h𝒪 c ((Finset.mem_sort (· ≤ ·)).mp hcS))).passProb
  rw [hm, prod_map_sort]
  have hstep : ∏ c ∈ T, (2 * pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c)
        (fun z => z.val = false))⁻¹ =
      ∏ c ∈ T, (((1 + Φ.violProb c) / 2) *
        (∏ b ∈ assignedRejected Φ 𝒟 c₀ T c, (1 - Φ.violProb b) / (1 + Φ.violProb b))⁻¹ *
        (∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
          (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S))⁻¹) := by
    refine Finset.prod_congr rfl fun c hcT => ?_
    rw [(h𝒪 c hcT).passProb, mul_inv, mul_inv, mul_inv, inv_inv]
    ring
  rw [hstep, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, Finset.prod_inv_distrib,
    prod_assignedRejected_eq Φ hT, prod_assignedNbrTwo_eq Φ 𝒟 c₀ T,
    ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun b _ => inv_div _ _
  · exact Finset.prod_congr rfl fun i _ => mul_inv _ _

omit [∀ v, Nonempty (Q v)] in
private lemma stage3List_prod_passProb (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ}
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        p D k T.card (childProp i)) :
    let S3 : List (CostedPMF Bool) :=
      (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).reverse.map fun i =>
        finalCheckPMF (childProp i)
    (S3.map (fun μ => pmfProb μ (fun z => z.val = false))).prod =
      ∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
        (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
          treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S) := by
  intro S3
  simp only [S3, List.map_map, List.map_reverse, List.prod_reverse]
  have hm : (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).map
      ((fun μ => pmfProb μ (fun z => z.val = false)) ∘ fun i => finalCheckPMF (childProp i)) =
      (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).map (fun i =>
        (1 : ℝ) - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
          treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S) :=
    List.map_congr_left fun i _ => by
      dsimp only [Function.comp_apply]
      rw [(finalCheckPMF_spec (childProp i) (hchild i).finiteCost).passProb, (hchild i).prob_even]
  rw [hm, ← Fin.prod_univ_def]

private lemma stage23_list_finiteCost (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ}
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        p D k T.card (childProp i))
    (h𝒪 : ∀ c ∈ T, ProposeStageOracleSpec Φ 𝒟 c₀ T p D k childProp c) :
    let S2 : List (CostedPMF Bool) := (T.sort (· ≤ ·)).map fun c =>
      costMap 0 Bool.not (reciprocalTestCosted (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c))
    let S3 : List (CostedPMF Bool) :=
      (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).reverse.map fun i =>
        finalCheckPMF (childProp i)
    ∀ μ ∈ S2 ++ S3, HasFiniteCost μ := by
  intro S2 S3 μ hμ
  rcases List.mem_append.mp hμ with h2 | h3
  · rcases List.mem_map.mp h2 with ⟨c, hcS, rfl⟩
    exact (stage2Item_spec Φ childProp (h𝒪 c ((Finset.mem_sort (· ≤ ·)).mp hcS))).finiteCost
  · rcases List.mem_map.mp h3 with ⟨i, _, rfl⟩
    exact (finalCheckPMF_spec (childProp i) (hchild i).finiteCost).finiteCost

private lemma stage23_prefix_S3_le (S2 S3 : List (CostedPMF Bool))
    (j : Fin (S2 ++ S3).length) (hj : S2.length ≤ j.1) :
    (((S2 ++ S3).take j.1).map (fun μ => pmfProb μ (fun z => z.val = false))).prod ≤
      (S2.map (fun μ => pmfProb μ (fun z => z.val = false))).prod := by
  rw [List.take_append, List.take_of_length_le hj, List.map_append, List.prod_append]
  exact mul_le_of_le_one_right (list_prod_pmfProb_nonneg S2)
    (list_prod_pmfProb_le_one (S3.take (j.1 - S2.length)))

private lemma proposeStage23_prob_some (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        p D k T.card (childProp i))
    (h𝒪 : ∀ c ∈ T, ProposeStageOracleSpec Φ 𝒟 c₀ T p D k childProp c) (T' : Finset C) :
    let S2 : List (CostedPMF Bool) := (T.sort (· ≤ ·)).map fun c =>
      costMap 0 Bool.not (reciprocalTestCosted (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c))
    let S3 : List (CostedPMF Bool) :=
      (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).reverse.map fun i =>
        finalCheckPMF (childProp i)
    pmfProb (costMap 0 (fun failed => if failed then none else some T)
        (shortCircuitPassPMF (S2 ++ S3))) (fun s => s.val = some T') =
      if T' = T then
        (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹)
      else 0 := by
  intro S2 S3
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hLLL.p_nonneg hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hsc := shortCircuitPassPMF_spec (S2 ++ S3) (stage23_list_finiteCost Φ childProp hchild h𝒪)
  rw [pmfProb_costMap (P := fun o => o = some T')]
  by_cases hEq : T' = T
  · subst hEq
    simp only [↓reduceIte]
    have hev : pmfProb (shortCircuitPassPMF (S2 ++ S3))
          (fun z => (if z.val then none else some T') = some T') =
        pmfProb (shortCircuitPassPMF (S2 ++ S3)) (fun z => z.val = false) :=
      pmfProb_congr _ fun z => by
        cases z.val with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true => simp only [↓reduceIte, reduceCtorEq, Bool.true_eq_false]
    rw [hev, hsc.passProb, List.map_append, List.prod_append,
      stage2List_prod_passProb Φ hT childProp h𝒪,
      stage3List_prod_passProb Φ childProp hchild, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hpos : 0 < (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T' (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T')[i.1]'i.2)) *
        (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T' (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T')[i.1]'i.2)).filter (fun S => Even S.card),
          treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T' (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T')[i.1]'i.2) S) :=
      lt_of_lt_of_le h1m12p (hchild i).passProb_ge
    have h1W : 1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T' (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T')[i.1]'i.2)).filter (fun S => Even S.card),
        treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T' (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T')[i.1]'i.2) S ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    rw [mul_assoc, inv_mul_cancel₀ h1W, mul_one]
  · simp only [hEq, ↓reduceIte]
    have hfalse : pmfProb (shortCircuitPassPMF (S2 ++ S3))
          (fun z => (if z.val then none else some T) = some T') =
        pmfProb (shortCircuitPassPMF (S2 ++ S3)) (fun _ => False) :=
      pmfProb_congr _ fun z => by
        cases z.val with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Ne.symm hEq]
        | true => simp only [↓reduceIte, reduceCtorEq]
    rw [hfalse, pmfProb_eq_pmfExp, pmfExp_def]
    simp only [↓reduceIte, mul_zero, tsum_zero]

private lemma proposeStage23_expQueries_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        p D k T.card (childProp i))
    (h𝒪 : ∀ c ∈ T, ProposeStageOracleSpec Φ 𝒟 c₀ T p D k childProp c) :
    let S2 : List (CostedPMF Bool) := (T.sort (· ≤ ·)).map fun c =>
      costMap 0 Bool.not (reciprocalTestCosted (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c))
    let S3 : List (CostedPMF Bool) :=
      (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).reverse.map fun i =>
        finalCheckPMF (childProp i)
    pmfExpQueries (shortCircuitPassPMF (S2 ++ S3)) ≤
      (T.card : ℝ) *
        (10 * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * 200) +
      (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
          (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) * 200 := by
  intro S2 S3
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_nn : (0 : ℝ) ≤ (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) := by rw [zpow_neg]; positivity
  set cS2 : ℝ := 10 * ((D : ℝ) + 1) ^ 2 +
    3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * 200
  have hsc := shortCircuitPassPMF_spec (S2 ++ S3) (stage23_list_finiteCost Φ childProp hchild h𝒪)
  rw [hsc.expQueries]
  have hsum := shortCircuit_append_sum_le S2 S3 pmfExpQueries
    (fun μ => pmfExp_nonneg μ fun _ => Nat.cast_nonneg _)
    (cA := cS2) (by dsimp only [cS2]; positivity)
    (list_prod_pmfProb_nonneg S2) (cB := 200) (by norm_num)
    (fun μ hμ => by
      rcases List.mem_map.mp hμ with ⟨c, hcS, rfl⟩
      exact (stage2Item_spec Φ childProp (h𝒪 c ((Finset.mem_sort (· ≤ ·)).mp hcS))).expQueries_le)
    (stage23_prefix_S3_le S2 S3)
    (fun μ hμ => by
      rcases List.mem_map.mp hμ with ⟨i, _, rfl⟩
      rw [(finalCheckPMF_spec (childProp i) (hchild i).finiteCost).expQueries]
      exact (hchild i).expQueries_le)
  have hS2_len : S2.length = T.card := by simp only [S2, List.length_map, Finset.length_sort]
  have hS3_len : S3.length = (nbrTwoList Φ 𝒟 c₀ T).length := by
    simp only [S3, List.length_map, List.length_reverse, List.length_finRange]
  rw [hS2_len, hS3_len, stage2List_prod_passProb Φ hT childProp h𝒪] at hsum
  exact hsum.trans_eq (by ring)

private lemma proposeStage23_expSteps_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        p D k T.card (childProp i))
    (h𝒪 : ∀ c ∈ T, ProposeStageOracleSpec Φ 𝒟 c₀ T p D k childProp c) :
    let S2 : List (CostedPMF Bool) := (T.sort (· ≤ ·)).map fun c =>
      costMap 0 Bool.not (reciprocalTestCosted (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c))
    let S3 : List (CostedPMF Bool) :=
      (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).reverse.map fun i =>
        finalCheckPMF (childProp i)
    pmfExpSteps (shortCircuitPassPMF (S2 ++ S3)) ≤
      (T.card : ℝ) *
        (25 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) *
            (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
              ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) + 1)) +
      (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
          (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) *
        (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) + 1) := by
  intro S2 S3
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_nn : (0 : ℝ) ≤ (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) := by rw [zpow_neg]; positivity
  set cS3 : ℝ := 1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) + 1
  set cS2 : ℝ := 25 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
    3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * cS3
  have hsc := shortCircuitPassPMF_spec (S2 ++ S3) (stage23_list_finiteCost Φ childProp hchild h𝒪)
  rw [hsc.expSteps]
  have hsum := shortCircuit_append_sum_le S2 S3 pmfExpSteps
    (fun μ => pmfExp_nonneg μ fun _ => Nat.cast_nonneg _)
    (cA := cS2) (by dsimp only [cS2, cS3]; positivity)
    (list_prod_pmfProb_nonneg S2) (cB := cS3) (by dsimp only [cS3]; positivity)
    (fun μ hμ => by
      rcases List.mem_map.mp hμ with ⟨c, hcS, rfl⟩
      exact (stage2Item_spec Φ childProp (h𝒪 c ((Finset.mem_sort (· ≤ ·)).mp hcS))).expSteps_le)
    (stage23_prefix_S3_le S2 S3)
    (fun μ hμ => by
      rcases List.mem_map.mp hμ with ⟨i, _, rfl⟩
      rw [(finalCheckPMF_spec (childProp i) (hchild i).finiteCost).expSteps]
      linarith [(hchild i).expSteps_le])
  have hS2_len : S2.length = T.card := by simp only [S2, List.length_map, Finset.length_sort]
  have hS3_len : S3.length = (nbrTwoList Φ 𝒟 c₀ T).length := by
    simp only [S3, List.length_map, List.length_reverse, List.length_finRange]
  rw [hS2_len, hS3_len, stage2List_prod_passProb Φ hT childProp h𝒪] at hsum
  exact hsum.trans_eq (by ring)

end Stage23Helpers

/-! ### 3. Main Stage 2–3 Specification Theorem -/

section Stage23Main

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]

/-- Exact acceptance law, finite expected cost, and expected query/step bounds for Stages 2 and 3
(`proposeStage23PMF`) of **Algorithm 5** (`Propose`, `alg:samp-propose`, **Lemma 6.3**
`lem:samp-tree-law`, Eq. 39), assuming every recursive child `childRaw i` satisfies
`ProposeLawSpec` under **Condition 1.1** (`cond:sym-counting-LLL`). -/
theorem proposeStage23_spec (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (hk : ∀ d ∈ 𝒟, (Φ.vbl d).card ≤ k)
    (childRaw : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild_raw : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeLawSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        D k (childRaw i)) :
    ProposeStage23Spec Φ 𝒟 c₀ T p D k (proposeStage23PMF Φ 𝒟 c₀ T childRaw) := by
  let childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)) := fun i =>
    addCost 0 1 (childRaw i)
  let S2 : List (CostedPMF Bool) := (T.sort (· ≤ ·)).map fun c =>
    costMap 0 Bool.not (reciprocalTestCosted (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c))
  let S3 : List (CostedPMF Bool) :=
    (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).reverse.map fun i =>
      finalCheckPMF (childProp i)
  have hchild := fun i => proposeStage23_child_spec Φ hLLL hD hT childRaw i (hchild_raw i)
  have h𝒪 := fun c hcT => proposeStage23_oracle_spec Φ hLLL hD hT hk childProp hchild c hcT
  have hsc := shortCircuitPassPMF_spec (S2 ++ S3) (stage23_list_finiteCost Φ childProp hchild h𝒪)
  rw [proposeStage23PMF_eq_costMap Φ 𝒟 c₀ T childRaw]
  let dt := (prepareProposal Φ 𝒟 c₀ T).steps
  have hfc := costMap_hasFiniteCost 0
    (fun failed : Bool => if failed then none else some T) hsc.finiteCost
  refine ⟨fun T' => ?_, addCost_hasFiniteCost 0 dt hfc, ?_, ?_⟩
  · rw [pmfProb_addCost (P := fun x => x = some T')]
    exact proposeStage23_prob_some Φ hLLL hD hT childProp hchild h𝒪 T'
  · rw [(addCost_queries 0 dt hfc.summable_queries).2, Nat.cast_zero, add_zero,
      (costMap_queries 0 _ hsc.finiteCost.summable_queries).2]
    exact proposeStage23_expQueries_le Φ hLLL hD hT childProp hchild h𝒪
  · rw [(addCost_steps 0 dt hfc.summable_steps).2,
      (costMap_steps 0 _ hsc.finiteCost.summable_steps).2, Nat.cast_zero, add_zero]
    have hplan : (dt : ℝ) ≤ 12 * ((D : ℝ) + 1) ^ 2 * T.card := by
      exact_mod_cast prepareProposal_steps_le Φ hLLL.depDeg_le hT
    have hx : 0 ≤ (k : ℝ) * ((D : ℝ) + 1) ^ 2 * T.card := by positivity
    linarith [proposeStage23_expSteps_le Φ hLLL hD hT childProp hchild h𝒪]

end Stage23Main

end Papers.arxiv_2608_08616
