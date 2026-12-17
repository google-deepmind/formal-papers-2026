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

public import Papers.arxiv_2608_08616.BiasedSampling
public import Papers.arxiv_2608_08616.ProposalPlan
public import Papers.arxiv_2608_08616.ReciprocalTestLoop

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3 (Core): Stage 2 Oracle, Child Preparation, and Stage 2–3 Definitions

This module defines the per-vertex Stage 2 acceptance oracle `proposeStage2OraclePMF` and the
Stages 2–3 continuation `proposeStage23PMF` of **Algorithm 5** (`Propose`, `alg:samp-propose`,
**Lemma 6.3** `lem:samp-tree-law`) from Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang,
and Can Zhou, "A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`), together with
the per-child and per-vertex oracle analyses used by `Papers.arxiv_2608_08616.ProposeStage`:

1. **Shared list and short-circuiting cost helpers**: `prod_map_sort`,
   `list_prod_pmfProb_nonneg`, `list_prod_pmfProb_le_one`, `shortCircuit_append_sum_le`, and
   support-sum probability collapse `pmfProb_some_pred_eq_sum`.
2. **Stage 2–3 definitions and named specifications**: `proposeStage2OraclePMF`,
   `proposeStage23PMF`, `ProposeLawSpec`, `ProposeStageChildSpec`, and `ProposeStageOracleSpec`.
3. **Prepared child proposal specification (`proposeStage23_child_spec`)**: lifts a recursive
   child satisfying **Lemma 6.3** (`ProposeLawSpec`) through preparation overhead `addCost`,
   establishing Check 3 (`twoPropCheckPMF`) exact pass probability
   `(1 - r_i) (1 - W_ev) ≥ 1 - 1.2 p` via **Lemma 6.1** (`sum_odd_sub_even_treeWeight`) and
   `sum_treeWeight_bounds` under **Condition 1.1** (`cond:sym-counting-LLL`).
4. **Per-vertex Stage 2 oracle specification (`proposeStage23_oracle_spec`)**: proves the exact
   pass probability `B_c = Pr[𝒪_{T, c} = false]`, the uniform lower bound `exp(-3/10) ≤ B_c`
   enabling **Lemma 6.5** (`lem:samp-reciprocal-test`, **Algorithm 6** `alg:samp-reciprocal-test`),
   and the `(3 / B_c)`-scaled expected query/step bounds.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Shared List and Short-Circuiting Cost Helpers -/

section ShortCircuitHelpers

/-- Product of `f` over a sorted `Finset` equals `∏ x ∈ s, f x`. -/
lemma prod_map_sort {α β : Type*} [LinearOrder α] [CommMonoid β]
    (s : Finset α) (f : α → β) :
    ((s.sort (· ≤ ·)).map f).prod = ∏ x ∈ s, f x := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

/-- Product of pass probabilities along any list of costed Boolean tests is nonnegative. -/
lemma list_prod_pmfProb_nonneg (L : List (CostedPMF Bool)) :
    0 ≤ (L.map (fun μ => pmfProb μ (fun z => z.val = false))).prod :=
  List.prod_nonneg fun _ hx => by
    rcases List.mem_map.mp hx with ⟨μ, _, rfl⟩
    exact pmfProb_nonneg _ _

/-- Product of pass probabilities along any list of costed Boolean tests is at most `1`. -/
lemma list_prod_pmfProb_le_one (L : List (CostedPMF Bool)) :
    (L.map (fun μ => pmfProb μ (fun z => z.val = false))).prod ≤ 1 := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, le_refl]
  | cons μ rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (mul_le_of_le_one_right (pmfProb_nonneg _ _) ih).trans (pmfProb_le_one _ _)

private lemma list_prod_pmfProb_ge_pow (L : List (CostedPMF Bool)) {a : ℝ} (ha : 0 ≤ a)
    (hmem : ∀ μ ∈ L, a ≤ pmfProb μ (fun z => z.val = false)) :
    a ^ L.length ≤ (L.map (fun μ => pmfProb μ (fun z => z.val = false))).prod := by
  induction L with
  | nil => simp only [List.length_nil, pow_zero, List.map_nil, List.prod_nil, le_refl]
  | cons μ rest ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    exact mul_le_mul (hmem μ List.mem_cons_self)
      (ih fun ν hν => hmem ν (List.mem_cons_of_mem _ hν))
      (pow_nonneg ha _) (pmfProb_nonneg _ _)

private lemma card_fin_lt_append_le {α : Type*} (A B : List α) :
    (Finset.univ.filter (fun j : Fin (A ++ B).length => j.1 < A.length)).card ≤ A.length := by
  calc _ ≤ (Finset.range A.length).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h)
    _ = A.length := Finset.card_range _

private lemma card_fin_not_lt_append_le {α : Type*} (A B : List α) :
    (Finset.univ.filter (fun j : Fin (A ++ B).length => ¬j.1 < A.length)).card ≤ B.length := by
  calc _ ≤ (Finset.range B.length).card :=
        Finset.card_le_card_of_injOn (fun j => j.1 - A.length)
          (fun j hj => by
            have hge := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
            have hlt : j.1 < A.length + B.length := by simpa only [List.length_append] using j.2
            dsimp only
            exact Finset.mem_range.mpr (by omega))
          (fun j₁ h₁ j₂ h₂ heq => by
            have hge1 := Nat.le_of_not_lt (Finset.mem_filter.mp h₁).2
            have hge2 := Nat.le_of_not_lt (Finset.mem_filter.mp h₂).2
            dsimp only at heq
            exact Fin.ext (by omega))
    _ = B.length := Finset.card_range _

/-- Prefix-weighted cost bound for a concatenated short-circuiting test list `A ++ B`:
if every test in `A` has nonnegative cost `≤ cA`, every prefix reaching `B` has pass probability
`≤ prefB`, and every test in `B` has nonnegative cost `≤ cB`, then the prefix-weighted sum is at
most `A.length * cA + B.length * (prefB * cB)`. -/
lemma shortCircuit_append_sum_le (A B : List (CostedPMF Bool)) (cost : CostedPMF Bool → ℝ)
    (hcost_nn : ∀ μ, 0 ≤ cost μ)
    {cA prefB cB : ℝ} (hcA : 0 ≤ cA) (hprefB : 0 ≤ prefB) (hcB : 0 ≤ cB)
    (hA : ∀ μ ∈ A, cost μ ≤ cA)
    (hB_pref : ∀ j : Fin (A ++ B).length, A.length ≤ j.1 →
      (((A ++ B).take j.1).map (fun μ => pmfProb μ (fun z => z.val = false))).prod ≤ prefB)
    (hB : ∀ μ ∈ B, cost μ ≤ cB) :
    ∑ j : Fin (A ++ B).length,
        (((A ++ B).take j.1).map (fun μ => pmfProb μ (fun z => z.val = false))).prod *
          cost ((A ++ B)[j.1]'j.2) ≤
      (A.length : ℝ) * cA + (B.length : ℝ) * (prefB * cB) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (A ++ B).length => j.1 < A.length)]
  have hpartA : ∑ j ∈ Finset.univ.filter (fun j : Fin (A ++ B).length => j.1 < A.length),
        (((A ++ B).take j.1).map (fun μ => pmfProb μ (fun z => z.val = false))).prod *
          cost ((A ++ B)[j.1]'j.2) ≤ (A.length : ℝ) * cA := by
    calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (A ++ B).length => j.1 < A.length), cA := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hlt : j.1 < A.length := (Finset.mem_filter.mp hj).2
          have hmem : (A ++ B)[j.1]'j.2 ∈ A := by
            rw [List.getElem_append_left hlt]; exact List.getElem_mem _
          exact (mul_le_of_le_one_left (hcost_nn _) (list_prod_pmfProb_le_one _)).trans (hA _ hmem)
      _ = ((Finset.univ.filter (fun j : Fin (A ++ B).length => j.1 < A.length)).card : ℝ) * cA := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.length : ℝ) * cA :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_fin_lt_append_le A B)) hcA
  have hpartB : ∑ j ∈ Finset.univ.filter (fun j : Fin (A ++ B).length => ¬j.1 < A.length),
        (((A ++ B).take j.1).map (fun μ => pmfProb μ (fun z => z.val = false))).prod *
          cost ((A ++ B)[j.1]'j.2) ≤ (B.length : ℝ) * (prefB * cB) := by
    calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (A ++ B).length => ¬j.1 < A.length),
          (prefB * cB) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hge : A.length ≤ j.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
          have hmem : (A ++ B)[j.1]'j.2 ∈ B := by
            rw [List.getElem_append_right hge]; exact List.getElem_mem _
          exact mul_le_mul (hB_pref j hge) (hB _ hmem) (hcost_nn _) hprefB
      _ = ((Finset.univ.filter (fun j : Fin (A ++ B).length => ¬j.1 < A.length)).card : ℝ) *
            (prefB * cB) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B.length : ℝ) * (prefB * cB) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_fin_not_lt_append_le A B))
            (mul_nonneg hprefB hcB)
  linarith

private lemma pmf_toReal_eq_zero_of_prob_val_eq_zero {α : Type*} {μ : CostedPMF α} {a : α}
    (h0 : pmfProb μ (fun w => w.val = a) = 0) {z : CostedOutcome α} (hz : z.val = a) :
    (μ z).toReal = 0 := by
  classical
  have hle : (μ z).toReal ≤ pmfProb μ (fun w => w.val = a) := by
    rw [pmfProb_eq_pmfExp, pmfExp_def]
    have hs := pmf_indicator_summable μ (fun w => w.val = a)
    have hterm := hs.le_tsum z fun w _ =>
      mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    simpa only [hz, ↓reduceIte, mul_one] using hterm
  linarith [pmf_toReal_nonneg μ z]

/-- If `μ : CostedPMF (Option α)` assigns probability `w S` to `some S` for `S ∈ S₀` and `0` to
`some S` for `S ∉ S₀`, and `Q : Option α → Prop` rejects `none` and agrees with `P` on `some S`,
then `Pr[Q z.val] = ∑ S ∈ S₀.filter P, w S`. -/
lemma pmfProb_some_pred_eq_sum {α : Type*} [DecidableEq α] {μ : CostedPMF (Option α)}
    {S₀ : Finset α} {w : α → ℝ}
    (hlaw : ∀ S : α, pmfProb μ (fun z => z.val = some S) = if S ∈ S₀ then w S else 0)
    (P : α → Prop) [DecidablePred P] (Q : Option α → Prop)
    (hnone : ¬Q none) (hsome : ∀ S, Q (some S) ↔ P S) :
    pmfProb μ (fun z => Q z.val) = ∑ S ∈ S₀.filter P, w S := by
  classical
  have hsum : pmfProb μ (fun z => Q z.val) =
      ∑ S ∈ S₀.filter P, pmfProb μ (fun z => z.val = some S) := by
    simp only [pmfProb_eq_pmfExp, pmfExp_def]
    refine Eq.trans ?_
      (Summable.tsum_finsetSum fun S _ => pmf_indicator_summable μ (fun z => z.val = some S))
    refine tsum_congr fun z => ?_
    cases hopt : z.val with
    | none => simp only [hnone, ↓reduceIte, mul_zero, reduceCtorEq, Finset.sum_const_zero]
    | some S =>
      by_cases hS : S ∈ S₀
      · by_cases hP : P S
        · rw [Finset.sum_eq_single S]
          · simp only [hsome, hP, ↓reduceIte]
          · intro S' _ hne; simp only [Option.some.injEq, hne.symm, ↓reduceIte, mul_zero]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨hS, hP⟩) h
        · rw [Finset.sum_eq_zero]
          · simp only [hsome, hP, ↓reduceIte, mul_zero]
          · intro S' hS'
            have hne : S ≠ S' := fun hEq => hP (hEq ▸ (Finset.mem_filter.mp hS').2)
            simp only [Option.some.injEq, hne, ↓reduceIte, mul_zero]
      · have hp0 : pmfProb μ (fun w => w.val = some S) = 0 := by
          rw [hlaw S]; simp only [hS, ↓reduceIte]
        have hz0 : (μ z).toReal = 0 := pmf_toReal_eq_zero_of_prob_val_eq_zero hp0 hopt
        simp only [hz0, zero_mul, Finset.sum_const_zero]
  rw [hsum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [hlaw S]
  simp only [(Finset.mem_filter.mp hS).1, ↓reduceIte]

end ShortCircuitHelpers

/-! ### 2. Stage 2 Oracle, Stage 2–3 Continuation, and Named Spec Structures -/

section Stage23Defs

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

omit [∀ v, DecidableEq (Q v)] in
/-- Per-vertex Stage 2 acceptance oracle `𝒪_{T, c}` (Section 6.3.1, **Algorithm 5** `Propose`,
`alg:samp-propose`), short-circuiting Check 1 (`halfLocalSatPMF`), Check 2 (`localSatCheckPMF` on
`assignedRejected`), and Check 3 (`twoPropCheckPMF` on `assignedNbrTwo`). -/
@[expose] noncomputable def proposeStage2OraclePMF (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C)
    (T : Finset C)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (c : C) : CostedPMF Bool :=
  let chk1 : List (CostedPMF Bool) := [halfLocalSatPMF Φ c]
  let chk2 : List (CostedPMF Bool) :=
    ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map (localSatCheckPMF Φ)
  let chk3 : List (CostedPMF Bool) :=
    (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i => twoPropCheckPMF (childProp i))
  shortCircuitPassPMF (chk1 ++ chk2 ++ chk3)

omit [∀ v, DecidableEq (Q v)] in
/-- Stages 2 and 3 of **Algorithm 5** (`Propose`, `alg:samp-propose`) for a fixed tentative
$2$-tree `T ∈ 𝔗_{𝒟, c₀}`, parameterized by the recursive child proposal distributions `childRaw`.
-/
@[expose] noncomputable def proposeStage23PMF (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C)
    (T : Finset C)
    (childRaw : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C))) :
    CostedPMF (Option (Finset C)) :=
  let childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)) := fun i =>
    addCost 0 1 (childRaw i)
  let stage2List : List (CostedPMF Bool) := (T.sort (· ≤ ·)).map fun c =>
    costMap 0 Bool.not (reciprocalTestCosted (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c))
  let stage3List : List (CostedPMF Bool) :=
    (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).reverse.map fun i =>
      finalCheckPMF (childProp i)
  addCost 0 (prepareProposal Φ 𝒟 c₀ T).steps <|
    costBind (shortCircuitPassPMF (stage2List ++ stage3List)) fun failed =>
      if failed then costPure none else costPure (some T)

/-- Stages 2 and 3 executed on the prepared lists. Each invocation looks up a persistent
prefix, runs the child, and returns its result. The reciprocal walk can invoke the same
local check repeatedly, with new random choices on every invocation. -/
@[expose] noncomputable def runProposalPlan (Φ : CSPFormula V Q C) (T : Finset C)
    (A : ProposalPlan C) (child : Finset C × C → CostedPMF (Option (Finset C)))
    (redraw : ScopeDraw V Q := drawVars) : CostedPMF (Option (Finset C)) :=
  let call := fun e => addCost 0 1 (child e)
  let stage2 := A.roots.map fun c =>
    let chk1 := [halfLocalSatPMF Φ c redraw]
    let chk2 := ((A.rejected c).sort (· ≤ ·)).map (fun d => localSatCheckPMF Φ d redraw)
    let chk3 := (A.checks c).map fun e => twoPropCheckPMF (call e)
    costMap 0 Bool.not (reciprocalTestCosted (shortCircuitPassPMF (chk1 ++ chk2 ++ chk3)))
  let stage3 := A.finalCalls.map fun e => finalCheckPMF (call e)
  addCost 0 A.steps <| costBind (shortCircuitPassPMF (stage2 ++ stage3)) fun failed =>
    if failed then costPure none else costPure (some T)

omit [Fintype V] [∀ v, DecidableEq (Q v)] in
/-- Exact joint law, including preparation and lookup costs, in the indices of Section 6.3. -/
theorem runProposalPlan_eq (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (child : Finset C × C → CostedPMF (Option (Finset C))) :
    runProposalPlan Φ T (prepareProposal Φ 𝒟 c₀ T) child =
      proposeStage23PMF Φ 𝒟 c₀ T fun i =>
        child (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1), (nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) := by
  have hroots : (prepareProposal Φ 𝒟 c₀ T).roots = T.sort (· ≤ ·) := rfl
  simp only [runProposalPlan, hroots, prepareProposal_rejected Φ hT, prepareProposal_checks,
    prepareProposal_final, proposeStage23PMF, proposeStage2OraclePMF, List.map_map,
    Function.comp_def]

/-- Inductive tree-proposal law and expected query/step budget (**Lemma 6.3**, `lem:samp-tree-law`,
Eq. 39) for a costed proposal distribution `μ` on `(𝒟, c₀)` with parameters `(D, k)`. -/
structure ProposeLawSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (D k : ℕ)
    (μ : CostedPMF (Option (Finset C))) : Prop where
  /-- Exact probability `w_S` of proposing each $2$-tree `S ∈ 𝔗_{𝒟, c₀}`, and `0` otherwise. -/
  prob_some :
    ∀ S : Finset C,
      pmfProb μ (fun s => s.val = some S) =
        if S ∈ Φ.twoTrees 𝒟 c₀ then treeWeight Φ 𝒟 c₀ S else 0
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost μ
  /-- Expected oracle queries bounded by `200`. -/
  expQueries_le : pmfExpQueries μ ≤ 200
  /-- Expected time steps bounded by `1000 * (k + 1) * (D + 1)^2`. -/
  expSteps_le : pmfExpSteps μ ≤ 1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2

/-- Derived event probabilities, Check 3 (`twoPropCheckPMF`) pass-probability identity and lower
bound, and cost bounds for a prepared recursive child proposal `μ` on `(𝒟ᵢ, dᵢ)` with parent
tentative tree size `m = |T|` (Section 6.3.1, **Algorithm 5** `Propose`, **Lemma 6.3**). -/
structure ProposeStageChildSpec (Φ : CSPFormula V Q C) (𝒟ᵢ : Finset C) (dᵢ : C)
    (p : ℝ) (D k m : ℕ) (μ : CostedPMF (Option (Finset C))) : Prop where
  /-- Exact probability of proposing a nonempty even-cardinality $2$-tree `W_ev`. -/
  prob_even :
    pmfProb μ (fun z => isNonemptyEven z.val = true) =
      ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S
  /-- Total nonempty proposal probability bounded by `2.4 * p`. -/
  prob_nonempty_le : pmfProb μ (fun z => z.val ≠ none) ≤ 2.4 * p
  /-- Exact pass probability `(1 - r_i) * (1 - W_ev)` of Check 3 (`twoPropCheckPMF μ`). -/
  twoPropCheck_passProb :
    pmfProb (twoPropCheckPMF μ) (fun z => z.val = false) =
      (1 - Φ.marginalViolProb 𝒟ᵢ dᵢ) *
        (1 - ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S)
  /-- Uniform lower bound `1 - 1.2 * p ≤ (1 - r_i) * (1 - W_ev)`. -/
  passProb_ge :
    1 - 1.2 * p ≤
      (1 - Φ.marginalViolProb 𝒟ᵢ dᵢ) *
        (1 - ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S)
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost μ
  /-- Expected oracle queries bounded by `200`. -/
  expQueries_le : pmfExpQueries μ ≤ 200
  /-- Expected time steps bounded by `1000 * (k + 1) * (D + 1)^2 + (D + 1)^2 * m`. -/
  expSteps_le :
    pmfExpSteps μ ≤ 1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + ((D : ℝ) + 1) ^ 2 * (m : ℝ)

/-- Exact pass probability `B_c`, uniform lower bound `exp(-3/10) ≤ B_c`, finite cost, and
`(3 / B_c)`-scaled expected query/step bounds for the per-vertex Stage 2 oracle
`proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c` (Section 6.3.1, **Algorithm 5** `Propose`,
**Lemma 6.3** `lem:samp-tree-law`). -/
structure ProposeStageOracleSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (T : Finset C)
    (p : ℝ) (D k : ℕ)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (c : C) : Prop where
  /-- Exact pass probability `B_c = Pr[𝒪_{T, c} = false]`. -/
  passProb :
    pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false) =
      (1 + Φ.violProb c)⁻¹ *
      (∏ b ∈ assignedRejected Φ 𝒟 c₀ T c, (1 - Φ.violProb b) / (1 + Φ.violProb b)) *
      (∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset,
        (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
        (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
          treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S))
  /-- Uniform lower bound `exp(-3/10) ≤ B_c` enabling **Lemma 6.5** (`ReciprocalTest`). -/
  passProb_ge :
    Real.exp (-(3 / 10 : ℝ)) ≤
      pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false)
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c)
  /-- Scaled expected oracle queries `(3 / B_c) * E[queries(𝒪_{T, c})]`. -/
  scaledQueries_le :
    (3 / pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false)) *
        pmfExpQueries (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) ≤
      10 * ((D : ℝ) + 1) ^ 2 +
        3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * 200
  /-- Scaled expected time steps `(3 / B_c) * E[steps(𝒪_{T, c})] + 10`. -/
  scaledSteps_le :
    (3 / pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false)) *
        pmfExpSteps (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) + 10 ≤
      25 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
        3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) *
          (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) + 1)

end Stage23Defs

/-! ### 3. Prepared Child Proposal Specification (Section 6.3.1) -/

section ChildSpec

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]

private lemma one_sub_marginal_mul_one_sub_even_ge (Φ : CSPFormula V Q C) {𝒟ᵢ : Finset C} {dᵢ : C}
    {p : ℝ} {D : ℕ} (hLLL_i : Φ.SatisfiesCountingLLL 𝒟ᵢ p D) (hD : 1 ≤ D) (hdᵢ : dᵢ ∈ 𝒟ᵢ) :
    1 - 1.2 * p ≤
      (1 - Φ.marginalViolProb 𝒟ᵢ dᵢ) *
        (1 - ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S) := by
  have hpos : ∀ ℰ ⊆ 𝒟ᵢ, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL_i.mono hℰ)
  have hwb := sum_treeWeight_bounds Φ hLLL_i hD (c₀ := dᵢ)
  have hbal := sum_odd_sub_even_treeWeight Φ hdᵢ hpos
  have hWev0 : 0 ≤ ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card),
      treeWeight Φ 𝒟ᵢ dᵢ S :=
    Finset.sum_nonneg fun S hS =>
      (treeWeight_le_pow Φ hLLL_i hD (Finset.mem_filter.mp hS).1).1
  have hr0 : 0 ≤ Φ.marginalViolProb 𝒟ᵢ dᵢ := (Φ.marginalViolProb_bounds hLLL_i hdᵢ).1
  have hmul0 : 0 ≤ (∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card),
      treeWeight Φ 𝒟ᵢ dᵢ S) * Φ.marginalViolProb 𝒟ᵢ dᵢ := mul_nonneg hWev0 hr0
  have hid : (1 - Φ.marginalViolProb 𝒟ᵢ dᵢ) *
      (1 - ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S) =
      1 - (∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Odd S.card), treeWeight Φ 𝒟ᵢ dᵢ S) +
        (∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S) *
          Φ.marginalViolProb 𝒟ᵢ dᵢ := by
    linarith [hbal]
  linarith [hwb.odd_le]

/-- Lifts a recursive child proposal `childRaw i` satisfying `ProposeLawSpec` through the
lookup of the prepared prefix to `ProposeStageChildSpec`
(Section 6.3.1, **Algorithm 5** `Propose`, **Lemma 6.3**). -/
theorem proposeStage23_child_spec (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (childRaw : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (i : Fin (nbrTwoList Φ 𝒟 c₀ T).length)
    (hchild_i : ProposeLawSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
      ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) D k (childRaw i)) :
    ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
      p D k T.card (addCost 0 1 (childRaw i)) := by
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  set prepSteps : ℕ := 1
  set μ := addCost 0 prepSteps (childRaw i)
  set 𝒟ᵢ := nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)
  set dᵢ := (nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2
  have h𝒟ᵢ_sub : 𝒟ᵢ ⊆ 𝒟 :=
    (nbrTwoPrefix_subset Φ hc₀T hT_sub (i.1 + 1)).trans (Finset.erase_subset _ _)
  have hdᵢ_mem : dᵢ ∈ 𝒟ᵢ := nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i
  have hLLL_i : Φ.SatisfiesCountingLLL 𝒟ᵢ p D := hLLL.mono h𝒟ᵢ_sub
  have hwb := sum_treeWeight_bounds Φ hLLL_i hD (c₀ := dᵢ)
  have hbal := sum_odd_sub_even_treeWeight Φ hdᵢ_mem
    (fun ℰ hℰ => Φ.partitionFun_pos_of_countingLLL (hLLL_i.mono hℰ))
  have hWev : pmfProb μ (fun z => isNonemptyEven z.val = true) =
      ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S := by
    rw [pmfProb_addCost (P := fun o => isNonemptyEven o = true)]
    exact pmfProb_some_pred_eq_sum hchild_i.prob_some (fun S => Even S.card)
      (fun o => isNonemptyEven o = true) (by simp only [isNonemptyEven, Bool.false_eq_true,
        not_false_eq_true]) (fun S => by simp only [isNonemptyEven, decide_eq_true_eq])
  have hWne : pmfProb μ (fun z => z.val ≠ none) =
      ∑ S ∈ Φ.twoTrees 𝒟ᵢ dᵢ, treeWeight Φ 𝒟ᵢ dᵢ S := by
    rw [pmfProb_addCost (P := fun o => o ≠ none)]
    simpa only [Finset.filter_true] using
      pmfProb_some_pred_eq_sum hchild_i.prob_some (fun _ => True) (fun o => o ≠ none)
        (by simp only [ne_eq, not_true_eq_false, not_false_eq_true])
        (fun _ => by simp only [ne_eq, reduceCtorEq, not_false_eq_true])
  have hWodd : pmfProb μ (fun z => z.val ≠ none) -
      pmfProb μ (fun z => isNonemptyEven z.val = true) =
      ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Odd S.card), treeWeight Φ 𝒟ᵢ dᵢ S := by
    rw [hWne, hWev]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Φ.twoTrees 𝒟ᵢ dᵢ)
      (fun S => Even S.card) (f := treeWeight Φ 𝒟ᵢ dᵢ)).symm
    have hodd_f : (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => ¬Even S.card) =
        (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Odd S.card) := by
      ext S; simp only [Finset.mem_filter, Nat.not_even_iff_odd]
    rw [hodd_f] at hpart
    linarith
  have hfin : HasFiniteCost μ := addCost_hasFiniteCost 0 prepSteps hchild_i.finiteCost
  have h2p := twoPropCheckPMF_spec μ hfin
  have hq := (addCost_queries 0 prepSteps hchild_i.finiteCost.summable_queries).2
  have ht := (addCost_steps 0 prepSteps hchild_i.finiteCost.summable_steps).2
  refine ⟨hWev, hWne.le.trans hwb.total_le, ?_,
    one_sub_marginal_mul_one_sub_even_ge Φ hLLL_i hD hdᵢ_mem, hfin, ?_, ?_⟩
  · have hp := h2p.passProb
    dsimp only at hp
    rw [hp, hWodd, hWev, hbal]
  · rw [hq, Nat.cast_zero, add_zero]; exact hchild_i.expQueries_le
  · rw [ht]
    have hprep : (prepSteps : ℝ) ≤ ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) := by
      have hcard : 1 ≤ T.card := Finset.card_pos.mpr ⟨_, hc₀T⟩
      exact_mod_cast hcard.trans (Nat.le_mul_of_pos_left _ (show 0 < (D + 1) ^ 2 by positivity))
    linarith [hchild_i.expSteps_le]

end ChildSpec

/-! ### 4. Stage 2 Per-Vertex Oracle Pass Probability and Cost Bounds (Section 6.3.1) -/

section OracleSpec

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

omit [∀ v, DecidableEq (Q v)] [Fintype V] in
private lemma proposeStage2Oracle_list_finiteCost [Finite V] (Φ : CSPFormula V Q C)
    (𝒟 : Finset C) (c₀ : C)
    (T : Finset C)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hfin_child : ∀ i, HasFiniteCost (childProp i)) (c : C) :
    let L1 : List (CostedPMF Bool) := [halfLocalSatPMF Φ c]
    let L2 : List (CostedPMF Bool) :=
      ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map (localSatCheckPMF Φ)
    let L3 : List (CostedPMF Bool) :=
      (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i => twoPropCheckPMF (childProp i))
    ∀ μ ∈ L1 ++ L2 ++ L3, HasFiniteCost μ := by
  let := Fintype.ofFinite V
  intro L1 L2 L3 μ hμ
  rcases List.mem_append.mp hμ with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · rw [List.mem_singleton.mp h1]
      exact (halfLocalSatPMF_spec Φ c).finiteCost
    · rcases List.mem_map.mp h2 with ⟨b, _, rfl⟩
      exact (localSatCheckPMF_spec Φ b).finiteCost
  · rcases List.mem_map.mp h3 with ⟨i, _, rfl⟩
    exact (twoPropCheckPMF_spec (childProp i) (hfin_child i)).finiteCost

private lemma proposeStage2Oracle_passProb_eq (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ}
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        p D k T.card (childProp i))
    (c : C) :
    pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false) =
      (1 + Φ.violProb c)⁻¹ *
      (∏ b ∈ assignedRejected Φ 𝒟 c₀ T c, (1 - Φ.violProb b) / (1 + Φ.violProb b)) *
      (∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset,
        (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
        (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
          treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)) := by
  have hsc := shortCircuitPassPMF_spec _
    (proposeStage2Oracle_list_finiteCost Φ 𝒟 c₀ T childProp (fun i => (hchild i).finiteCost) c)
  rw [proposeStage2OraclePMF, hsc.passProb, List.map_append, List.map_append, List.prod_append,
    List.prod_append]
  congr 1
  · congr 1
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        (halfLocalSatPMF_spec Φ c).passProb]
    · simp only [List.map_map]
      have hm : ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map
          ((fun μ => pmfProb μ (fun z => z.val = false)) ∘ localSatCheckPMF Φ) =
          ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map
            (fun b => (1 - Φ.violProb b) / (1 + Φ.violProb b)) :=
        List.map_congr_left fun b _ => (localSatCheckPMF_spec Φ b).passProb
      rw [hm]
      exact prod_map_sort _ _
  · simp only [List.map_map]
    have hm : (assignedNbrTwo Φ 𝒟 c₀ T c).map
        ((fun μ => pmfProb μ (fun z => z.val = false)) ∘ fun i => twoPropCheckPMF (childProp i)) =
        (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i =>
          ((1 : ℝ) - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
          ((1 : ℝ) - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)) :=
      List.map_congr_left fun i _ => (hchild i).twoPropCheck_passProb
    have hnd : (assignedNbrTwo Φ 𝒟 c₀ T c).Nodup :=
      (List.nodup_reverse.mpr (List.nodup_finRange _)).filter _
    rw [hm]
    exact (List.prod_toFinset _ hnd).symm

omit [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] in
private lemma neg_log_assignedRejected_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) (c : C) :
    -∑ b ∈ assignedRejected Φ 𝒟 c₀ T c,
        Real.log ((1 - Φ.violProb b) / (1 + Φ.violProb b)) ≤
      (D : ℝ) ^ 2 * (2.023 * p) := by
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hR_sub : assignedRejected Φ 𝒟 c₀ T c ⊆ 𝒟 :=
    (Finset.filter_subset _ _).trans (canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T).rejected_sub
  rw [← Finset.sum_neg_distrib]
  calc ∑ b ∈ assignedRejected Φ 𝒟 c₀ T c,
        -Real.log ((1 - Φ.violProb b) / (1 + Φ.violProb b))
      ≤ ∑ _b ∈ assignedRejected Φ 𝒟 c₀ T c, (2.023 * p) := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hpb := hLLL.violProb_le b (hR_sub hb)
        have hpb0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
        rw [Real.log_div (ne_of_gt (by linarith [hp_lt])) (ne_of_gt (by linarith))]
        have ha := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + Φ.violProb b)
        have hnl := neg_log_one_sub_le_add_sq hpb0 (by linarith [hp_lt])
        have hsq : Φ.violProb b ^ 2 ≤ 0.023 * p := by
          rw [sq]
          have hmul := mul_le_mul hpb (hpb.trans hp_lt.le) hpb0 hp0
          linarith
        linarith
    _ = ((assignedRejected Φ 𝒟 c₀ T c).card : ℝ) * (2.023 * p) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D : ℝ) ^ 2 * (2.023 * p) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_assignedRejected_le Φ hLLL.depDeg_le hT c) (by linarith)

omit [∀ v, Nonempty (Q v)] in
private lemma neg_log_assignedNbrTwo_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        p D k T.card (childProp i))
    (c : C) :
    -∑ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset,
        Real.log ((1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
          (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)) ≤
      ((D : ℝ) + 1) ^ 2 * (1.236 * p) := by
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  rw [← Finset.sum_neg_distrib]
  calc ∑ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset, _
      ≤ ∑ _i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset, (1.236 * p) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle := Real.log_le_log h1m12p (hchild i).passProb_ge
        have hnl := neg_log_one_sub_le_add_sq (u := 1.2 * p) (by linarith) (by linarith)
        have hsq : (1.2 * p) ^ 2 ≤ 0.036 * p := by
          rw [sq]
          have hmul := mul_le_mul (le_refl (1.2 * p))
            (by linarith : 1.2 * p ≤ 0.03) (by linarith) (by linarith)
          linarith
        linarith
    _ = ((assignedNbrTwo Φ 𝒟 c₀ T c).toFinset.card : ℝ) * (1.236 * p) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((D : ℝ) + 1) ^ 2 * (1.236 * p) := by
        have hcard_le : ((assignedNbrTwo Φ 𝒟 c₀ T c).toFinset.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
          have hnd : (assignedNbrTwo Φ 𝒟 c₀ T c).Nodup :=
            (List.nodup_reverse.mpr (List.nodup_finRange _)).filter _
          rw [List.toFinset_card_of_nodup hnd]
          have hcast : ((assignedNbrTwo Φ 𝒟 c₀ T c).length : ℝ) ≤ (((D + 1) ^ 2 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (length_assignedNbrTwo_le Φ hLLL.depDeg_le (T := T) (c₀ := c₀) c)
          push_cast at hcast
          exact hcast
        exact mul_le_mul_of_nonneg_right hcard_le (by linarith)

private lemma proposeStage23_oracle_prob (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        p D k T.card (childProp i))
    (c : C) (hcT : c ∈ T) :
    pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false) =
      (1 + Φ.violProb c)⁻¹ *
      (∏ b ∈ assignedRejected Φ 𝒟 c₀ T c, (1 - Φ.violProb b) / (1 + Φ.violProb b)) *
      (∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset,
        (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
        (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
          treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)) ∧
    Real.exp (-(3 / 10 : ℝ)) ≤
      pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false) := by
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨hpΓ, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2 with hΓ_def
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hBc_eq := proposeStage2Oracle_passProb_eq Φ childProp hchild c
  have hR_sub : assignedRejected Φ 𝒟 c₀ T c ⊆ 𝒟 :=
    (Finset.filter_subset _ _).trans (canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T).rejected_sub
  have hpc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  have hfacR_pos : ∀ b ∈ assignedRejected Φ 𝒟 c₀ T c,
      0 < (1 - Φ.violProb b) / (1 + Φ.violProb b) := fun b hb =>
    div_pos (by linarith [hLLL.violProb_le b (hR_sub hb), hp_lt])
      (by linarith [show 0 ≤ Φ.violProb b from uniformProb_nonneg _])
  have hprodR_pos := Finset.prod_pos hfacR_pos
  have hprodD_pos : 0 < ∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset,
      (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
      (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
        treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S) :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le h1m12p (hchild i).passProb_ge
  have hBc_pos : 0 < pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c)
      (fun z => z.val = false) := by
    rw [hBc_eq]
    exact mul_pos (mul_pos (inv_pos.mpr (by linarith)) hprodR_pos) hprodD_pos
  refine ⟨hBc_eq, ?_⟩
  rw [← Real.exp_log hBc_pos]
  refine Real.exp_le_exp.mpr ?_
  suffices hneg : -Real.log (pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c)
      (fun z => z.val = false)) ≤ 3 / 10 by linarith
  rw [hBc_eq,
    Real.log_mul (mul_ne_zero (by positivity) (ne_of_gt hprodR_pos)) (ne_of_gt hprodD_pos),
    Real.log_mul (by positivity) (ne_of_gt hprodR_pos), Real.log_inv,
    Real.log_prod (fun b hb => ne_of_gt (hfacR_pos b hb)),
    Real.log_prod (fun i _ => ne_of_gt (lt_of_lt_of_le h1m12p (hchild i).passProb_ge))]
  have h1 : Real.log (1 + Φ.violProb c) ≤ p := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + Φ.violProb c)
    linarith [hLLL.violProb_le c (hT_sub hcT)]
  have h2 := neg_log_assignedRejected_le Φ hLLL hD hT c
  have h3 := neg_log_assignedNbrTwo_le Φ hLLL hD childProp hchild c
  rw [← hΓ_def] at h3
  have hcomb : p + (D : ℝ) ^ 2 * (2.023 * p) ≤ Γ * (2.023 * p) := by
    have hcoef : 1 + 2.023 * (D : ℝ) ^ 2 ≤ 2.023 * Γ := by
      have hΓsq : Γ = (D : ℝ) ^ 2 + 2 * (D : ℝ) + 1 := by rw [hΓ_def]; ring
      linarith [hD_ge]
    linarith [mul_le_mul_of_nonneg_right hcoef hp0]
  have htot : Γ * (2.023 * p) + Γ * (1.236 * p) = 3.259 * (p * Γ) := by ring
  linarith [hpΓ, h1, h2, h3, hcomb, htot]

private lemma proposeStage2Oracle_prefix_L3_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        p D k T.card (childProp i))
    (c : C) :
    let L12 : List (CostedPMF Bool) := [halfLocalSatPMF Φ c] ++
      ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map (localSatCheckPMF Φ)
    let L3 : List (CostedPMF Bool) :=
      (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i => twoPropCheckPMF (childProp i))
    ∀ j : Fin (L12 ++ L3).length, L12.length ≤ j.1 →
      (((L12 ++ L3).take j.1).map (fun μ => pmfProb μ (fun z => z.val = false))).prod ≤
        pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false) *
          (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) := by
  intro L12 L3 j hj
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_eq : (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) = ((1 - 1.2 * p) ^ ((D + 1) ^ 2))⁻¹ := by
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have hsc := shortCircuitPassPMF_spec (L12 ++ L3)
    (proposeStage2Oracle_list_finiteCost Φ 𝒟 c₀ T childProp (fun i => (hchild i).finiteCost) c)
  have hfull : pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false) =
      (((L12 ++ L3).take j.1).map (fun μ => pmfProb μ (fun z => z.val = false))).prod *
      (((L12 ++ L3).drop j.1).map (fun μ => pmfProb μ (fun z => z.val = false))).prod := by
    rw [proposeStage2OraclePMF, hsc.passProb, ← List.prod_append, ← List.map_append,
      List.take_append_drop]
  have hdrop_eq : (L12 ++ L3).drop j.1 = L3.drop (j.1 - L12.length) := by
    rw [List.drop_append, List.drop_eq_nil_of_le hj, List.nil_append]
  have hlen_le : (L3.drop (j.1 - L12.length)).length ≤ (D + 1) ^ 2 := by
    calc (L3.drop (j.1 - L12.length)).length ≤ L3.length := by
          rw [List.length_drop]; exact Nat.sub_le _ _
      _ = (assignedNbrTwo Φ 𝒟 c₀ T c).length := List.length_map _
      _ ≤ (D + 1) ^ 2 := length_assignedNbrTwo_le Φ hLLL.depDeg_le c
  have hdrop_ge : (1 - 1.2 * p) ^ ((D + 1) ^ 2) ≤
      (((L12 ++ L3).drop j.1).map (fun μ => pmfProb μ (fun z => z.val = false))).prod := by
    rw [hdrop_eq]
    refine (pow_le_pow_of_le_one h1m12p.le (by linarith) hlen_le).trans
      (list_prod_pmfProb_ge_pow _ h1m12p.le fun μ hμ => ?_)
    rcases List.mem_map.mp (List.mem_of_mem_drop hμ) with ⟨i, _, rfl⟩
    rw [(hchild i).twoPropCheck_passProb]
    exact (hchild i).passProb_ge
  rw [hH_eq, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1m12p _), hfull]
  exact mul_le_mul_of_nonneg_left hdrop_ge (list_prod_pmfProb_nonneg _)

private lemma proposeStage2Oracle_scaledQueries_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        p D k T.card (childProp i))
    (c : C) (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤
      pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false)) :
    (3 / pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false)) *
        pmfExpQueries (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) ≤
      10 * ((D : ℝ) + 1) ^ 2 +
        3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * 200 := by
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  set B_c := pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false)
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by dsimp only [H]; rw [zpow_neg]; positivity
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hBc_pos : 0 < B_c := lt_of_lt_of_le (Real.exp_pos _) hBlo
  have hBc_gt : (7 / 10 : ℝ) < B_c :=
    lt_of_lt_of_le (by linarith [Real.add_one_lt_exp (by norm_num : -(3 / 10 : ℝ) ≠ 0)]) hBlo
  let L12 : List (CostedPMF Bool) := [halfLocalSatPMF Φ c] ++
    ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map (localSatCheckPMF Φ)
  let L3 : List (CostedPMF Bool) :=
    (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i => twoPropCheckPMF (childProp i))
  have hsc := shortCircuitPassPMF_spec (L12 ++ L3)
    (proposeStage2Oracle_list_finiteCost Φ 𝒟 c₀ T childProp (fun i => (hchild i).finiteCost) c)
  have hL12_len : (L12.length : ℝ) ≤ 1 + (D : ℝ) ^ 2 := by
    simp only [L12, List.length_append, List.length_cons, List.length_nil, List.length_map,
      Finset.length_sort, Nat.cast_add, Nat.cast_one, zero_add]
    linarith [show ((assignedRejected Φ 𝒟 c₀ T c).card : ℝ) ≤ (D : ℝ) ^ 2 by
      exact_mod_cast card_assignedRejected_le Φ hLLL.depDeg_le hT c]
  have hL3_len : (L3.length : ℝ) ≤ Γ := by
    simp only [L3, List.length_map]
    have hcast : ((assignedNbrTwo Φ 𝒟 c₀ T c).length : ℝ) ≤ (((D + 1) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (length_assignedNbrTwo_le Φ hLLL.depDeg_le c)
    push_cast at hcast; exact hcast
  have hsum_le : pmfExpQueries (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) ≤
      (1 + (D : ℝ) ^ 2) * 2 + Γ * (B_c * H * ((1 + 2.4 * p) * 200)) := by
    rw [proposeStage2OraclePMF, hsc.expQueries]
    refine (shortCircuit_append_sum_le L12 L3 pmfExpQueries
      (fun μ => pmfExp_nonneg μ fun _ => Nat.cast_nonneg _) (by norm_num)
      (mul_nonneg hBc_pos.le hH_pos.le) (by positivity) ?_
      (proposeStage2Oracle_prefix_L3_le Φ hLLL hD childProp hchild c) ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_right hL12_len (by norm_num))
        (mul_le_mul_of_nonneg_right hL3_len (by positivity)))
    · intro μ hμ
      rcases List.mem_append.mp hμ with h1 | h2
      · rw [List.mem_singleton.mp h1]; linarith [(halfLocalSatPMF_spec Φ c).expQueries_le]
      · rcases List.mem_map.mp h2 with ⟨b, _, rfl⟩
        exact (localSatCheckPMF_spec Φ b).expQueries_le
    · intro μ hμ
      rcases List.mem_map.mp hμ with ⟨i, _, rfl⟩
      rw [(twoPropCheckPMF_spec (childProp i) (hchild i).finiteCost).expQueries]
      exact mul_le_mul (by linarith [(hchild i).prob_nonempty_le]) (hchild i).expQueries_le
        (pmfExp_nonneg _ fun _ => Nat.cast_nonneg _) (by linarith)
  have h1 : (3 / B_c) * ((1 + (D : ℝ) ^ 2) * 2) ≤ 10 * Γ := by
    have h3B : 3 / B_c ≤ 30 / 7 := by rw [div_le_iff₀ hBc_pos]; linarith
    have h2D2 : (1 + (D : ℝ) ^ 2) * 2 ≤ 2 * Γ := by dsimp only [Γ]; nlinarith
    linarith [mul_le_mul h3B h2D2 (by positivity) (by norm_num)]
  have h2 : (3 / B_c) * (Γ * (B_c * H * ((1 + 2.4 * p) * 200))) =
      3 * Γ * H * (1 + 2.4 * p) * 200 := by field_simp [ne_of_gt hBc_pos]
  have h3Bc0 : (0 : ℝ) ≤ 3 / B_c := div_nonneg (by norm_num) hBc_pos.le
  linarith [mul_le_mul_of_nonneg_left hsum_le h3Bc0]

private lemma proposeStage2Oracle_scaledSteps_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (hk : ∀ d ∈ 𝒟, (Φ.vbl d).card ≤ k)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        p D k T.card (childProp i))
    (c : C) (hcT : c ∈ T) (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤
      pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false)) :
    (3 / pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false)) *
        pmfExpSteps (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) + 10 ≤
      25 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
        3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) *
          (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) + 1) := by
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  set T_bound : ℝ := 1000 * ((k : ℝ) + 1) * Γ
  set B_c := pmfProb (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) (fun z => z.val = false)
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by dsimp only [H]; rw [zpow_neg]; positivity
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hΓ_ge : (4 : ℝ) ≤ Γ := by dsimp only [Γ]; nlinarith
  have hBc_pos : 0 < B_c := lt_of_lt_of_le (Real.exp_pos _) hBlo
  have hBc_gt : (7 / 10 : ℝ) < B_c :=
    lt_of_lt_of_le (by linarith [Real.add_one_lt_exp (by norm_num : -(3 / 10 : ℝ) ≠ 0)]) hBlo
  let L12 : List (CostedPMF Bool) := [halfLocalSatPMF Φ c] ++
    ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map (localSatCheckPMF Φ)
  let L3 : List (CostedPMF Bool) :=
    (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i => twoPropCheckPMF (childProp i))
  have hsc := shortCircuitPassPMF_spec (L12 ++ L3)
    (proposeStage2Oracle_list_finiteCost Φ 𝒟 c₀ T childProp (fun i => (hchild i).finiteCost) c)
  have hL12_len : (L12.length : ℝ) ≤ 1 + (D : ℝ) ^ 2 := by
    simp only [L12, List.length_append, List.length_cons, List.length_nil, List.length_map,
      Finset.length_sort, Nat.cast_add, Nat.cast_one, zero_add]
    linarith [show ((assignedRejected Φ 𝒟 c₀ T c).card : ℝ) ≤ (D : ℝ) ^ 2 by
      exact_mod_cast card_assignedRejected_le Φ hLLL.depDeg_le hT c]
  have hL3_len : (L3.length : ℝ) ≤ Γ := by
    simp only [L3, List.length_map]
    have hcast : ((assignedNbrTwo Φ 𝒟 c₀ T c).length : ℝ) ≤ (((D + 1) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (length_assignedNbrTwo_le Φ hLLL.depDeg_le c)
    push_cast at hcast; exact hcast
  have hsum_le : pmfExpSteps (proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c) ≤
      (1 + (D : ℝ) ^ 2) * (4 * ((k : ℝ) + 1)) +
        Γ * (B_c * H * ((1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1))) := by
    rw [proposeStage2OraclePMF, hsc.expSteps]
    refine (shortCircuit_append_sum_le L12 L3 pmfExpSteps
      (fun μ => pmfExp_nonneg μ fun _ => Nat.cast_nonneg _) (by positivity)
      (mul_nonneg hBc_pos.le hH_pos.le) (by positivity) ?_
      (proposeStage2Oracle_prefix_L3_le Φ hLLL hD childProp hchild c) ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_right hL12_len (by positivity))
        (mul_le_mul_of_nonneg_right hL3_len (by positivity)))
    · intro μ hμ
      obtain ⟨hsub, hc₀T, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
      rcases List.mem_append.mp hμ with h1 | h2
      · rw [List.mem_singleton.mp h1]
        have hw : ((Φ.vbl c).card : ℝ) ≤ k := by exact_mod_cast hk c (hsub hcT)
        linarith [(halfLocalSatPMF_spec Φ c).expSteps_le, Nat.cast_nonneg (α := ℝ) k]
      · rcases List.mem_map.mp h2 with ⟨b, hb, rfl⟩
        have hR : assignedRejected Φ 𝒟 c₀ T c ⊆ 𝒟 :=
          (Finset.filter_subset _ _).trans (canonicalTreeState_spec Φ (hsub hc₀T) hc₀T).rejected_sub
        have hw : ((Φ.vbl b).card : ℝ) ≤ k := by
          exact_mod_cast hk b (hR ((Finset.mem_sort (· ≤ ·)).mp hb))
        linarith [(localSatCheckPMF_spec Φ b).expSteps_le]
    · intro μ hμ
      rcases List.mem_map.mp hμ with ⟨i, _, rfl⟩
      rw [(twoPropCheckPMF_spec (childProp i) (hchild i).finiteCost).expSteps]
      have hmul := mul_le_mul
        (by linarith [(hchild i).prob_nonempty_le] :
          1 + pmfProb (childProp i) (fun z => z.val ≠ none) ≤ 1 + 2.4 * p)
        (hchild i).expSteps_le (pmfExp_nonneg _ fun _ => Nat.cast_nonneg _) (by linarith)
      linarith [(hchild i).prob_nonempty_le, pmfProb_le_one (childProp i) (fun z => z.val ≠ none)]
  have h1 : (3 / B_c) * ((1 + (D : ℝ) ^ 2) * (4 * ((k : ℝ) + 1))) + 10 ≤
      25 * ((k : ℝ) + 1) * Γ := by
    have h3B : 3 / B_c ≤ 30 / 7 := by rw [div_le_iff₀ hBc_pos]; linarith
    have h4D2 := mul_le_mul_of_nonneg_right
      (show (1 + (D : ℝ) ^ 2) ≤ Γ by dsimp only [Γ]; nlinarith)
      (by positivity : 0 ≤ 4 * ((k : ℝ) + 1))
    have hkg : 0 ≤ (k : ℝ) * Γ := by positivity
    linarith [mul_le_mul h3B h4D2 (by positivity) (by norm_num)]
  have h2 : (3 / B_c) * (Γ * (B_c * H * ((1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1)))) =
      3 * Γ * H * (1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1) := by
    field_simp [ne_of_gt hBc_pos]
  have h3Bc0 : (0 : ℝ) ≤ 3 / B_c := div_nonneg (by norm_num) hBc_pos.le
  linarith [mul_le_mul_of_nonneg_left hsum_le h3Bc0]

/-- Exact pass probability, uniform lower bound `exp(-3/10)`, finite cost, and `(3 / B_c)`-scaled
expected query/step bounds for `proposeStage2OraclePMF Φ 𝒟 c₀ T childProp c` (Section 6.3.1,
**Algorithm 5** `Propose`, **Lemma 6.3** `lem:samp-tree-law`). -/
theorem proposeStage23_oracle_spec (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (hk : ∀ d ∈ 𝒟, (Φ.vbl d).card ≤ k)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      ProposeStageChildSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        p D k T.card (childProp i))
    (c : C) (hcT : c ∈ T) :
    ProposeStageOracleSpec Φ 𝒟 c₀ T p D k childProp c := by
  obtain ⟨hBc_eq, hBlo⟩ := proposeStage23_oracle_prob Φ hLLL hD hT childProp hchild c hcT
  have hsc := shortCircuitPassPMF_spec _
    (proposeStage2Oracle_list_finiteCost Φ 𝒟 c₀ T childProp (fun i => (hchild i).finiteCost) c)
  exact
    { passProb := hBc_eq
      passProb_ge := hBlo
      finiteCost := hsc.finiteCost
      scaledQueries_le := proposeStage2Oracle_scaledQueries_le Φ hLLL hD hT childProp hchild c hBlo
      scaledSteps_le := proposeStage2Oracle_scaledSteps_le Φ hLLL hD hT hk
        childProp hchild c hcT hBlo }

end OracleSpec

end Papers.arxiv_2608_08616
