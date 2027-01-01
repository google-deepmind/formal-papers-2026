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

public import Papers.arxiv_2608_08616.BiasedSamplingCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3: Biased Local Sampling and Acceptance-Check Subroutines

This module re-exports `Papers.arxiv_2608_08616.BiasedSamplingCore` (local redraw weights
`localExpWeight`, biased product law `biasedLocalPMF`, Stage 1 `initialPropPMF` and its exact law
`initialPropPMF_prob_some`, and tentative $2$-tree size moments **Eq. 40 & Eq. 41**
`BiasedTreeSizeMoments` / `biased_selectedTreeSize_moments`) and formalizes the acceptance-check
subroutines of **Algorithm 5** (`Propose`, `alg:samp-propose`, **Lemma 6.3** `lem:samp-tree-law`)
from Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Proposal parity checks**: `isNonemptyEven`, Check 3 of `𝒪_{T, c}` (`twoPropCheckPMF`), and
   the Line 9 final parity check (`finalCheckPMF`).
2. **Local satisfaction checks** (Section 6.3.1): Check 2 (`localSatCheckPMF`,
   `LocalSatCheckSpec`, `localSatCheckPMF_spec`) and Check 1 (`halfLocalSatPMF` using
   `uniformPMF Bool`, `HalfLocalSatSpec`, `halfLocalSatPMF_spec`).
3. **Proposal check specifications**: `FinalCheckSpec` / `finalCheckPMF_spec` and
   `TwoPropCheckSpec` / `twoPropCheckPMF_spec`.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Proposal Parity Checks (Section 6.3.1 & Line 9 of Algorithm 5) -/

section ProposalChecks

variable {C : Type*}

/-- Predicate testing whether an `Option (Finset C)` is nonempty (`some T`) with even
cardinality. -/
@[expose] def isNonemptyEven (opt : Option (Finset C)) : Bool :=
  match opt with
  | none => false
  | some T => decide (Even T.card)

/-- Two-proposal check (Check 3 of oracle `𝒪_{T, c}` in Section 6.3.1, **Algorithm 5**
`Propose`, `alg:samp-propose`): draw `T' ~ μ`; if `none` pass (`false`), else draw independent
`T'' ~ μ` and fail (`true`) iff `T'` and `T''` have matching even-nonempty parity. -/
@[expose] noncomputable def twoPropCheckPMF (μ : CostedPMF (Option (Finset C))) : CostedPMF Bool :=
  costBind μ fun opt₁ =>
    match opt₁ with
    | none => costPure false
    | some T₁ =>
      costMap 1 (fun opt₂ => decide (Even T₁.card) == isNonemptyEven opt₂) μ

/-- Final parity check (Line 9 of **Algorithm 5**, `Propose`, `alg:samp-propose`):
draw `T' ~ μ` and fail (`true`) iff `T'` is nonempty with even cardinality. -/
@[expose] noncomputable def finalCheckPMF (μ : CostedPMF (Option (Finset C))) : CostedPMF Bool :=
  costMap 1 isNonemptyEven μ

end ProposalChecks

/-! ### 2. Local Satisfaction Checks (Checks 1 & 2 of `𝒪_{T, c}`, Section 6.3.1) -/

section LocalSatChecks

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

/-- Check 2 of oracle `𝒪_{T, c}` (Section 6.3.1, **Algorithm 5** `Propose`):
run `localExpPMF Φ b` and fail (`true`) iff `b` is violated. -/
@[expose] noncomputable def localSatCheckPMF (Φ : CSPFormula V Q C) (b : C)
    (redraw : ScopeDraw V Q := drawVars) : CostedPMF Bool :=
  costMap 0 Prod.fst (localExpPMF Φ b redraw)

/-- Check 1 of oracle `𝒪_{T, c}` (Section 6.3.1, **Algorithm 5** `Propose`):
with probability `1/2` (via `uniformPMF Bool`) pass immediately (`false`),
else run `localSatCheckPMF Φ c`. -/
@[expose] noncomputable def halfLocalSatPMF (Φ : CSPFormula V Q C) (c : C)
    (redraw : ScopeDraw V Q := drawVars) : CostedPMF Bool :=
  addCost 0 1 <| (uniformPMF Bool).bind fun b =>
    if b then costPure false else localSatCheckPMF Φ c redraw

/-- Exact pass probability and expected query/step cost specification for Check 2
(`localSatCheckPMF Φ b`, Section 6.3.1, **Algorithm 5** `Propose`). -/
structure LocalSatCheckSpec (Φ : CSPFormula V Q C) (b : C) : Prop where
  /-- Exact pass probability `(1 - p_b) / (1 + p_b)`. -/
  passProb :
    pmfProb (localSatCheckPMF Φ b) (fun z => z.val = false) =
      (1 - Φ.violProb b) / (1 + Φ.violProb b)
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (localSatCheckPMF Φ b)
  /-- Expected oracle queries bounded by `2`. -/
  expQueries_le : pmfExpQueries (localSatCheckPMF Φ b) ≤ 2
  /-- Expected work of at most two local trials. -/
  expSteps_le : pmfExpSteps (localSatCheckPMF Φ b) ≤ 4 * ((Φ.vbl b).card + 1 : ℝ)

/-- Exact pass probability and expected query/step cost specification for Check 1
(`halfLocalSatPMF Φ c`, Section 6.3.1, **Algorithm 5** `Propose`). -/
structure HalfLocalSatSpec (Φ : CSPFormula V Q C) (c : C) : Prop where
  /-- Exact pass probability `(1 + p_c)⁻¹`. -/
  passProb :
    pmfProb (halfLocalSatPMF Φ c) (fun z => z.val = false) = (1 + Φ.violProb c)⁻¹
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (halfLocalSatPMF Φ c)
  /-- Expected oracle queries bounded by `1`. -/
  expQueries_le : pmfExpQueries (halfLocalSatPMF Φ c) ≤ 1
  /-- The initial fair bit costs one additional step. -/
  expSteps_le : pmfExpSteps (halfLocalSatPMF Φ c) ≤ 3 * ((Φ.vbl c).card + 1 : ℝ)

/-- Exact pass probability and expected costs for Check 2 (`localSatCheckPMF`). -/
lemma localSatCheckPMF_spec (Φ : CSPFormula V Q C) (b : C) :
    LocalSatCheckSpec Φ b := by
  have hloc := localExpPMF_spec Φ b
  have hp0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
  have hq := costMap_queries 0 Prod.fst hloc.finiteCost.summable_queries
  have ht := costMap_steps 0 Prod.fst hloc.finiteCost.summable_steps
  have hdiv2 : 2 / (1 + Φ.violProb b) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨?_, ⟨hq.1, ht.1⟩, ?_, ?_⟩
  · rw [localSatCheckPMF, pmfProb_costMap (P := fun x => x = false)]
    exact hloc.satProb
  · rw [localSatCheckPMF, hq.2, hloc.expQueries]
    exact hdiv2
  · rw [localSatCheckPMF, ht.2, hloc.expSteps, Nat.cast_zero, add_zero]
    linarith [mul_le_mul_of_nonneg_left hdiv2
      (by positivity : (0 : ℝ) ≤ 2 * ((Φ.vbl b).card : ℝ) + 2)]

/-- Exact pass probability and expected costs for Check 1 (`halfLocalSatPMF`). -/
lemma halfLocalSatPMF_spec (Φ : CSPFormula V Q C) (c : C) :
    HalfLocalSatSpec Φ c := by
  have hcheck := localSatCheckPMF_spec Φ c
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  let K : Bool → CostedPMF Bool := fun b => if b then costPure false else localSatCheckPMF Φ c
  have hq := pmfExp_bind_nonneg (uniformPMF Bool) K (h := fun z => (z.queries : ℝ))
    (fun _ => Nat.cast_nonneg _)
    (fun b => by
      cases b with
      | false => exact hcheck.finiteCost.summable_queries
      | true => exact (costPure_hasFiniteCost false).summable_queries)
    Summable.of_finite
  have ht := pmfExp_bind_nonneg (uniformPMF Bool) K (h := fun z => (z.steps : ℝ))
    (fun _ => Nat.cast_nonneg _)
    (fun b => by
      cases b with
      | false => exact hcheck.finiteCost.summable_steps
      | true => exact (costPure_hasFiniteCost false).summable_steps)
    Summable.of_finite
  have hq' := addCost_queries 0 1 hq.1
  have ht' := addCost_steps 0 1 ht.1
  refine ⟨?_, ⟨hq'.1, ht'.1⟩, ?_, ?_⟩
  · rw [halfLocalSatPMF, pmfProb_addCost (P := fun b => b = false), pmfProb_bind,
      pmfExp_uniformBool]
    simp only [↓reduceIte, Bool.false_eq_true, pmfProb_costPure, hcheck.passProb]
    have hne : 1 + Φ.violProb c ≠ 0 := by linarith
    field_simp [hne]
    ring
  · rw [halfLocalSatPMF, hq'.2, Nat.cast_zero, add_zero, pmfExpQueries_def, hq.2,
      pmfExp_uniformBool]
    simp only [K, ↓reduceIte, Bool.false_eq_true, ← pmfExpQueries_def, pmfExpQueries_costPure]
    linarith [hcheck.expQueries_le]
  · rw [halfLocalSatPMF, ht'.2, Nat.cast_one, pmfExpSteps_def, ht.2, pmfExp_uniformBool]
    simp only [K, ↓reduceIte, Bool.false_eq_true, ← pmfExpSteps_def, pmfExpSteps_costPure]
    linarith [hcheck.expSteps_le, Nat.cast_nonneg (α := ℝ) (Φ.vbl c).card]

end LocalSatChecks

/-! ### 3. Proposal Check Specifications (`finalCheckPMF` & `twoPropCheckPMF`) -/

section ProposalCheckSpecs

variable {C : Type*}

/-- Exact pass probability and expected query/step cost specification for the final parity check
(`finalCheckPMF μ`, Line 9 of **Algorithm 5**, `Propose`, `alg:samp-propose`). -/
structure FinalCheckSpec (μ : CostedPMF (Option (Finset C))) : Prop where
  /-- Exact pass probability `1 - Pr[isNonemptyEven = true]`. -/
  passProb :
    pmfProb (finalCheckPMF μ) (fun z => z.val = false) =
      1 - pmfProb μ (fun z => isNonemptyEven z.val = true)
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (finalCheckPMF μ)
  /-- Exact expected oracle queries `E[queries(μ)]`. -/
  expQueries : pmfExpQueries (finalCheckPMF μ) = pmfExpQueries μ
  /-- Exact expected time steps `E[steps(μ)] + 1`. -/
  expSteps : pmfExpSteps (finalCheckPMF μ) = pmfExpSteps μ + 1

/-- Exact pass probability and expected query/step costs for the final parity check
(`finalCheckPMF`). -/
lemma finalCheckPMF_spec (μ : CostedPMF (Option (Finset C))) (hfin : HasFiniteCost μ) :
    FinalCheckSpec μ := by
  have hq := costMap_queries 1 isNonemptyEven hfin.summable_queries
  have ht := costMap_steps 1 isNonemptyEven hfin.summable_steps
  refine ⟨?_, ⟨hq.1, ht.1⟩, hq.2, by rw [finalCheckPMF, ht.2, Nat.cast_one]⟩
  rw [finalCheckPMF, pmfProb_costMap (P := fun b => b = false)]
  have hcongr : pmfProb μ (fun z => isNonemptyEven z.val = false) =
      pmfProb μ (fun z => ¬(isNonemptyEven z.val = true)) :=
    pmfProb_congr μ fun z => by cases isNonemptyEven z.val <;> simp
  exact hcongr.trans (pmfProb_compl μ _)

/-- Exact pass probability and expected query/step cost specification for Check 3
(`twoPropCheckPMF μ`, Section 6.3.1, **Algorithm 5** `Propose`, `alg:samp-propose`). -/
structure TwoPropCheckSpec (μ : CostedPMF (Option (Finset C))) : Prop where
  /-- Exact pass probability `(1 - (W_odd - W_ev)) * (1 - W_ev)`, where
  `W_ev = Pr[isNonemptyEven = true]`, `W_ne = Pr[≠ none]`, and `W_odd = W_ne - W_ev`. -/
  passProb :
    let W_ev := pmfProb μ (fun z => isNonemptyEven z.val = true)
    let W_ne := pmfProb μ (fun z => z.val ≠ none)
    let W_odd := W_ne - W_ev
    pmfProb (twoPropCheckPMF μ) (fun z => z.val = false) =
      (1 - (W_odd - W_ev)) * (1 - W_ev)
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (twoPropCheckPMF μ)
  /-- Exact expected oracle queries `(1 + W_ne) * E[queries(μ)]`. -/
  expQueries :
    pmfExpQueries (twoPropCheckPMF μ) =
      (1 + pmfProb μ (fun z => z.val ≠ none)) * pmfExpQueries μ
  /-- Exact expected time steps `(1 + W_ne) * E[steps(μ)] + W_ne`. -/
  expSteps :
    pmfExpSteps (twoPropCheckPMF μ) =
      (1 + pmfProb μ (fun z => z.val ≠ none)) * pmfExpSteps μ +
        pmfProb μ (fun z => z.val ≠ none)

private lemma twoPropCheckPMF_branch_passProb (μ : CostedPMF (Option (Finset C)))
    (opt : Option (Finset C)) :
    let W_ev := pmfProb μ (fun z => isNonemptyEven z.val = true)
    let K : Option (Finset C) → CostedPMF Bool := fun o =>
      match o with
      | none => costPure false
      | some T₁ => costMap 1 (fun opt₂ => decide (Even T₁.card) == isNonemptyEven opt₂) μ
    pmfProb (K opt) (fun z => z.val = false) =
      1 + (W_ev - 1) * (if opt ≠ none then (1 : ℝ) else 0) +
        (1 - 2 * W_ev) * (if isNonemptyEven opt = true then (1 : ℝ) else 0) := by
  intro W_ev K
  cases opt with
  | none =>
    have hnone : isNonemptyEven (none : Option (Finset C)) = false := rfl
    rw [pmfProb_costPure, hnone]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
  | some T₁ =>
    have hsome : isNonemptyEven (some T₁) = decide (Even T₁.card) := rfl
    dsimp only [K]
    rw [pmfProb_costMap (P := fun b => b = false), hsome]
    by_cases hev : Even T₁.card
    · have hcongr : pmfProb μ (fun z =>
            (decide (Even T₁.card) == isNonemptyEven z.val) = false) =
          pmfProb μ (fun z => ¬(isNonemptyEven z.val = true)) :=
        pmfProb_congr μ fun z => by
          by_cases h : isNonemptyEven z.val = true <;> simp [hev, h]
      rw [hcongr, pmfProb_compl]
      simp only [hev, decide_true, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, mul_one]
      dsimp only [W_ev]
      ring
    · have hcongr : pmfProb μ (fun z =>
            (decide (Even T₁.card) == isNonemptyEven z.val) = false) =
          pmfProb μ (fun z => isNonemptyEven z.val = true) :=
        pmfProb_congr μ fun z => by
          by_cases h : isNonemptyEven z.val = true <;> simp [hev, h]
      rw [hcongr]
      simp only [hev, decide_false, Bool.false_eq_true, ne_eq, reduceCtorEq,
        not_false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero]
      dsimp only [W_ev]
      ring

private lemma twoPropCheckPMF_passProb (μ : CostedPMF (Option (Finset C))) :
    let W_ev := pmfProb μ (fun z => isNonemptyEven z.val = true)
    let W_ne := pmfProb μ (fun z => z.val ≠ none)
    let W_odd := W_ne - W_ev
    pmfProb (twoPropCheckPMF μ) (fun z => z.val = false) =
      (1 - (W_odd - W_ev)) * (1 - W_ev) := by
  intro W_ev W_ne W_odd
  have hs1 : Summable (fun s : CostedOutcome (Option (Finset C)) => (μ s).toReal * (1 : ℝ)) :=
    (pmf_toReal_summable μ).mul_right 1
  have hs_ne : Summable (fun s : CostedOutcome (Option (Finset C)) =>
      (μ s).toReal * ((W_ev - 1) * (if s.val ≠ none then (1 : ℝ) else 0))) :=
    ((pmf_indicator_summable μ (fun s => s.val ≠ none)).mul_left (W_ev - 1)).congr fun _ => by ring
  have hs_ev : Summable (fun s : CostedOutcome (Option (Finset C)) =>
      (μ s).toReal * ((1 - 2 * W_ev) * (if isNonemptyEven s.val = true then (1 : ℝ) else 0))) :=
    ((pmf_indicator_summable μ (fun s => isNonemptyEven s.val = true)).mul_left
      (1 - 2 * W_ev)).congr fun _ => by ring
  have hs12 : Summable (fun s : CostedOutcome (Option (Finset C)) =>
      (μ s).toReal * (1 + (W_ev - 1) * (if s.val ≠ none then (1 : ℝ) else 0))) :=
    (hs1.add hs_ne).congr fun _ => (mul_add _ _ _).symm
  rw [twoPropCheckPMF, pmfProb_costBind (P := fun b => b = false),
    pmfExp_congr μ (fun s => twoPropCheckPMF_branch_passProb μ s.val), pmfExp_add μ hs12 hs_ev,
    pmfExp_add μ hs1 hs_ne, pmfExp_const, pmfExp_mul_left, pmfExp_mul_left, ← pmfProb_eq_pmfExp,
    ← pmfProb_eq_pmfExp]
  dsimp only [W_ev, W_ne, W_odd]
  ring

private lemma twoPropCheckPMF_queries (μ : CostedPMF (Option (Finset C))) (hfin : HasFiniteCost μ) :
    Summable (fun z => (twoPropCheckPMF μ z).toReal * (z.queries : ℝ)) ∧
    pmfExpQueries (twoPropCheckPMF μ) =
      (1 + pmfProb μ (fun z => z.val ≠ none)) * pmfExpQueries μ := by
  let K : Option (Finset C) → CostedPMF Bool := fun opt =>
    match opt with
    | none => costPure false
    | some T₁ => costMap 1 (fun opt₂ => decide (Even T₁.card) == isNonemptyEven opt₂) μ
  have hK : ∀ opt : Option (Finset C),
      Summable (fun z => (K opt z).toReal * (z.queries : ℝ)) ∧
      pmfExpQueries (K opt) = pmfExpQueries μ * (if opt ≠ none then (1 : ℝ) else 0) := by
    intro opt
    cases opt with
    | none =>
      refine ⟨(costPure_hasFiniteCost false).summable_queries, ?_⟩
      simp only [K, pmfExpQueries_costPure, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
    | some T₁ =>
      have hm := costMap_queries 1 (fun opt₂ => decide (Even T₁.card) == isNonemptyEven opt₂)
        hfin.summable_queries
      refine ⟨hm.1, ?_⟩
      simp only [K, hm.2, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, mul_one]
  have hout : Summable (fun s : CostedOutcome (Option (Finset C)) =>
      (μ s).toReal * pmfExpQueries (K s.val)) :=
    ((pmf_indicator_summable μ (fun s => s.val ≠ none)).mul_left (pmfExpQueries μ)).congr
      fun s => by rw [(hK s.val).2]; ring
  have hb := costBind_queries μ K hfin.summable_queries (fun opt => (hK opt).1) hout
  refine ⟨hb.1, ?_⟩
  rw [twoPropCheckPMF, hb.2, pmfExp_congr μ (fun s => (hK s.val).2), pmfExp_mul_left,
    ← pmfProb_eq_pmfExp]
  ring

private lemma twoPropCheckPMF_steps (μ : CostedPMF (Option (Finset C))) (hfin : HasFiniteCost μ) :
    Summable (fun z => (twoPropCheckPMF μ z).toReal * (z.steps : ℝ)) ∧
    pmfExpSteps (twoPropCheckPMF μ) =
      (1 + pmfProb μ (fun z => z.val ≠ none)) * pmfExpSteps μ +
        pmfProb μ (fun z => z.val ≠ none) := by
  let K : Option (Finset C) → CostedPMF Bool := fun opt =>
    match opt with
    | none => costPure false
    | some T₁ => costMap 1 (fun opt₂ => decide (Even T₁.card) == isNonemptyEven opt₂) μ
  have hK : ∀ opt : Option (Finset C),
      Summable (fun z => (K opt z).toReal * (z.steps : ℝ)) ∧
      pmfExpSteps (K opt) = (pmfExpSteps μ + 1) * (if opt ≠ none then (1 : ℝ) else 0) := by
    intro opt
    cases opt with
    | none =>
      refine ⟨(costPure_hasFiniteCost false).summable_steps, ?_⟩
      simp only [K, pmfExpSteps_costPure, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
    | some T₁ =>
      have hm := costMap_steps 1 (fun opt₂ => decide (Even T₁.card) == isNonemptyEven opt₂)
        hfin.summable_steps
      refine ⟨hm.1, ?_⟩
      simp only [K, hm.2, Nat.cast_one, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, mul_one]
  have hout : Summable (fun s : CostedOutcome (Option (Finset C)) =>
      (μ s).toReal * pmfExpSteps (K s.val)) :=
    ((pmf_indicator_summable μ (fun s => s.val ≠ none)).mul_left (pmfExpSteps μ + 1)).congr
      fun s => by rw [(hK s.val).2]; ring
  have hb := costBind_steps μ K hfin.summable_steps (fun opt => (hK opt).1) hout
  refine ⟨hb.1, ?_⟩
  rw [twoPropCheckPMF, hb.2, pmfExp_congr μ (fun s => (hK s.val).2), pmfExp_mul_left,
    ← pmfProb_eq_pmfExp]
  ring

/-- Exact pass probability and expected query/step costs for Check 3 (`twoPropCheckPMF`). -/
theorem twoPropCheckPMF_spec (μ : CostedPMF (Option (Finset C))) (hfin : HasFiniteCost μ) :
    TwoPropCheckSpec μ :=
  let hq := twoPropCheckPMF_queries μ hfin
  let ht := twoPropCheckPMF_steps μ hfin
  ⟨twoPropCheckPMF_passProb μ, ⟨hq.1, ht.1⟩, hq.2, ht.2⟩

end ProposalCheckSpecs

end Papers.arxiv_2608_08616
