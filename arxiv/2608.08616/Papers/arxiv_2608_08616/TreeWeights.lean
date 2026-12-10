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

public import Papers.arxiv_2608_08616.TreeWeightsCore
public import Papers.arxiv_2608_08616.ReciprocalTest

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3.1–6.3.2: Neighborhood Assignment, Short-Circuit Tests, and Costed `ReciprocalTest`

This module re-exports `Papers.arxiv_2608_08616.TreeWeightsCore` (tree-weight bounds and moments
under **Condition 1.1**, shared quadratic half-series bound `sum_sq_mul_half_pow_Icc_le`, and the
Section 6.3.1 local redraw experiment `localExpPMF`) and supplies the remaining Section 6.3
primitives for **Algorithm 5** (`Propose`, **Lemma 6.3** `lem:samp-tree-law`) of Hongyang Liu,
Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou, "A Counting and Sampling Lovász Local
Lemma" (`arXiv:2608.08616v3`):

1. **Neighborhood assignment** (Section 6.3.1 acceptance tests): `assignRoot`, `assignedRejected`,
   and `assignedNbrTwo`, partitioning `R(T)` (at most $D^2$ per $c \in T$,
   `card_assignedRejected_le`) and `nbrTwoList` (at most $(D + 1)^2$ per $c \in T$,
   `length_assignedNbrTwo_le`) among vertices $c \in T$.
2. **Short-circuiting conjunction** (`shortCircuitPassPMF`, `ShortCircuitPassSpec`,
   `shortCircuitPassPMF_spec`): exact pass probability and prefix-weighted expected oracle/step
   costs.
3. **Costed `ReciprocalTest` surrogate** (`repeatOracleCost`, `twoPointCallPMF`,
   `reciprocalTestCosted`, `ReciprocalTestCostedSpec`, `reciprocalTestCosted_spec`): lifts the
   analytical series bounds of **Lemma 6.5** (`lem:samp-reciprocal-test`,
   `reciprocalTest_correctness_and_calls`) into the `CostedPMF` framework.
   **Modeling disclosure:** `reciprocalTestCosted` does **not** simulate **Algorithm 6**
   (`alg:samp-reciprocal-test`) as a random walk on `𝒪`; instead it independently couples the
   closed-form target Bernoulli law `reciprocalTestPMF` (returning `true` with probability
   $1 / (2 B)$) with a two-point cost surrogate (`twoPointCallPMF`) whose mean matches
   `max 0 (reciprocalTestExpectedCalls B)` ($\le 3 / B$), charging repeated calls to `𝒪` via
   `repeatOracleCost` plus $10$ constant overhead steps.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Neighborhood Assignment Partition (Section 6.3.1) -/

section NeighborhoodAssign

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C] [LinearOrder C]

/-- Assign each `x ∈ Γ^{≤2}_𝒞(T)` to the minimum `c ∈ T` at distance `≤ 2` from `x`
(Section 6.3.1 acceptance tests of **Algorithm 5**, `Propose`). -/
@[expose] def assignRoot (Φ : CSPFormula V Q C) (𝒞 T : Finset C) (x : C) : Option C :=
  let S := T.filter (fun c => x ∈ Φ.inclNbrTwo 𝒞 {c})
  if h : S.Nonempty then some (S.min' h) else none

/-- Rejected constraints `b ∈ R(T)` assigned to `c ∈ T`. -/
@[expose] def assignedRejected (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (c : C) : Finset C :=
  (canonicalRejected Φ 𝒞 c₀ T).filter (fun b => assignRoot Φ 𝒞 T b = some c)

/-- Recursive indices `i : Fin (nbrTwoList Φ 𝒞 c₀ T).length` assigned to `c ∈ T`. -/
@[expose] def assignedNbrTwo (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (c : C) : List (Fin (nbrTwoList Φ 𝒞 c₀ T).length) :=
  (List.finRange (nbrTwoList Φ 𝒞 c₀ T).length).filter
    (fun i => assignRoot Φ 𝒞 T ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2) == some c)

lemma assignRoot_some_of_mem_inclNbrTwo (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {x : C}
    (hx : x ∈ Φ.inclNbrTwo 𝒞 T) :
    ∃ c ∈ T, assignRoot Φ 𝒞 T x = some c := by
  rw [CSPFormula.inclNbrTwo, Finset.mem_filter] at hx
  have hne : (T.filter (fun c => x ∈ Φ.inclNbrTwo 𝒞 {c})).Nonempty := by
    rcases hx.2 with hxT | ⟨u, huT, hdist⟩
    · refine ⟨x, Finset.mem_filter.mpr ⟨hxT, ?_⟩⟩
      rw [CSPFormula.inclNbrTwo, Finset.mem_filter]
      exact ⟨hx.1, Or.inl (Finset.mem_singleton_self x)⟩
    · refine ⟨u, Finset.mem_filter.mpr ⟨huT, ?_⟩⟩
      rw [CSPFormula.inclNbrTwo, Finset.mem_filter]
      exact ⟨hx.1, Or.inr ⟨u, Finset.mem_singleton_self u, hdist⟩⟩
  refine ⟨(T.filter (fun c => x ∈ Φ.inclNbrTwo 𝒞 {c})).min' hne,
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1, ?_⟩
  simp only [assignRoot, hne, ↓reduceDIte]

omit [LinearOrder C] in
private lemma sqNbr_card_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) (c : C) :
    let N1 (u : C) : Finset C := 𝒞.filter (fun w => (Φ.depGraph 𝒞).Adj u w)
    let N2 : Finset C := N1 c ∪ (N1 c).biUnion (fun w => (N1 w).erase c)
    N2.card ≤ D ^ 2 ∧ ∀ b, (sqGraph (Φ.depGraph 𝒞)).Adj c b → b ∈ N2 := by
  intro N1 N2
  constructor
  · by_cases hc : c ∈ 𝒞
    · have hN1c : (N1 c).card ≤ D := hD c hc
      rcases Nat.eq_zero_or_pos D with rfl | hD1
      · have hemp : N1 c = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hN1c)
        simp only [N2, hemp, Finset.biUnion_empty, Finset.union_empty, Finset.card_empty,
          zero_le]
      · have herase : ∀ w ∈ N1 c, ((N1 w).erase c).card ≤ D - 1 := fun w hw => by
          have hw' := Finset.mem_filter.mp hw
          have hc_in : c ∈ N1 w := Finset.mem_filter.mpr ⟨hc, hw'.2.symm⟩
          rw [Finset.card_erase_of_mem hc_in]
          exact Nat.sub_le_sub_right (hD w hw'.1) 1
        calc N2.card
            ≤ (N1 c).card + ((N1 c).biUnion (fun w => (N1 w).erase c)).card :=
              Finset.card_union_le _ _
          _ ≤ (N1 c).card + ∑ w ∈ N1 c, ((N1 w).erase c).card :=
              Nat.add_le_add le_rfl Finset.card_biUnion_le
          _ ≤ (N1 c).card + ∑ _w ∈ N1 c, (D - 1) :=
              Nat.add_le_add le_rfl (Finset.sum_le_sum herase)
          _ = (N1 c).card + (N1 c).card * (D - 1) := by
              simp only [Finset.sum_const, smul_eq_mul]
          _ = (N1 c).card * (1 + (D - 1)) := by ring
          _ = (N1 c).card * D := by rw [Nat.add_sub_of_le hD1]
          _ ≤ D * D := Nat.mul_le_mul_right D hN1c
          _ = D ^ 2 := (sq D).symm
    · have hemp : N1 c = ∅ := by
        ext w; simp only [N1, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hadj; exact hc hadj.1
      simp only [N2, hemp, Finset.biUnion_empty, Finset.union_empty, Finset.card_empty, zero_le]
  · intro b hadj
    rcases hadj.2 with h1 | ⟨w, hw1, hw2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1.2.1, h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨hw1.2.1, hw1⟩
      · exact Finset.mem_erase.mpr ⟨hadj.1.symm, Finset.mem_filter.mpr ⟨hw2.2.1, hw2⟩⟩

lemma card_assignedRejected_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) (c : C) :
    (assignedRejected Φ 𝒞 c₀ T c).card ≤ D ^ 2 := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hspec := canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  have hsq := sqNbr_card_le Φ hD c
  set N1 := fun u : C => 𝒞.filter (fun w => (Φ.depGraph 𝒞).Adj u w)
  set N2 := N1 c ∪ (N1 c).biUnion (fun w => (N1 w).erase c)
  have hsub : assignedRejected Φ 𝒞 c₀ T c ⊆ N2 := by
    intro b hb
    have ⟨hbR, hass⟩ := Finset.mem_filter.mp hb
    dsimp only [assignRoot] at hass
    split_ifs at hass with hne
    injection hass with hEq
    have hmin := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    rw [hEq] at hmin
    have hne_cb : c ≠ b := by
      rintro rfl
      have hdisj : Disjoint T (canonicalRejected Φ 𝒞 c₀ T) := by
        have := hspec.disjoint_accepted_rejected; rwa [hfix] at this
      exact Finset.disjoint_left.mp hdisj hmin.1 hbR
    rcases (Finset.mem_filter.mp hmin.2).2 with hbc | ⟨u, hu1, hdist⟩
    · exact absurd (Finset.mem_singleton.mp hbc).symm hne_cb
    · rw [Finset.mem_singleton.mp hu1] at hdist
      exact hsq.2 b hdist.symm
  exact (Finset.card_le_card hsub).trans hsq.1

lemma length_assignedNbrTwo_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (c : C) :
    (assignedNbrTwo Φ 𝒞 c₀ T c).length ≤ (D + 1) ^ 2 := by
  have hsq := sqNbr_card_le Φ hD c
  set N1 := fun u : C => 𝒞.filter (fun w => (Φ.depGraph 𝒞).Adj u w)
  set N2 := N1 c ∪ (N1 c).biUnion (fun w => (N1 w).erase c)
  have hnodup : (assignedNbrTwo Φ 𝒞 c₀ T c).Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  let f : Fin (nbrTwoList Φ 𝒞 c₀ T).length → C :=
    fun i => (nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2
  have hinj : Set.InjOn f ((assignedNbrTwo Φ 𝒞 c₀ T c).toFinset : Set _) := by
    intro i _ j _ hEq
    have hnd : (nbrTwoList Φ 𝒞 c₀ T).Nodup := Finset.sort_nodup _ _
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : (assignedNbrTwo Φ 𝒞 c₀ T c).toFinset.image f ⊆ insert c N2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    have hass : assignRoot Φ 𝒞 T (f i) = some c := by simpa [f] using hmem
    dsimp only [assignRoot] at hass
    split_ifs at hass with hne
    injection hass with hEq
    have hmin := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    rw [hEq] at hmin
    rcases (Finset.mem_filter.mp hmin.2).2 with hbc | ⟨u, hu1, hdist⟩
    · rw [Finset.mem_singleton.mp hbc]; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp hu1] at hdist
      exact Finset.mem_insert_of_mem (hsq.2 (f i) hdist.symm)
  calc ((assignedNbrTwo Φ 𝒞 c₀ T c).toFinset.image f).card
      ≤ (insert c N2).card := Finset.card_le_card hsub
    _ ≤ N2.card + 1 := Finset.card_insert_le _ _
    _ ≤ D ^ 2 + 1 := Nat.add_le_add_right hsq.1 1
    _ ≤ (D + 1) ^ 2 := by
      have : (D + 1) ^ 2 = D ^ 2 + 2 * D + 1 := by ring
      omega

end NeighborhoodAssign

/-! ### 2. Short-Circuiting Conjunction (`shortCircuitPassPMF`) -/

section CostedOracles

/-- Short-circuiting conjunction of a list of costed Boolean tests returning `false` (`0` = pass)
iff every test returns `false`, stopping immediately on the first `true` (`1` = fail). -/
@[expose] noncomputable def shortCircuitPassPMF : List (CostedPMF Bool) → CostedPMF Bool
  | [] => costPure false
  | μ :: rest =>
    costBind μ fun b =>
      if b then costPure true else shortCircuitPassPMF rest

/-- Exact pass probability and short-circuiting expected query/step cost specification for
`shortCircuitPassPMF L`. -/
structure ShortCircuitPassSpec (L : List (CostedPMF Bool)) : Prop where
  /-- Exact pass probability `∏_{μ ∈ L} Pr[μ = false]`. -/
  passProb :
    pmfProb (shortCircuitPassPMF L) (fun z => z.val = false) =
      (L.map (fun μ => pmfProb μ (fun z => z.val = false))).prod
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (shortCircuitPassPMF L)
  /-- Exact expected oracle queries weighted by prefix pass probabilities. -/
  expQueries :
    pmfExpQueries (shortCircuitPassPMF L) =
      ∑ i : Fin L.length,
        ((L.take i.1).map (fun μ => pmfProb μ (fun z => z.val = false))).prod *
          pmfExpQueries (L[i.1]'i.2)
  /-- Exact expected time steps weighted by prefix pass probabilities. -/
  expSteps :
    pmfExpSteps (shortCircuitPassPMF L) =
      ∑ i : Fin L.length,
        ((L.take i.1).map (fun μ => pmfProb μ (fun z => z.val = false))).prod *
          pmfExpSteps (L[i.1]'i.2)

private lemma shortCircuitPassPMF_nil_spec : ShortCircuitPassSpec [] where
  passProb := by
    rw [shortCircuitPassPMF, pmfProb_costPure]
    simp only [↓reduceIte, List.map_nil, List.prod_nil]
  finiteCost := costPure_hasFiniteCost false
  expQueries := by
    rw [shortCircuitPassPMF, pmfExpQueries_costPure]
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
  expSteps := by
    rw [shortCircuitPassPMF, pmfExpSteps_costPure]
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]

private lemma shortCircuitPassPMF_cons_passProb (μ : CostedPMF Bool) (rest : List (CostedPMF Bool))
    (ih : ShortCircuitPassSpec rest) :
    pmfProb (shortCircuitPassPMF (μ :: rest)) (fun z => z.val = false) =
      ((μ :: rest).map (fun ν => pmfProb ν (fun z => z.val = false))).prod := by
  let K : Bool → CostedPMF Bool :=
    fun b => if b then costPure true else shortCircuitPassPMF rest
  have hK : ∀ s : CostedOutcome Bool,
      pmfProb (K s.val) (fun z => z.val = false) =
        (if s.val = false then (1 : ℝ) else 0) *
          pmfProb (shortCircuitPassPMF rest) (fun z => z.val = false) := by
    intro s
    cases s.val with
    | false => simp only [K, Bool.false_eq_true, ↓reduceIte, one_mul]
    | true =>
      simp only [K, ↓reduceIte, Bool.true_eq_false, pmfProb_costPure, zero_mul]
  rw [shortCircuitPassPMF, pmfProb_costBind (P := fun b => b = false), pmfExp_congr μ hK,
    pmfExp_mul_right, ← pmfProb_eq_pmfExp, ih.passProb, List.map_cons, List.prod_cons]

private lemma shortCircuitPassPMF_cons_queries {μ : CostedPMF Bool} {rest : List (CostedPMF Bool)}
    (hμ : HasFiniteCost μ) (ih : ShortCircuitPassSpec rest) :
    Summable (fun z => (shortCircuitPassPMF (μ :: rest) z).toReal * (z.queries : ℝ)) ∧
    pmfExpQueries (shortCircuitPassPMF (μ :: rest)) =
      ∑ i : Fin (μ :: rest).length,
        (((μ :: rest).take i.1).map (fun ν => pmfProb ν (fun z => z.val = false))).prod *
          pmfExpQueries ((μ :: rest)[i.1]'i.2) := by
  let K : Bool → CostedPMF Bool :=
    fun b => if b then costPure true else shortCircuitPassPMF rest
  have hKq : ∀ s : CostedOutcome Bool,
      pmfExpQueries (K s.val) =
        (if s.val = false then (1 : ℝ) else 0) * pmfExpQueries (shortCircuitPassPMF rest) := by
    intro s
    cases s.val with
    | false => simp only [K, Bool.false_eq_true, ↓reduceIte, one_mul]
    | true => simp only [K, ↓reduceIte, Bool.true_eq_false, pmfExpQueries_costPure, zero_mul]
  have hout : Summable (fun s : CostedOutcome Bool => (μ s).toReal * pmfExpQueries (K s.val)) :=
    ((pmf_indicator_summable μ (fun z => z.val = false)).mul_right
      (pmfExpQueries (shortCircuitPassPMF rest))).congr fun s => by rw [hKq s]; ring
  have hb := costBind_queries μ K hμ.summable_queries
    (fun b => by
      cases b with
      | false => exact ih.finiteCost.summable_queries
      | true => exact (costPure_hasFiniteCost true).summable_queries)
    hout
  refine ⟨hb.1, ?_⟩
  rw [shortCircuitPassPMF, hb.2, pmfExp_congr μ hKq, pmfExp_mul_right, ← pmfProb_eq_pmfExp,
    ih.expQueries]
  symm
  refine (Fin.sum_univ_succ _).trans ?_
  simp only [Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil, one_mul,
    List.getElem_cons_zero, Fin.val_succ, List.take_succ_cons, List.map_cons,
    List.prod_cons, List.getElem_cons_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma shortCircuitPassPMF_cons_steps {μ : CostedPMF Bool} {rest : List (CostedPMF Bool)}
    (hμ : HasFiniteCost μ) (ih : ShortCircuitPassSpec rest) :
    Summable (fun z => (shortCircuitPassPMF (μ :: rest) z).toReal * (z.steps : ℝ)) ∧
    pmfExpSteps (shortCircuitPassPMF (μ :: rest)) =
      ∑ i : Fin (μ :: rest).length,
        (((μ :: rest).take i.1).map (fun ν => pmfProb ν (fun z => z.val = false))).prod *
          pmfExpSteps ((μ :: rest)[i.1]'i.2) := by
  let K : Bool → CostedPMF Bool :=
    fun b => if b then costPure true else shortCircuitPassPMF rest
  have hKt : ∀ s : CostedOutcome Bool,
      pmfExpSteps (K s.val) =
        (if s.val = false then (1 : ℝ) else 0) * pmfExpSteps (shortCircuitPassPMF rest) := by
    intro s
    cases s.val with
    | false => simp only [K, Bool.false_eq_true, ↓reduceIte, one_mul]
    | true => simp only [K, ↓reduceIte, Bool.true_eq_false, pmfExpSteps_costPure, zero_mul]
  have hout : Summable (fun s : CostedOutcome Bool => (μ s).toReal * pmfExpSteps (K s.val)) :=
    ((pmf_indicator_summable μ (fun z => z.val = false)).mul_right
      (pmfExpSteps (shortCircuitPassPMF rest))).congr fun s => by rw [hKt s]; ring
  have hb := costBind_steps μ K hμ.summable_steps
    (fun b => by
      cases b with
      | false => exact ih.finiteCost.summable_steps
      | true => exact (costPure_hasFiniteCost true).summable_steps)
    hout
  refine ⟨hb.1, ?_⟩
  rw [shortCircuitPassPMF, hb.2, pmfExp_congr μ hKt, pmfExp_mul_right, ← pmfProb_eq_pmfExp,
    ih.expSteps]
  symm
  refine (Fin.sum_univ_succ _).trans ?_
  simp only [Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil, one_mul,
    List.getElem_cons_zero, Fin.val_succ, List.take_succ_cons, List.map_cons,
    List.prod_cons, List.getElem_cons_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Exact pass probability and short-circuiting expected costs of `shortCircuitPassPMF`. -/
theorem shortCircuitPassPMF_spec (L : List (CostedPMF Bool))
    (hfin : ∀ μ ∈ L, HasFiniteCost μ) :
    ShortCircuitPassSpec L := by
  induction L with
  | nil => exact shortCircuitPassPMF_nil_spec
  | cons μ rest ih =>
    have hμ := hfin μ List.mem_cons_self
    have hrest := ih (fun ν hν => hfin ν (List.mem_cons_of_mem _ hν))
    have hq := shortCircuitPassPMF_cons_queries hμ hrest
    have ht := shortCircuitPassPMF_cons_steps hμ hrest
    exact ⟨shortCircuitPassPMF_cons_passProb μ rest hrest, ⟨hq.1, ht.1⟩, hq.2, ht.2⟩

/-! ### 3. Repeated Oracle Cost and Costed `ReciprocalTest` Surrogate (Section 6.3.2) -/

/-- Repeat a costed Boolean oracle `n` times, summing only its oracle queries and time steps. -/
@[expose] noncomputable def repeatOracleCost (𝒪 : CostedPMF Bool) : ℕ → CostedPMF Unit
  | 0 => costPure ()
  | n + 1 =>
    costBind (repeatOracleCost 𝒪 n) fun _ =>
      costMap 0 (fun _ => ()) 𝒪

/-- Exact expected query and step counts for `repeatOracleCost 𝒪 n`. -/
lemma repeatOracleCost_exp (𝒪 : CostedPMF Bool) (hfin : HasFiniteCost 𝒪) (n : ℕ) :
    HasFiniteCost (repeatOracleCost 𝒪 n) ∧
    pmfExpQueries (repeatOracleCost 𝒪 n) = (n : ℝ) * pmfExpQueries 𝒪 ∧
    pmfExpSteps (repeatOracleCost 𝒪 n) = (n : ℝ) * pmfExpSteps 𝒪 := by
  induction n with
  | zero =>
    refine ⟨costPure_hasFiniteCost (), ?_, ?_⟩
    · rw [repeatOracleCost, pmfExpQueries_costPure, Nat.cast_zero, zero_mul]
    · rw [repeatOracleCost, pmfExpSteps_costPure, Nat.cast_zero, zero_mul]
  | succ k ih =>
    rcases ih with ⟨hfk, hqk, htk⟩
    have hm_q := costMap_queries 0 (fun _ : Bool => ()) hfin.summable_queries
    have hm_t := costMap_steps 0 (fun _ : Bool => ()) hfin.summable_steps
    have hq := costBind_queries (repeatOracleCost 𝒪 k) (fun _ => costMap 0 (fun _ => ()) 𝒪)
      hfk.summable_queries (fun _ => hm_q.1)
      ((pmf_toReal_summable _).mul_right _)
    have ht := costBind_steps (repeatOracleCost 𝒪 k) (fun _ => costMap 0 (fun _ => ()) 𝒪)
      hfk.summable_steps (fun _ => hm_t.1)
      ((pmf_toReal_summable _).mul_right _)
    refine ⟨⟨hq.1, ht.1⟩, ?_, ?_⟩
    · rw [repeatOracleCost, hq.2, pmfExp_const, hm_q.2, hqk]
      push_cast; ring
    · rw [repeatOracleCost, ht.2, pmfExp_const, hm_t.2, Nat.cast_zero, add_zero, htk]
      push_cast; ring

/-- Two-point call-count surrogate supported on `{⌊c⌋, ⌊c⌋ + 1}` with exact mean `c`
(for `c ≥ 0`), constructed via `bernoulliPMF`. -/
@[expose] noncomputable def twoPointCallPMF (c : ℝ) (hc0 : 0 ≤ c) : PMF ℕ :=
  let m : ℕ := Nat.floor c
  let frac : ℝ := c - (m : ℝ)
  have hfrac0 : 0 ≤ frac := sub_nonneg.mpr (Nat.floor_le hc0)
  have hfrac1 : frac ≤ 1 := by
    have := Nat.lt_floor_add_one c; dsimp only [frac]; linarith
  (bernoulliPMF frac hfrac0 hfrac1).map (fun b => if b then m + 1 else m)

private lemma twoPointCallPMF_exp (c : ℝ) (hc0 : 0 ≤ c) :
    pmfExp (twoPointCallPMF c hc0) (fun n => (n : ℝ)) = c := by
  set m : ℕ := Nat.floor c
  set frac : ℝ := c - (m : ℝ)
  have hfrac0 : 0 ≤ frac := sub_nonneg.mpr (Nat.floor_le hc0)
  have hfrac1 : frac ≤ 1 := by have := Nat.lt_floor_add_one c; dsimp only [frac]; linarith
  have hdef : twoPointCallPMF c hc0 =
      (bernoulliPMF frac hfrac0 hfrac1).map (fun b => if b then m + 1 else m) := rfl
  rw [hdef, (pmfExp_map_nonneg (bernoulliPMF frac hfrac0 hfrac1) (fun b => if b then m + 1 else m)
    (f := fun n => (n : ℝ)) (fun _ => Nat.cast_nonneg _) Summable.of_finite).2,
    pmfExp_bernoulli hfrac0 hfrac1]
  simp only [Function.comp_apply, ↓reduceIte, Bool.false_eq_true]
  push_cast; dsimp only [frac]; ring

private lemma twoPointCallPMF_summable (c : ℝ) (hc0 : 0 ≤ c) (g : ℕ → ℝ) :
    Summable (fun n => (twoPointCallPMF c hc0 n).toReal * g n) := by
  refine summable_of_ne_finset_zero (s := {Nat.floor c, Nat.floor c + 1}) fun n hn => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  have hzero : twoPointCallPMF c hc0 n = 0 := by
    simp only [twoPointCallPMF, PMF.map_apply]
    rw [tsum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, hn.1, hn.2, add_zero]
  rw [hzero, ENNReal.toReal_zero, zero_mul]

/-- Cost-tracked surrogate for **Algorithm 6** (`ReciprocalTest`, Section 6.3.2,
`alg:samp-reciprocal-test`) lifting **Lemma 6.5** (`lem:samp-reciprocal-test`,
`reciprocalTest_correctness_and_calls`) into the `CostedPMF` framework.

**Modeling disclosure:** This definition does **not** simulate Algorithm 6's random walk on the
oracle `𝒪`. Instead, whenever `B = Pr[𝒪 = false] ≥ exp(-3/10)`, it independently couples the
closed-form target Bernoulli output law `reciprocalTestPMF` (returning `true` with exact
probability `1 / (2 B)`) with the two-point call-count surrogate `twoPointCallPMF` whose mean
equals `c = max 0 (reciprocalTestExpectedCalls B)` (`≤ 3 / B`), charging `n` independent
invocations of `𝒪` via `repeatOracleCost 𝒪 n` plus `10` constant overhead steps. -/
@[expose] noncomputable def reciprocalTestCosted (𝒪 : CostedPMF Bool) : CostedPMF Bool :=
  let B := pmfProb 𝒪 (fun z => z.val = false)
  if hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ B then
    have hB1 : B ≤ 1 := pmfProb_le_one 𝒪 _
    let c : ℝ := max 0 (reciprocalTestExpectedCalls B)
    (reciprocalTestPMF B hBlo hB1).bind fun acc =>
      (twoPointCallPMF c (le_max_left 0 _)).bind fun n =>
        costMap 10 (fun _ => acc) (repeatOracleCost 𝒪 n)
  else
    costPure false

/-- Exact output probability and expected query/step cost specification for the costed
`ReciprocalTest` surrogate `reciprocalTestCosted 𝒪` (lifting **Lemma 6.5**,
`lem:samp-reciprocal-test`). -/
structure ReciprocalTestCostedSpec (𝒪 : CostedPMF Bool) : Prop where
  /-- Exact acceptance probability `1 / (2 * B)` where `B = Pr[𝒪 = false]`. -/
  acceptProb :
    pmfProb (reciprocalTestCosted 𝒪) (fun z => z.val = true) =
      1 / (2 * pmfProb 𝒪 (fun z => z.val = false))
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (reciprocalTestCosted 𝒪)
  /-- Expected oracle queries bounded by `(3 / B) * E[queries(𝒪)]`. -/
  expQueries_le :
    pmfExpQueries (reciprocalTestCosted 𝒪) ≤
      (3 / pmfProb 𝒪 (fun z => z.val = false)) * pmfExpQueries 𝒪
  /-- Expected time steps bounded by `(3 / B) * E[steps(𝒪)] + 10`. -/
  expSteps_le :
    pmfExpSteps (reciprocalTestCosted 𝒪) ≤
      (3 / pmfProb 𝒪 (fun z => z.val = false)) * pmfExpSteps 𝒪 + 10

private lemma reciprocalTestInner_prob (𝒪 : CostedPMF Bool) (c : ℝ) (hc0 : 0 ≤ c) (acc : Bool) :
    pmfProb ((twoPointCallPMF c hc0).bind fun n =>
        costMap 10 (fun _ => acc) (repeatOracleCost 𝒪 n))
      (fun z => z.val = true) = if acc = true then (1 : ℝ) else 0 := by
  rw [pmfProb_bind]
  have hstep : ∀ n : ℕ,
      pmfProb (costMap 10 (fun _ => acc) (repeatOracleCost 𝒪 n)) (fun z => z.val = true) =
        if acc = true then (1 : ℝ) else 0 := fun n => by
    rw [pmfProb_costMap (P := fun b => b = true), pmfProb_eq_pmfExp, pmfExp_const]
  rw [pmfExp_congr _ hstep, pmfExp_const]

private lemma reciprocalTestInner_queries (𝒪 : CostedPMF Bool) (hfin : HasFiniteCost 𝒪)
    (c : ℝ) (hc0 : 0 ≤ c) (acc : Bool) :
    let μ := (twoPointCallPMF c hc0).bind fun n =>
      costMap 10 (fun _ => acc) (repeatOracleCost 𝒪 n)
    Summable (fun z => (μ z).toReal * (z.queries : ℝ)) ∧
    pmfExpQueries μ = c * pmfExpQueries 𝒪 := by
  intro μ
  have hstep : ∀ n : ℕ,
      Summable (fun z =>
        (costMap 10 (fun _ => acc) (repeatOracleCost 𝒪 n) z).toReal * (z.queries : ℝ)) ∧
      pmfExp (costMap 10 (fun _ => acc) (repeatOracleCost 𝒪 n)) (fun z => (z.queries : ℝ)) =
        (n : ℝ) * pmfExpQueries 𝒪 := fun n => by
    have hre := repeatOracleCost_exp 𝒪 hfin n
    have hm := costMap_queries 10 (fun _ => acc) hre.1.summable_queries
    exact ⟨hm.1, by rw [← pmfExpQueries_def, hm.2, hre.2.1]⟩
  have hb := pmfExp_bind_nonneg (twoPointCallPMF c hc0)
    (fun n => costMap 10 (fun _ => acc) (repeatOracleCost 𝒪 n))
    (h := fun z => (z.queries : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun n => (hstep n).1) (twoPointCallPMF_summable c hc0 _)
  refine ⟨hb.1, ?_⟩
  rw [pmfExpQueries_def, hb.2, pmfExp_congr _ (fun n => (hstep n).2),
    pmfExp_mul_right, twoPointCallPMF_exp]

private lemma reciprocalTestInner_steps (𝒪 : CostedPMF Bool) (hfin : HasFiniteCost 𝒪)
    (c : ℝ) (hc0 : 0 ≤ c) (acc : Bool) :
    let μ := (twoPointCallPMF c hc0).bind fun n =>
      costMap 10 (fun _ => acc) (repeatOracleCost 𝒪 n)
    Summable (fun z => (μ z).toReal * (z.steps : ℝ)) ∧
    pmfExpSteps μ = c * pmfExpSteps 𝒪 + 10 := by
  intro μ
  have hstep : ∀ n : ℕ,
      Summable (fun z =>
        (costMap 10 (fun _ => acc) (repeatOracleCost 𝒪 n) z).toReal * (z.steps : ℝ)) ∧
      pmfExp (costMap 10 (fun _ => acc) (repeatOracleCost 𝒪 n)) (fun z => (z.steps : ℝ)) =
        (n : ℝ) * pmfExpSteps 𝒪 + 10 := fun n => by
    have hre := repeatOracleCost_exp 𝒪 hfin n
    have hm := costMap_steps 10 (fun _ => acc) hre.1.summable_steps
    refine ⟨hm.1, ?_⟩
    rw [← pmfExpSteps_def, hm.2, hre.2.2]
    norm_num
  have hb := pmfExp_bind_nonneg (twoPointCallPMF c hc0)
    (fun n => costMap 10 (fun _ => acc) (repeatOracleCost 𝒪 n))
    (h := fun z => (z.steps : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun n => (hstep n).1) (twoPointCallPMF_summable c hc0 _)
  refine ⟨hb.1, ?_⟩
  rw [pmfExpSteps_def, hb.2, pmfExp_congr _ (fun n => (hstep n).2),
    pmfExp_add _ (twoPointCallPMF_summable c hc0 _) (twoPointCallPMF_summable c hc0 _),
    pmfExp_mul_right, pmfExp_const, twoPointCallPMF_exp]

/-- Exact output probability and expected cost bounds for `reciprocalTestCosted` (lifting
**Lemma 6.5**, `lem:samp-reciprocal-test`). -/
theorem reciprocalTestCosted_spec (𝒪 : CostedPMF Bool)
    (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ pmfProb 𝒪 (fun z => z.val = false))
    (hfin : HasFiniteCost 𝒪) :
    ReciprocalTestCostedSpec 𝒪 := by
  set B := pmfProb 𝒪 (fun z => z.val = false) with hB_def
  have hB1 : B ≤ 1 := pmfProb_le_one 𝒪 _
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hBlo
  have hL65 := reciprocalTest_correctness_and_calls hBlo hB1
  set c : ℝ := max 0 (reciprocalTestExpectedCalls B) with hc_def
  have hc0 : 0 ≤ c := le_max_left 0 _
  have hc_le : c ≤ 3 / B := max_le (by positivity) hL65.2
  let innerPMF : Bool → CostedPMF Bool := fun acc =>
    (twoPointCallPMF c hc0).bind fun n => costMap 10 (fun _ => acc) (repeatOracleCost 𝒪 n)
  have hdef : reciprocalTestCosted 𝒪 = (reciprocalTestPMF B hBlo hB1).bind innerPMF := by
    unfold reciprocalTestCosted
    dsimp only
    exact dite_eq_left hBlo
  have hq_acc : ∀ acc : Bool,
      pmfExp (innerPMF acc) (fun z => (z.queries : ℝ)) = c * pmfExpQueries 𝒪 :=
    fun acc => (reciprocalTestInner_queries 𝒪 hfin c hc0 acc).2
  have ht_acc : ∀ acc : Bool,
      pmfExp (innerPMF acc) (fun z => (z.steps : ℝ)) = c * pmfExpSteps 𝒪 + 10 :=
    fun acc => (reciprocalTestInner_steps 𝒪 hfin c hc0 acc).2
  have hq_out := pmfExp_bind_nonneg (reciprocalTestPMF B hBlo hB1) innerPMF
    (h := fun z => (z.queries : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun acc => (reciprocalTestInner_queries 𝒪 hfin c hc0 acc).1) Summable.of_finite
  have ht_out := pmfExp_bind_nonneg (reciprocalTestPMF B hBlo hB1) innerPMF
    (h := fun z => (z.steps : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun acc => (reciprocalTestInner_steps 𝒪 hfin c hc0 acc).1) Summable.of_finite
  refine ⟨?_, ⟨hdef ▸ hq_out.1, hdef ▸ ht_out.1⟩, ?_, ?_⟩
  · rw [← hB_def, hdef, pmfProb_bind,
      pmfExp_congr _ (fun acc => reciprocalTestInner_prob 𝒪 c hc0 acc), pmfExp_bool]
    simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero,
      reciprocalTestPMF_true B hBlo hB1]
  · rw [← hB_def, pmfExpQueries_def, hdef, hq_out.2, pmfExp_congr _ hq_acc, pmfExp_const]
    exact mul_le_mul_of_nonneg_right hc_le (pmfExp_nonneg 𝒪 fun _ => Nat.cast_nonneg _)
  · rw [← hB_def, pmfExpSteps_def, hdef, ht_out.2, pmfExp_congr _ ht_acc, pmfExp_const]
    have hnn : 0 ≤ pmfExpSteps 𝒪 := pmfExp_nonneg 𝒪 fun _ => Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_right hc_le hnn]

end CostedOracles

end Papers.arxiv_2608_08616
