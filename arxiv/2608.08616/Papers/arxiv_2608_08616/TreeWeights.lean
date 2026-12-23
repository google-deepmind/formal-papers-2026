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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3.1: Neighborhood Assignment and Short-Circuit Tests

This module re-exports `Papers.arxiv_2608_08616.TreeWeightsCore` (tree-weight bounds and moments
under **Condition 1.1** and shared quadratic half-series bound `sum_sq_mul_half_pow_Icc_le`).
It also supplies the following Section 6.3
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
  (List.finRange (nbrTwoList Φ 𝒞 c₀ T).length).reverse.filter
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
  have hnodup : (assignedNbrTwo Φ 𝒞 c₀ T c).Nodup :=
      (List.nodup_reverse.mpr (List.nodup_finRange _)).filter _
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

end CostedOracles

end Papers.arxiv_2608_08616
