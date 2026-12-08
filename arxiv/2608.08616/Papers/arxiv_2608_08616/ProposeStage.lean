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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3 (Stages 2 & 3 of Algorithm 5 `Propose`)

This module factors out the per-tree Stage 2 (assigned `ReciprocalTest(𝒪_{T, c})`) and
Stage 3 (final parity checks) continuation `proposeStage23PMF` of Algorithm 5 (`Propose`),
proving its exact acceptance probability and short-circuiting expected query/step bounds
parameterized by recursive child proposal distributions.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

private lemma mem_twoTrees_iff {V : Type*} {Q : V → Type*} {C : Type*}
    [DecidableEq V] (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔
      T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [CSPFormula.twoTrees]

private lemma prod_map_sort {α β : Type*} [LinearOrder α] [CommMonoid β]
    (s : Finset α) (f : α → β) :
    ((s.sort (· ≤ ·)).map f).prod = ∏ x ∈ s, f x := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl

private lemma list_prod_pmfProb_nonneg (L : List (CostedPMF Bool)) :
    0 ≤ (L.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod :=
  List.prod_nonneg fun _ hx => by
    rcases List.mem_map.mp hx with ⟨μ, _, rfl⟩
    exact pmfProb_nonneg _ _

private lemma list_prod_pmfProb_le_one (L : List (CostedPMF Bool)) :
    (L.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons μ rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (mul_le_of_le_one_right (pmfProb_nonneg _ _) ih).trans (pmfProb_le_one _ _)

private lemma pmfProb_map {α β : Type*} (μ : PMF α) (g : α → β) (P : β → Prop) :
    pmfProb (μ.map g) P = pmfProb μ (fun x => P (g x)) := by
  classical
  unfold pmfProb
  rw [(pmfExp_map_nonneg μ g (f := fun y => if P y then (1 : ℝ) else 0)
    (fun _ => by split_ifs <;> norm_num)
    (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun x => by have := pmf_toReal_nonneg μ x; split_ifs <;> linarith)
      (pmf_toReal_summable μ))).2]
  unfold pmfExp
  refine tsum_congr fun x => by by_cases hx : P (g x) <;> simp [hx]

section ProposeStage23

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]

omit [∀ v, DecidableEq (Q v)] [Finite C] in
/-- Stages 2 and 3 of Algorithm 5 (`Propose`) for a fixed tentative $2$-tree `T ∈ 𝔗_{𝒟, c₀}`,
parameterized by the recursive child proposal distributions `childRaw`. -/
@[expose] noncomputable def proposeStage23PMF (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C)
    (T : Finset C)
    (childRaw : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C))) :
    CostedPMF (Option (Finset C)) :=
  let prepSteps : ℕ := (Φ.maxDepDeg 𝒟 + 1) ^ 2 * T.card
  let childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)) := fun i =>
    addCost 0 prepSteps (childRaw i)
  let stage2List : List (CostedPMF Bool) := (T.sort (· ≤ ·)).map fun c =>
    let chk1 : List (CostedPMF Bool) := [halfLocalSatPMF Φ c]
    let chk2 : List (CostedPMF Bool) :=
      ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map (localSatCheckPMF Φ)
    let chk3 : List (CostedPMF Bool) :=
      (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i => twoPropCheckPMF (childProp i))
    costMap 0 Bool.not (reciprocalTestCosted (shortCircuitPassPMF (chk1 ++ chk2 ++ chk3)))
  let stage3List : List (CostedPMF Bool) :=
    (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).map (fun i => finalCheckPMF (childProp i))
  costBind (shortCircuitPassPMF (stage2List ++ stage3List)) fun failed =>
    if failed then costPure none else costPure (some T)

private lemma proposeStage23_child_spec (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (childRaw : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (i : Fin (nbrTwoList Φ 𝒟 c₀ T).length)
    (hchild_i :
      let 𝒟ᵢ := nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)
      let dᵢ := (nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2
      (∀ S : Finset C,
        pmfProb (childRaw i) (fun s => s.1 = some S) =
          if S ∈ Φ.twoTrees 𝒟ᵢ dᵢ then treeWeight Φ 𝒟ᵢ dᵢ S else 0) ∧
      Summable (fun z => (childRaw i z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries (childRaw i) ≤ 200 ∧
      Summable (fun z => (childRaw i z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps (childRaw i) ≤ 1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) :
    let prepSteps : ℕ := (Φ.maxDepDeg 𝒟 + 1) ^ 2 * T.card
    let μ := addCost 0 prepSteps (childRaw i)
    let 𝒟ᵢ := nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)
    let dᵢ := (nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2
    let W_ev := ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S
    let r_i := Φ.marginalViolProb 𝒟ᵢ dᵢ
    pmfProb μ (fun z => isNonemptyEven z.1 = true) = W_ev ∧
    pmfProb μ (fun z => z.1 ≠ none) ≤ 2.4 * p ∧
    pmfProb (twoPropCheckPMF μ) (fun z => z.1 = false) = (1 - r_i) * (1 - W_ev) ∧
    1 - 1.2 * p ≤ (1 - r_i) * (1 - W_ev) ∧
    Summable (fun z => (μ z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries μ ≤ 200 ∧
    Summable (fun z => (μ z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps μ ≤ 1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
      ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) := by
  classical
  intro prepSteps μ 𝒟ᵢ dᵢ W_ev r_i
  have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
  have hpos : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono hℰ)
  have hprep_le : (prepSteps : ℝ) ≤ ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) := by
    have hmaxD : Φ.maxDepDeg 𝒟 ≤ D := Finset.sup_le fun c hcC => hLLL.depDeg_le c hcC
    have h1 : (Φ.maxDepDeg 𝒟 + 1) ^ 2 * T.card ≤ (D + 1) ^ 2 * T.card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right hmaxD 1) 2)
    have h2 : ((prepSteps : ℕ) : ℝ) ≤ (((D + 1) ^ 2 * T.card : ℕ) : ℝ) := Nat.cast_le.mpr h1
    simpa using h2
  have h𝒟ᵢ_sub : 𝒟ᵢ ⊆ 𝒟 :=
    (nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 (i.1 + 1)).trans (Finset.erase_subset _ _)
  have hdᵢ_mem : dᵢ ∈ 𝒟ᵢ := nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i
  rcases hchild_i with ⟨hlaw_i, hqs_i, hq_i, hts_i, ht_i⟩
  let μᵢ := childRaw i
  have hwb := sum_treeWeight_bounds Φ (hLLL.mono h𝒟ᵢ_sub) hD (c₀ := dᵢ)
  have hbal := sum_odd_sub_even_treeWeight Φ hdᵢ_mem (fun ℰ hℰ => hpos ℰ (hℰ.trans h𝒟ᵢ_sub))
  have hprob_add : ∀ P : Option (Finset C) → Prop,
      pmfProb μ (fun z => P z.1) = pmfProb μᵢ (fun z => P z.1) := fun P => by
    unfold pmfProb μ addCost
    exact (pmfExp_map_nonneg μᵢ _ (fun _ => by split_ifs <;> norm_num)
      (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun x => by have := pmf_toReal_nonneg μᵢ x; split_ifs <;> linarith)
        (pmf_toReal_summable _))).2
  have hlaw_i' : ∀ S : Finset C,
      pmfProb μᵢ (fun s => s.1 = some S) =
        if S ∈ Φ.twoTrees 𝒟ᵢ dᵢ then treeWeight Φ 𝒟ᵢ dᵢ S else 0 := hlaw_i
  have hWev_eq : pmfProb μᵢ (fun z => isNonemptyEven z.1 = true) = W_ev := by
    have hsum_ev : pmfProb μᵢ (fun z => isNonemptyEven z.1 = true) =
        ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card),
          pmfProb μᵢ (fun z => z.1 = some S) := by
      unfold pmfProb pmfExp; dsimp only
      refine Eq.trans ?_ (Summable.tsum_finsetSum fun S _ =>
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun x => by have := pmf_toReal_nonneg μᵢ x; split_ifs <;> linarith)
          (pmf_toReal_summable μᵢ))
      refine tsum_congr fun ⟨opt, q, t⟩ => ?_
      cases opt with
      | none => simp [isNonemptyEven]
      | some S =>
        by_cases hS : S ∈ Φ.twoTrees 𝒟ᵢ dᵢ
        · by_cases hev : Even S.card
          · rw [Finset.sum_eq_single S]
            · simp [isNonemptyEven, hev]
            · intro S' _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨hS, hev⟩) h
          · rw [Finset.sum_eq_zero]
            · simp [isNonemptyEven, hev]
            · intro S' hS'
              have hne : S ≠ S' := fun hEq => hev (hEq ▸ (Finset.mem_filter.mp hS').2)
              simp [hne]
        · have hz0 : (μᵢ (some S, q, t)).toReal = 0 := by
            have hp0' := hlaw_i' S; simp only [hS, ↓reduceIte] at hp0'
            by_contra hne
            have hz_pos : 0 < (μᵢ (some S, q, t)).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
            have hle : (μᵢ (some S, q, t)).toReal ≤ pmfProb μᵢ (fun w => w.1 = some S) := by
              unfold pmfProb pmfExp
              have hs : Summable (fun w => (μᵢ w).toReal * if w.1 = some S then (1 : ℝ) else 0) :=
                Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
                  (fun x => by have := pmf_toReal_nonneg μᵢ x; split_ifs <;> linarith)
                  (pmf_toReal_summable μᵢ)
              simpa using hs.le_tsum (some S, q, t) (fun _ _ => by split_ifs <;> positivity)
            linarith
          simp [hz0]
    rw [hsum_ev]; refine Finset.sum_congr rfl fun S hS => by
      rw [hlaw_i' S]; simp only [(Finset.mem_filter.mp hS).1, ↓reduceIte]
  have hWne_eq : pmfProb μᵢ (fun z => z.1 ≠ none) =
      ∑ S ∈ Φ.twoTrees 𝒟ᵢ dᵢ, treeWeight Φ 𝒟ᵢ dᵢ S := by
    have hsum_ne : pmfProb μᵢ (fun z => z.1 ≠ none) =
        ∑ S ∈ Φ.twoTrees 𝒟ᵢ dᵢ, pmfProb μᵢ (fun z => z.1 = some S) := by
      unfold pmfProb pmfExp; dsimp only
      refine Eq.trans ?_ (Summable.tsum_finsetSum fun S _ =>
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun x => by have := pmf_toReal_nonneg μᵢ x; split_ifs <;> linarith)
          (pmf_toReal_summable μᵢ))
      refine tsum_congr fun ⟨opt, q, t⟩ => ?_
      cases opt with
      | none => simp
      | some S =>
        by_cases hS : S ∈ Φ.twoTrees 𝒟ᵢ dᵢ
        · rw [Finset.sum_eq_single S]
          · simp
          · intro S' _ hne; simp [hne.symm]
          · intro h; exact absurd hS h
        · have hz0 : (μᵢ (some S, q, t)).toReal = 0 := by
            have hp0' := hlaw_i' S; simp only [hS, ↓reduceIte] at hp0'
            by_contra hne
            have hz_pos : 0 < (μᵢ (some S, q, t)).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
            have hle : (μᵢ (some S, q, t)).toReal ≤ pmfProb μᵢ (fun w => w.1 = some S) := by
              unfold pmfProb pmfExp
              have hs : Summable (fun w => (μᵢ w).toReal * if w.1 = some S then (1 : ℝ) else 0) :=
                Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
                  (fun x => by have := pmf_toReal_nonneg μᵢ x; split_ifs <;> linarith)
                  (pmf_toReal_summable μᵢ)
              simpa using hs.le_tsum (some S, q, t) (fun _ _ => by split_ifs <;> positivity)
            linarith
          simp [hz0]
    rw [hsum_ne]; refine Finset.sum_congr rfl fun S hS => by
      rw [hlaw_i' S]; simp only [hS, ↓reduceIte]
  have hWodd_eq : pmfProb μ (fun z => z.1 ≠ none) -
      pmfProb μ (fun z => isNonemptyEven z.1 = true) =
      ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Odd S.card), treeWeight Φ 𝒟ᵢ dᵢ S := by
    rw [hprob_add (fun opt => opt ≠ none), hprob_add (fun opt => isNonemptyEven opt = true),
      hWne_eq, hWev_eq]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Φ.twoTrees 𝒟ᵢ dᵢ) (fun S => Even S.card)
      (f := treeWeight Φ 𝒟ᵢ dᵢ)).symm
    have hodd_f : (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => ¬Even S.card) =
        (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Odd S.card) := by
      ext S; simp [Nat.not_even_iff_odd]
    rw [hodd_f] at hpart; dsimp [W_ev]; linarith
  have hq_add := pmfExp_map_nonneg μᵢ (fun z => (z.1, z.2.1 + 0, z.2.2 + prepSteps))
    (f := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) (by simpa using hqs_i)
  have ht_in : Summable (fun z => (μᵢ z).toReal * ((z.2.2 + prepSteps : ℕ) : ℝ)) := by
    have : (fun z => (μᵢ z).toReal * ((z.2.2 + prepSteps : ℕ) : ℝ)) =
        fun z => (μᵢ z).toReal * (z.2.2 : ℝ) + (prepSteps : ℝ) * (μᵢ z).toReal := by
      ext z; push_cast; ring
    rw [this]; exact hts_i.add ((pmf_toReal_summable _).mul_left _)
  have ht_add := pmfExp_map_nonneg μᵢ (fun z => (z.1, z.2.1 + 0, z.2.2 + prepSteps))
    (f := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) ht_in
  have h2p := twoPropCheckPMF_spec μ hq_add.1 ht_add.1
  refine ⟨by rw [hprob_add (fun opt => isNonemptyEven opt = true), hWev_eq],
    by rw [hprob_add (fun opt => opt ≠ none), hWne_eq]; exact hwb.2.2.1,
    ?_, ?_, hq_add.1, ?_, ht_add.1, ?_⟩
  · rw [h2p.1, hWodd_eq, hprob_add (fun opt => isNonemptyEven opt = true), hWev_eq, hbal]
  · have hWev0 : 0 ≤ W_ev := Finset.sum_nonneg fun S hS =>
      (treeWeight_le_pow Φ (hLLL.mono h𝒟ᵢ_sub) hD (Finset.mem_filter.mp hS).1).1
    have hr0 : 0 ≤ r_i := (Φ.marginalViolProb_bounds (hLLL.mono h𝒟ᵢ_sub) hdᵢ_mem).1
    have h1 : (1 - r_i) * (1 - W_ev) =
        1 - (∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Odd S.card), treeWeight Φ 𝒟ᵢ dᵢ S) +
          W_ev * r_i := by dsimp [W_ev, r_i]; linarith [hbal]
    have hmul0 : 0 ≤ W_ev * r_i := mul_nonneg hWev0 hr0
    linarith [hwb.2.1]
  · unfold pmfExpQueries μ addCost; rw [hq_add.2]; unfold pmfExp
    simp only [Function.comp_apply, add_zero]; exact hq_i
  · unfold pmfExpSteps μ addCost; rw [ht_add.2]; unfold pmfExp
    simp only [Function.comp_apply]
    have : (fun z => (μᵢ z).toReal * ((z.2.2 + prepSteps : ℕ) : ℝ)) =
        fun z => (μᵢ z).toReal * (z.2.2 : ℝ) + (prepSteps : ℝ) * (μᵢ z).toReal := by
      ext z; push_cast; ring
    rw [this, hts_i.tsum_add ((pmf_toReal_summable _).mul_left _), tsum_mul_left,
      pmf_toReal_tsum, mul_one]
    change pmfExpSteps μᵢ + (prepSteps : ℝ) ≤ _
    linarith

omit [Finite C] in
private lemma proposeStage23_oracle_prob (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      let 𝒟ᵢ := nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)
      let dᵢ := (nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2
      let W_ev := ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S
      let r_i := Φ.marginalViolProb 𝒟ᵢ dᵢ
      pmfProb (childProp i) (fun z => isNonemptyEven z.1 = true) = W_ev ∧
      pmfProb (childProp i) (fun z => z.1 ≠ none) ≤ 2.4 * p ∧
      pmfProb (twoPropCheckPMF (childProp i)) (fun z => z.1 = false) = (1 - r_i) * (1 - W_ev) ∧
      1 - 1.2 * p ≤ (1 - r_i) * (1 - W_ev) ∧
      Summable (fun z => (childProp i z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries (childProp i) ≤ 200 ∧
      Summable (fun z => (childProp i z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps (childProp i) ≤ 1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
        ((D : ℝ) + 1) ^ 2 * (T.card : ℝ))
    (c : C) (hcT : c ∈ T) :
    let 𝒪 := shortCircuitPassPMF ([halfLocalSatPMF Φ c] ++
      ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map (localSatCheckPMF Φ) ++
      (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i => twoPropCheckPMF (childProp i)))
    let B_c := pmfProb 𝒪 (fun z => z.1 = false)
    let W_ev : Fin (nbrTwoList Φ 𝒟 c₀ T).length → ℝ := fun i =>
      ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
        treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S
    let r_i : Fin (nbrTwoList Φ 𝒟 c₀ T).length → ℝ := fun i =>
      Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
    B_c = (1 + Φ.violProb c)⁻¹ *
      (∏ b ∈ assignedRejected Φ 𝒟 c₀ T c, (1 - Φ.violProb b) / (1 + Φ.violProb b)) *
      (∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset, (1 - r_i i) * (1 - W_ev i)) ∧
    Real.exp (-(3 / 10 : ℝ)) ≤ B_c := by
  classical
  intro 𝒪 B_c W_ev r_i
  let Γ : ℝ := ((D : ℝ) + 1) ^ 2
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨hpΓ, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  change p * Γ < 1 / 10.87 at hpΓ
  have h1m12p : 0 < 1 - 1.2 * p := by linarith [hp_lt]
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
  let L1 : List (CostedPMF Bool) := [halfLocalSatPMF Φ c]
  let L2 : List (CostedPMF Bool) :=
    ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map (localSatCheckPMF Φ)
  let L3 : List (CostedPMF Bool) :=
    (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i => twoPropCheckPMF (childProp i))
  have hfin_all : ∀ μ ∈ L1 ++ L2 ++ L3,
      Summable (fun z => (μ z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (μ z).toReal * (z.2.2 : ℝ)) := by
    intro μ hμ
    rcases List.mem_append.mp hμ with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rw [List.mem_singleton.mp h1]
        exact ⟨(halfLocalSatPMF_spec Φ c).2.1, (halfLocalSatPMF_spec Φ c).2.2.2.1⟩
      · rcases List.mem_map.mp h2 with ⟨b, _, rfl⟩
        exact ⟨(localSatCheckPMF_spec Φ b).2.1, (localSatCheckPMF_spec Φ b).2.2.2.1⟩
    · rcases List.mem_map.mp h3 with ⟨i, _, rfl⟩
      have h2p := twoPropCheckPMF_spec (childProp i)
        (hchild i).2.2.2.2.1 (hchild i).2.2.2.2.2.2.1
      exact ⟨h2p.2.1, h2p.2.2.2.1⟩
  have hsc := shortCircuitPassPMF_spec (L1 ++ L2 ++ L3) hfin_all
  have hBc_eq : B_c = (1 + Φ.violProb c)⁻¹ *
      (∏ b ∈ assignedRejected Φ 𝒟 c₀ T c, (1 - Φ.violProb b) / (1 + Φ.violProb b)) *
      (∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset, (1 - r_i i) * (1 - W_ev i)) := by
    change pmfProb (shortCircuitPassPMF (L1 ++ L2 ++ L3)) (fun z => z.1 = false) = _
    rw [hsc.1, List.map_append, List.map_append, List.prod_append, List.prod_append]
    congr 1
    · congr 1
      · simp [L1, (halfLocalSatPMF_spec Φ c).1]
      · simp only [L2, List.map_map]
        have hm : ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map
            ((fun μ => pmfProb μ (fun z => z.1 = false)) ∘ localSatCheckPMF Φ) =
            ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map
              (fun b => (1 - Φ.violProb b) / (1 + Φ.violProb b)) :=
          List.map_congr_left fun b _ => (localSatCheckPMF_spec Φ b).1
        rw [hm]
        exact prod_map_sort _ _
    · simp only [L3, List.map_map]
      have hm : (assignedNbrTwo Φ 𝒟 c₀ T c).map
          ((fun μ => pmfProb μ (fun z => z.1 = false)) ∘
            fun i => twoPropCheckPMF (childProp i)) =
          (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i => (1 - r_i i) * (1 - W_ev i)) :=
        List.map_congr_left fun i _ => (hchild i).2.2.1
      rw [hm]
      exact (List.prod_toFinset _ ((List.nodup_finRange _).filter _)).symm
  have hR_sub : assignedRejected Φ 𝒟 c₀ T c ⊆ 𝒟 :=
    (Finset.filter_subset _ _).trans
      (canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1).2.2.1
  have hpc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  have hfacR_pos : ∀ b ∈ assignedRejected Φ 𝒟 c₀ T c,
      0 < (1 - Φ.violProb b) / (1 + Φ.violProb b) := fun b hb => by
    have hpb := hLLL.violProb_le b (hR_sub hb)
    have hpb0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
    exact div_pos (by linarith [hp_lt]) (by linarith)
  have hprodR_pos :
      0 < ∏ b ∈ assignedRejected Φ 𝒟 c₀ T c, (1 - Φ.violProb b) / (1 + Φ.violProb b) :=
    Finset.prod_pos hfacR_pos
  have hprodD_pos :
      0 < ∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset, (1 - r_i i) * (1 - W_ev i) :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le h1m12p (hchild i).2.2.2.1
  have hBc_pos : 0 < B_c := by
    rw [hBc_eq]
    exact mul_pos (mul_pos (inv_pos.mpr (by linarith)) hprodR_pos) hprodD_pos
  refine ⟨hBc_eq, ?_⟩
  rw [← Real.exp_log hBc_pos]
  refine Real.exp_le_exp.mpr ?_
  suffices hneg : -Real.log B_c ≤ 3 / 10 by linarith
  rw [hBc_eq, Real.log_mul (mul_ne_zero (by positivity) (ne_of_gt hprodR_pos))
      (ne_of_gt hprodD_pos),
    Real.log_mul (by positivity) (ne_of_gt hprodR_pos), Real.log_inv,
    Real.log_prod (fun b hb => ne_of_gt (hfacR_pos b hb)),
    Real.log_prod (fun i _ => ne_of_gt (lt_of_lt_of_le h1m12p (hchild i).2.2.2.1))]
  have h1 : Real.log (1 + Φ.violProb c) ≤ p := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + Φ.violProb c)
    linarith [hLLL.violProb_le c (hT'.1 hcT)]
  have h2 : -∑ b ∈ assignedRejected Φ 𝒟 c₀ T c,
        Real.log ((1 - Φ.violProb b) / (1 + Φ.violProb b)) ≤
      (D : ℝ) ^ 2 * (2.023 * p) := by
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
      _ = ((assignedRejected Φ 𝒟 c₀ T c).card : ℝ) * (2.023 * p) := by simp
      _ ≤ (D : ℝ) ^ 2 * (2.023 * p) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_assignedRejected_le Φ hLLL.depDeg_le hT c)
            (by linarith)
  have h3 : -∑ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset,
        Real.log ((1 - r_i i) * (1 - W_ev i)) ≤ Γ * (1.236 * p) := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset,
          -Real.log ((1 - r_i i) * (1 - W_ev i))
        ≤ ∑ _i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset, (1.236 * p) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hle : Real.log (1 - 1.2 * p) ≤ Real.log ((1 - r_i i) * (1 - W_ev i)) :=
            Real.log_le_log h1m12p (hchild i).2.2.2.1
          have hnl :=
            neg_log_one_sub_le_add_sq (u := 1.2 * p) (by linarith) (by linarith [hp_lt])
          have hsq : (1.2 * p) ^ 2 ≤ 0.036 * p := by
            rw [sq]
            have hmul := mul_le_mul (le_refl (1.2 * p))
              (by linarith [hp_lt] : 1.2 * p ≤ 0.03) (by linarith) (by linarith)
            linarith
          linarith
      _ = (((assignedNbrTwo Φ 𝒟 c₀ T c).toFinset).card : ℝ) * (1.236 * p) := by simp
      _ ≤ Γ * (1.236 * p) := by
          have hcard_le : ((assignedNbrTwo Φ 𝒟 c₀ T c).toFinset.card : ℝ) ≤ Γ := by
            have hnd : (assignedNbrTwo Φ 𝒟 c₀ T c).Nodup := (List.nodup_finRange _).filter _
            rw [List.toFinset_card_of_nodup hnd]
            have hnat := length_assignedNbrTwo_le Φ hLLL.depDeg_le (T := T) (c₀ := c₀) c
            have : ((assignedNbrTwo Φ 𝒟 c₀ T c).length : ℝ) ≤ (((D + 1) ^ 2 : ℕ) : ℝ) :=
              Nat.cast_le.mpr hnat
            simpa [Γ] using this
          exact mul_le_mul_of_nonneg_right hcard_le (by linarith)
  have hcomb : p + (D : ℝ) ^ 2 * (2.023 * p) ≤ Γ * (2.023 * p) := by
    have hcoef : 1 + 2.023 * (D : ℝ) ^ 2 ≤ 2.023 * Γ := by
      have hΓsq : Γ = (D : ℝ) ^ 2 + 2 * (D : ℝ) + 1 := by dsimp [Γ]; ring
      linarith [hD_ge]
    have hmul := mul_le_mul_of_nonneg_right hcoef hp0
    linarith
  have htot : Γ * (2.023 * p) + Γ * (1.236 * p) = 3.259 * (p * Γ) := by ring
  linarith [hpΓ, h1, h2, h3, hcomb, htot]

omit [Finite C] in
private lemma proposeStage23_oracle_spec (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (childProp : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      let 𝒟ᵢ := nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)
      let dᵢ := (nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2
      let W_ev := ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S
      let r_i := Φ.marginalViolProb 𝒟ᵢ dᵢ
      pmfProb (childProp i) (fun z => isNonemptyEven z.1 = true) = W_ev ∧
      pmfProb (childProp i) (fun z => z.1 ≠ none) ≤ 2.4 * p ∧
      pmfProb (twoPropCheckPMF (childProp i)) (fun z => z.1 = false) = (1 - r_i) * (1 - W_ev) ∧
      1 - 1.2 * p ≤ (1 - r_i) * (1 - W_ev) ∧
      Summable (fun z => (childProp i z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries (childProp i) ≤ 200 ∧
      Summable (fun z => (childProp i z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps (childProp i) ≤ 1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
        ((D : ℝ) + 1) ^ 2 * (T.card : ℝ))
    (c : C) (hcT : c ∈ T) :
    let Γ : ℝ := ((D : ℝ) + 1) ^ 2
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    let T_bound : ℝ := 1000 * ((k : ℝ) + 1) * Γ
    let 𝒪 := shortCircuitPassPMF ([halfLocalSatPMF Φ c] ++
      ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map (localSatCheckPMF Φ) ++
      (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i => twoPropCheckPMF (childProp i)))
    let B_c := pmfProb 𝒪 (fun z => z.1 = false)
    let W_ev : Fin (nbrTwoList Φ 𝒟 c₀ T).length → ℝ := fun i =>
      ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
        treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S
    let r_i : Fin (nbrTwoList Φ 𝒟 c₀ T).length → ℝ := fun i =>
      Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
    B_c = (1 + Φ.violProb c)⁻¹ *
      (∏ b ∈ assignedRejected Φ 𝒟 c₀ T c, (1 - Φ.violProb b) / (1 + Φ.violProb b)) *
      (∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset, (1 - r_i i) * (1 - W_ev i)) ∧
    Real.exp (-(3 / 10 : ℝ)) ≤ B_c ∧
    Summable (fun z => (𝒪 z).toReal * (z.2.1 : ℝ)) ∧
    (3 / B_c) * pmfExpQueries 𝒪 ≤ 10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200 ∧
    Summable (fun z => (𝒪 z).toReal * (z.2.2 : ℝ)) ∧
    (3 / B_c) * pmfExpSteps 𝒪 + 10 ≤
      25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1) := by
  classical
  intro Γ H T_bound 𝒪 B_c W_ev r_i
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith [hp_lt]
  have hH_eq : H = ((1 - 1.2 * p) ^ ((D + 1) ^ 2))⁻¹ := by
    dsimp [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have hH_pos : 0 < H := by rw [hH_eq]; positivity
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hΓ_ge : (4 : ℝ) ≤ Γ := by dsimp [Γ]; nlinarith
  have hΓ0 : 0 ≤ Γ := by linarith
  have hTb0 : 0 ≤ T_bound := by dsimp [T_bound]; positivity
  let L1 : List (CostedPMF Bool) := [halfLocalSatPMF Φ c]
  let L2 : List (CostedPMF Bool) :=
    ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map (localSatCheckPMF Φ)
  let L3 : List (CostedPMF Bool) :=
    (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i => twoPropCheckPMF (childProp i))
  have hfin_all : ∀ μ ∈ L1 ++ L2 ++ L3,
      Summable (fun z => (μ z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (μ z).toReal * (z.2.2 : ℝ)) := by
    intro μ hμ
    rcases List.mem_append.mp hμ with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rw [List.mem_singleton.mp h1]
        exact ⟨(halfLocalSatPMF_spec Φ c).2.1, (halfLocalSatPMF_spec Φ c).2.2.2.1⟩
      · rcases List.mem_map.mp h2 with ⟨b, _, rfl⟩
        exact ⟨(localSatCheckPMF_spec Φ b).2.1, (localSatCheckPMF_spec Φ b).2.2.2.1⟩
    · rcases List.mem_map.mp h3 with ⟨i, _, rfl⟩
      have h2p := twoPropCheckPMF_spec (childProp i)
        (hchild i).2.2.2.2.1 (hchild i).2.2.2.2.2.2.1
      exact ⟨h2p.2.1, h2p.2.2.2.1⟩
  have hsc := shortCircuitPassPMF_spec (L1 ++ L2 ++ L3) hfin_all
  obtain ⟨hBc_eq, hBlo⟩ := proposeStage23_oracle_prob Φ hLLL hD hT childProp hchild c hcT
  have hBc_pos : 0 < B_c := lt_of_lt_of_le (Real.exp_pos _) hBlo
  have hBc_gt : (7 / 10 : ℝ) < B_c := by
    have hexp : (7 / 10 : ℝ) < Real.exp (-(3 / 10 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(3 / 10 : ℝ) ≠ 0)]
    linarith
  have hprefix_L3 : ∀ (j : Fin (L1 ++ L2 ++ L3).length),
      L1.length + L2.length ≤ j.1 →
      (((L1 ++ L2 ++ L3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod ≤
        B_c * H := by
    intro j hj
    have hfull : B_c =
        (((L1 ++ L2 ++ L3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
        (((L1 ++ L2 ++ L3).drop j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod := by
      change pmfProb (shortCircuitPassPMF (L1 ++ L2 ++ L3)) _ = _
      rw [hsc.1, ← List.prod_append, ← List.map_append, List.take_append_drop]
    have hdrop_ge : (1 - 1.2 * p) ^ ((D + 1) ^ 2) ≤
        (((L1 ++ L2 ++ L3).drop j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod := by
      have hdrop_eq : (L1 ++ L2 ++ L3).drop j.1 = L3.drop (j.1 - (L1.length + L2.length)) := by
        have hle : (L1 ++ L2).length ≤ j.1 := by rw [List.length_append]; exact hj
        rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]
        exact congrArg (fun n => L3.drop (j.1 - n)) List.length_append
      rw [hdrop_eq]
      have hlen_le : (L3.drop (j.1 - (L1.length + L2.length))).length ≤ (D + 1) ^ 2 := by
        calc (L3.drop _).length ≤ L3.length := by rw [List.length_drop]; exact Nat.sub_le _ _
          _ = (assignedNbrTwo Φ 𝒟 c₀ T c).length := by simp [L3]
          _ ≤ (D + 1) ^ 2 := length_assignedNbrTwo_le Φ hLLL.depDeg_le c
      have hge1 : (1 - 1.2 * p) ^ (L3.drop (j.1 - (L1.length + L2.length))).length ≤
          ((L3.drop (j.1 - (L1.length + L2.length))).map
            (fun μ => pmfProb μ (fun z => z.1 = false))).prod := by
        have hmem_ge : ∀ μ ∈ L3.drop (j.1 - (L1.length + L2.length)),
            1 - 1.2 * p ≤ pmfProb μ (fun z => z.1 = false) := fun μ hμ => by
          rcases List.mem_map.mp (List.mem_of_mem_drop hμ) with ⟨i, _, rfl⟩
          rw [(hchild i).2.2.1]; exact (hchild i).2.2.2.1
        generalize L3.drop (j.1 - (L1.length + L2.length)) = L' at hmem_ge ⊢
        induction L' with
        | nil => simp
        | cons a tl ih =>
          simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
          exact mul_le_mul (hmem_ge a List.mem_cons_self)
            (ih fun μ hμ => hmem_ge μ (List.mem_cons_of_mem _ hμ))
            (pow_nonneg h1m12p.le _) (pmfProb_nonneg _ _)
      exact (pow_le_pow_of_le_one h1m12p.le (by linarith) hlen_le).trans hge1
    rw [hH_eq, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1m12p _), hfull]
    exact mul_le_mul_of_nonneg_left hdrop_ge (list_prod_pmfProb_nonneg _)
  have hprefix_le1 : ∀ j : Fin (L1 ++ L2 ++ L3).length,
      (((L1 ++ L2 ++ L3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod ≤ 1 :=
    fun _ => list_prod_pmfProb_le_one _
  have hL1_len : (L1.length : ℝ) = 1 := by simp [L1]
  have hL2_len : (L2.length : ℝ) ≤ (D : ℝ) ^ 2 := by
    simp only [L2, List.length_map, Finset.length_sort]
    exact_mod_cast card_assignedRejected_le Φ hLLL.depDeg_le hT c
  have hL3_len : (L3.length : ℝ) ≤ Γ := by
    simp only [L3, List.length_map]
    have h1 : ((assignedNbrTwo Φ 𝒟 c₀ T c).length : ℝ) ≤ (((D + 1) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (length_assignedNbrTwo_le Φ hLLL.depDeg_le c)
    simpa [Γ] using h1
  have hcard12 : ((Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
      j.1 < L1.length + L2.length)).card : ℝ) ≤ 1 + (D : ℝ) ^ 2 := by
    have hle : (Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
        j.1 < L1.length + L2.length)).card ≤ L1.length + L2.length := by
      calc _ ≤ (Finset.range (L1.length + L2.length)).card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h => Fin.ext h)
        _ = L1.length + L2.length := Finset.card_range _
    have hcast : ((Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
        j.1 < L1.length + L2.length)).card : ℝ) ≤ (L1.length : ℝ) + (L2.length : ℝ) := by
      exact_mod_cast hle
    linarith
  have hcard3 : ((Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
      ¬j.1 < L1.length + L2.length)).card : ℝ) ≤ Γ := by
    have hle : (Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
        ¬j.1 < L1.length + L2.length)).card ≤ L3.length := by
      calc _ ≤ (Finset.range L3.length).card := by
            refine Finset.card_le_card_of_injOn (fun j => j.1 - (L1.length + L2.length))
              (fun j hj => by
                have hge := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
                have hlt := j.2; simp only [List.length_append] at hlt
                dsimp only; exact Finset.mem_range.mpr (by omega))
              (fun j₁ h₁ j₂ h₂ heq => by
                have hge1 := Nat.le_of_not_lt (Finset.mem_filter.mp h₁).2
                have hge2 := Nat.le_of_not_lt (Finset.mem_filter.mp h₂).2
                dsimp only at heq; exact Fin.ext (by omega))
        _ = L3.length := Finset.card_range _
    exact (Nat.cast_le.mpr hle).trans hL3_len
  refine ⟨hBc_eq, hBlo, hsc.2.1, ?_, hsc.2.2.1, ?_⟩
  · -- Query bound
    rw [show pmfExpQueries 𝒪 = _ from hsc.2.2.2.1]
    have hsum_le : ∑ j : Fin (L1 ++ L2 ++ L3).length,
          (((L1 ++ L2 ++ L3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
            pmfExpQueries ((L1 ++ L2 ++ L3)[j.1]'j.2) ≤
        (2 + 2 * (D : ℝ) ^ 2) + B_c * H * Γ * ((1 + 2.4 * p) * 200) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (L1 ++ L2 ++ L3).length => j.1 < L1.length + L2.length)]
      have hpart1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
            j.1 < L1.length + L2.length),
          (((L1 ++ L2 ++ L3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
            pmfExpQueries ((L1 ++ L2 ++ L3)[j.1]'j.2) ≤ 2 + 2 * (D : ℝ) ^ 2 := by
        calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
              j.1 < L1.length + L2.length), (2 : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hlt : j.1 < L1.length + L2.length := (Finset.mem_filter.mp hj).2
              have hq_j : pmfExpQueries ((L1 ++ L2 ++ L3)[j.1]'j.2) ≤ 2 := by
                have hmem : (L1 ++ L2 ++ L3)[j.1]'j.2 ∈ L1 ++ L2 := by
                  rw [List.getElem_append_left (by simp [hlt])]; exact List.getElem_mem _
                rcases List.mem_append.mp hmem with h1 | h2
                · rw [List.mem_singleton.mp h1]
                  linarith [(halfLocalSatPMF_spec Φ c).2.2.1]
                · rcases List.mem_map.mp h2 with ⟨b, _, hb⟩
                  rw [← hb]; exact (localSatCheckPMF_spec Φ b).2.2.1
              exact (mul_le_of_le_one_left (tsum_nonneg fun _ => by positivity)
                (hprefix_le1 j)).trans hq_j
          _ = ((Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
                j.1 < L1.length + L2.length)).card : ℝ) * 2 := by simp
          _ ≤ (1 + (D : ℝ) ^ 2) * 2 := mul_le_mul_of_nonneg_right hcard12 (by norm_num)
          _ = 2 + 2 * (D : ℝ) ^ 2 := by ring
      have hpart2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
            ¬j.1 < L1.length + L2.length),
          (((L1 ++ L2 ++ L3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
            pmfExpQueries ((L1 ++ L2 ++ L3)[j.1]'j.2) ≤
          B_c * H * Γ * ((1 + 2.4 * p) * 200) := by
        calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
              ¬j.1 < L1.length + L2.length), (B_c * H * ((1 + 2.4 * p) * 200)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hge : L1.length + L2.length ≤ j.1 :=
                Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
              have hmem : (L1 ++ L2 ++ L3)[j.1]'j.2 ∈ L3 := by
                rw [List.getElem_append_right (by simp [hge])]; exact List.getElem_mem _
              rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
              have h2p := twoPropCheckPMF_spec (childProp i)
                (hchild i).2.2.2.2.1 (hchild i).2.2.2.2.2.2.1
              have hqj : pmfExpQueries ((L1 ++ L2 ++ L3)[j.1]'j.2) ≤ (1 + 2.4 * p) * 200 := by
                rw [← hi, h2p.2.2.1]
                have hne_le := (hchild i).2.1
                have hqi := (hchild i).2.2.2.2.2.1
                have hq0 : 0 ≤ pmfExpQueries (childProp i) := tsum_nonneg fun _ => by positivity
                exact mul_le_mul (by linarith) hqi hq0 (by linarith)
              exact mul_le_mul (hprefix_L3 j hge) hqj (tsum_nonneg fun _ => by positivity)
                (mul_nonneg hBc_pos.le hH_pos.le)
          _ = ((Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
                ¬j.1 < L1.length + L2.length)).card : ℝ) *
              (B_c * H * ((1 + 2.4 * p) * 200)) := by simp
          _ ≤ Γ * (B_c * H * ((1 + 2.4 * p) * 200)) :=
              mul_le_mul_of_nonneg_right hcard3 (by positivity)
          _ = B_c * H * Γ * ((1 + 2.4 * p) * 200) := by ring
      linarith
    have h1 : (3 / B_c) * (2 + 2 * (D : ℝ) ^ 2) ≤ 10 * Γ := by
      have h3B : 3 / B_c ≤ 30 / 7 := by rw [div_le_iff₀ hBc_pos]; linarith
      have hΓsq : Γ = (D : ℝ) ^ 2 + 2 * (D : ℝ) + 1 := by dsimp [Γ]; ring
      have h2D2 : 2 + 2 * (D : ℝ) ^ 2 ≤ 2 * Γ := by linarith [hD_ge]
      have hmul := mul_le_mul h3B h2D2 (by positivity) (by norm_num)
      linarith
    have h2 : (3 / B_c) * (B_c * H * Γ * ((1 + 2.4 * p) * 200)) =
        3 * Γ * H * (1 + 2.4 * p) * 200 := by
      field_simp [ne_of_gt hBc_pos]
    have h3Bc0 : 0 ≤ 3 / B_c := div_nonneg (by norm_num) hBc_pos.le
    have hmul := mul_le_mul_of_nonneg_left hsum_le h3Bc0
    linarith
  · -- Step bound
    rw [show pmfExpSteps 𝒪 = _ from hsc.2.2.2.2]
    have hsum_le : ∑ j : Fin (L1 ++ L2 ++ L3).length,
          (((L1 ++ L2 ++ L3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
            pmfExpSteps ((L1 ++ L2 ++ L3)[j.1]'j.2) ≤
        (3 + 3 * (D : ℝ) ^ 2) +
          B_c * H * Γ * ((1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (L1 ++ L2 ++ L3).length => j.1 < L1.length + L2.length)]
      have hpart1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
            j.1 < L1.length + L2.length),
          (((L1 ++ L2 ++ L3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
            pmfExpSteps ((L1 ++ L2 ++ L3)[j.1]'j.2) ≤ 3 + 3 * (D : ℝ) ^ 2 := by
        calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
              j.1 < L1.length + L2.length), (3 : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hlt : j.1 < L1.length + L2.length := (Finset.mem_filter.mp hj).2
              have ht_j : pmfExpSteps ((L1 ++ L2 ++ L3)[j.1]'j.2) ≤ 3 := by
                have hmem : (L1 ++ L2 ++ L3)[j.1]'j.2 ∈ L1 ++ L2 := by
                  rw [List.getElem_append_left (by simp [hlt])]; exact List.getElem_mem _
                rcases List.mem_append.mp hmem with h1 | h2
                · rw [List.mem_singleton.mp h1]
                  linarith [(halfLocalSatPMF_spec Φ c).2.2.2.2]
                · rcases List.mem_map.mp h2 with ⟨b, _, hb⟩
                  rw [← hb]; exact (localSatCheckPMF_spec Φ b).2.2.2.2
              exact (mul_le_of_le_one_left (tsum_nonneg fun _ => by positivity)
                (hprefix_le1 j)).trans ht_j
          _ = ((Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
                j.1 < L1.length + L2.length)).card : ℝ) * 3 := by simp
          _ ≤ (1 + (D : ℝ) ^ 2) * 3 := mul_le_mul_of_nonneg_right hcard12 (by norm_num)
          _ = 3 + 3 * (D : ℝ) ^ 2 := by ring
      have hpart2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
            ¬j.1 < L1.length + L2.length),
          (((L1 ++ L2 ++ L3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
            pmfExpSteps ((L1 ++ L2 ++ L3)[j.1]'j.2) ≤
          B_c * H * Γ * ((1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1)) := by
        calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
              ¬j.1 < L1.length + L2.length),
              (B_c * H * ((1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1))) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hge : L1.length + L2.length ≤ j.1 :=
                Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
              have hmem : (L1 ++ L2 ++ L3)[j.1]'j.2 ∈ L3 := by
                rw [List.getElem_append_right (by simp [hge])]; exact List.getElem_mem _
              rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
              have h2p := twoPropCheckPMF_spec (childProp i)
                (hchild i).2.2.2.2.1 (hchild i).2.2.2.2.2.2.1
              have htj : pmfExpSteps ((L1 ++ L2 ++ L3)[j.1]'j.2) ≤
                  (1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1) := by
                rw [← hi, h2p.2.2.2.2]
                have hne_le := (hchild i).2.1
                have hti : pmfExpSteps (childProp i) ≤ T_bound + Γ * (T.card : ℝ) :=
                  (hchild i).2.2.2.2.2.2.2
                have ht0 : 0 ≤ pmfExpSteps (childProp i) := tsum_nonneg fun _ => by positivity
                have h1 := mul_le_mul
                  (by linarith : 1 + pmfProb (childProp i) (fun z => z.1 ≠ none) ≤ 1 + 2.4 * p)
                  hti ht0 (by linarith)
                linarith
              exact mul_le_mul (hprefix_L3 j hge) htj (tsum_nonneg fun _ => by positivity)
                (mul_nonneg hBc_pos.le hH_pos.le)
          _ = ((Finset.univ.filter (fun j : Fin (L1 ++ L2 ++ L3).length =>
                ¬j.1 < L1.length + L2.length)).card : ℝ) *
              (B_c * H * ((1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1))) := by simp
          _ ≤ Γ * (B_c * H * ((1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right hcard3 (by positivity)
          _ = B_c * H * Γ * ((1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1)) := by ring
      linarith
    have h1 : (3 / B_c) * (3 + 3 * (D : ℝ) ^ 2) + 10 ≤ 25 * Γ := by
      have h3B : 3 / B_c ≤ 30 / 7 := by rw [div_le_iff₀ hBc_pos]; linarith
      have hΓsq : Γ = (D : ℝ) ^ 2 + 2 * (D : ℝ) + 1 := by dsimp [Γ]; ring
      have h3D2 : 3 + 3 * (D : ℝ) ^ 2 ≤ 3 * Γ := by linarith [hD_ge]
      have hmul := mul_le_mul h3B h3D2 (by positivity) (by norm_num)
      linarith [hΓ_ge]
    have h2 : (3 / B_c) * (B_c * H * Γ * ((1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1))) =
        3 * Γ * H * (1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1) := by
      field_simp [ne_of_gt hBc_pos]
    have h3Bc0 : 0 ≤ 3 / B_c := div_nonneg (by norm_num) hBc_pos.le
    have hmul := mul_le_mul_of_nonneg_left hsum_le h3Bc0
    linarith

/-- Exact acceptance law and expected query/step bounds for `proposeStage23PMF` assuming the
inductive Lemma 17 guarantees on every recursive child `childRaw i`. -/
theorem proposeStage23_spec (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (childRaw : Fin (nbrTwoList Φ 𝒟 c₀ T).length → CostedPMF (Option (Finset C)))
    (hchild_raw : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      let 𝒟ᵢ := nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)
      let dᵢ := (nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2
      (∀ S : Finset C,
        pmfProb (childRaw i) (fun s => s.1 = some S) =
          if S ∈ Φ.twoTrees 𝒟ᵢ dᵢ then treeWeight Φ 𝒟ᵢ dᵢ S else 0) ∧
      Summable (fun z => (childRaw i z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries (childRaw i) ≤ 200 ∧
      Summable (fun z => (childRaw i z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps (childRaw i) ≤ 1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) :
    let Γ : ℝ := ((D : ℝ) + 1) ^ 2
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    let T_bound : ℝ := 1000 * ((k : ℝ) + 1) * Γ
    (∀ T' : Finset C,
      pmfProb (proposeStage23PMF Φ 𝒟 c₀ T childRaw) (fun s => s.1 = some T') =
      if T' = T then
        (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹)
      else 0) ∧
    Summable (fun z => (proposeStage23PMF Φ 𝒟 c₀ T childRaw z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (proposeStage23PMF Φ 𝒟 c₀ T childRaw) ≤
      (T.card : ℝ) * (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200) +
      (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
          (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) * 200 ∧
    Summable (fun z => (proposeStage23PMF Φ 𝒟 c₀ T childRaw z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (proposeStage23PMF Φ 𝒟 c₀ T childRaw) ≤
      (T.card : ℝ) * (25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1)) +
      (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
          (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) * (T_bound + Γ * (T.card : ℝ) + 1) := by
  classical
  intro Γ H T_bound
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith [hp_lt]
  have hH_eq : H = ((1 - 1.2 * p) ^ ((D + 1) ^ 2))⁻¹ := by
    dsimp [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have hH_pos : 0 < H := by rw [hH_eq]; positivity
  have hΓ0 : 0 ≤ Γ := by dsimp [Γ]; positivity
  have hTb0 : 0 ≤ T_bound := by dsimp [T_bound]; positivity
  have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
  let Dlist := nbrTwoList Φ 𝒟 c₀ T
  let prepSteps := (Φ.maxDepDeg 𝒟 + 1) ^ 2 * T.card
  let childProp : Fin Dlist.length → CostedPMF (Option (Finset C)) := fun i =>
    addCost 0 prepSteps (childRaw i)
  let W_ev : Fin Dlist.length → ℝ := fun i =>
    ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2)).filter
        (fun S => Even S.card),
      treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2) S
  let r_i : Fin Dlist.length → ℝ := fun i =>
    Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2)
  have hchild := fun i => proposeStage23_child_spec Φ hLLL hD hT childRaw i (hchild_raw i)
  let 𝒪_of : C → CostedPMF Bool := fun c =>
    shortCircuitPassPMF ([halfLocalSatPMF Φ c] ++
      ((assignedRejected Φ 𝒟 c₀ T c).sort (· ≤ ·)).map (localSatCheckPMF Φ) ++
      (assignedNbrTwo Φ 𝒟 c₀ T c).map (fun i => twoPropCheckPMF (childProp i)))
  have h𝒪_spec := fun (c : C) (hcT : c ∈ T) =>
    proposeStage23_oracle_spec Φ hLLL hD hT childProp hchild c hcT
  -- Assemble Stage 2 + Stage 3 short-circuiting list `S2 ++ S3`!
  let S2 : List (CostedPMF Bool) :=
    (T.sort (· ≤ ·)).map fun c => costMap 0 Bool.not (reciprocalTestCosted (𝒪_of c))
  let S3 : List (CostedPMF Bool) :=
    (List.finRange Dlist.length).map fun i => finalCheckPMF (childProp i)
  -- Partition identities: `∏_{c ∈ T} (2 B_c)⁻¹` combines `T`, `R(T)`, and `Fin Dlist.length`!
  have hpart_R' : ∏ c ∈ T, ∏ b ∈ assignedRejected Φ 𝒟 c₀ T c,
        (1 - Φ.violProb b) / (1 + Φ.violProb b) =
      ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b) / (1 + Φ.violProb b) := by
    rw [← Finset.prod_biUnion]
    · congr 1; ext b
      simp only [Finset.mem_biUnion, assignedRejected, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hbR, _⟩; exact hbR
      · intro hbR
        have hspec := canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1
        have hfixD : canonicalTree Φ 𝒟 c₀ T = T := canonicalTree_fixed_point Φ hT
        have hb_nb : b ∈ Φ.inclNbrTwo 𝒟 T := by
          rw [CSPFormula.inclNbrTwo, Finset.mem_filter]
          refine ⟨hspec.2.2.1 hbR, ?_⟩
          rcases hspec.2.2.2.2.2.2.2.2.1 b hbR with ⟨u, hu, hadj⟩
          rw [hfixD] at hu
          exact Or.inr ⟨u, hu, hadj⟩
        obtain ⟨c, hcT, hass⟩ := assignRoot_some_of_mem_inclNbrTwo Φ hb_nb
        exact ⟨c, hcT, hbR, hass⟩
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro b hb1 hb2
      have h1 := (Finset.mem_filter.mp hb1).2
      have h2 := (Finset.mem_filter.mp hb2).2
      rw [h1] at h2; exact hne (Option.some.inj h2)
  have hpart_D :
      ∏ c ∈ T, ∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset, (1 - r_i i) * (1 - W_ev i) =
      ∏ i : Fin Dlist.length, (1 - r_i i) * (1 - W_ev i) := by
    rw [← Finset.prod_biUnion]
    · congr 1; ext i
      simp only [Finset.mem_biUnion, List.mem_toFinset, assignedNbrTwo, List.mem_filter,
        List.mem_finRange, true_and, beq_iff_eq, Finset.mem_univ, iff_true]
      have hd_nb : Dlist[i.1]'i.2 ∈ Φ.inclNbrTwo 𝒟 T := by
        have hmem := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.2)
        exact (Finset.mem_erase.mp hmem).2
      exact assignRoot_some_of_mem_inclNbrTwo Φ hd_nb
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi1 hi2
      have h1 : assignRoot Φ 𝒟 T (Dlist[i.1]'i.2) = some c₁ := by
        simpa [assignedNbrTwo] using (List.mem_filter.mp (List.mem_toFinset.mp hi1)).2
      have h2 : assignRoot Φ 𝒟 T (Dlist[i.1]'i.2) = some c₂ := by
        simpa [assignedNbrTwo] using (List.mem_filter.mp (List.mem_toFinset.mp hi2)).2
      rw [h1] at h2; exact hne (Option.some.inj h2)
  -- Properties of each element of `S2` and `S3`.
  have hS2_each : ∀ c ∈ T,
      let ν := costMap 0 Bool.not (reciprocalTestCosted (𝒪_of c))
      pmfProb ν (fun z => z.1 = false) = (2 * pmfProb (𝒪_of c) (fun z => z.1 = false))⁻¹ ∧
      Summable (fun z => (ν z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries ν ≤ 10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200 ∧
      Summable (fun z => (ν z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps ν ≤ 25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1) := by
    intro c hcT ν
    have h𝒪 := h𝒪_spec c hcT
    have hrt := reciprocalTestCosted_spec (𝒪_of c) h𝒪.2.1 h𝒪.2.2.1 h𝒪.2.2.2.2.1
    have hq_m := pmfExp_map_nonneg (reciprocalTestCosted (𝒪_of c))
      (fun z => (!z.1, z.2.1, z.2.2 + 0)) (f := fun z => (z.2.1 : ℝ))
      (fun _ => Nat.cast_nonneg _) hrt.2.1
    have ht_m := pmfExp_map_nonneg (reciprocalTestCosted (𝒪_of c))
      (fun z => (!z.1, z.2.1, z.2.2 + 0)) (f := fun z => (z.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) (by simpa using hrt.2.2.2.1)
    refine ⟨?_, hq_m.1, ?_, ht_m.1, ?_⟩
    · unfold ν costMap; rw [pmfProb_map]
      have hnot : pmfProb (reciprocalTestCosted (𝒪_of c)) (fun z => (!z.1) = false) =
          pmfProb (reciprocalTestCosted (𝒪_of c)) (fun z => z.1 = true) := by
        unfold pmfProb pmfExp; refine tsum_congr fun z => by cases z.1 <;> simp
      rw [hnot, hrt.1, one_div]
    · unfold pmfExpQueries ν costMap; rw [hq_m.2]; exact hrt.2.2.1.trans h𝒪.2.2.2.1
    · unfold pmfExpSteps ν costMap; rw [ht_m.2]
      change pmfExpSteps (reciprocalTestCosted (𝒪_of c)) ≤ _
      exact hrt.2.2.2.2.trans h𝒪.2.2.2.2.2
  have hS3_each : ∀ i : Fin Dlist.length,
      pmfProb (finalCheckPMF (childProp i)) (fun z => z.1 = false) = 1 - W_ev i ∧
      Summable (fun z => (finalCheckPMF (childProp i) z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries (finalCheckPMF (childProp i)) ≤ 200 ∧
      Summable (fun z => (finalCheckPMF (childProp i) z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps (finalCheckPMF (childProp i)) ≤ T_bound + Γ * (T.card : ℝ) + 1 := by
    intro i
    have hc_i := hchild i
    have hq_m := pmfExp_map_nonneg (childProp i) (fun z => (isNonemptyEven z.1, z.2.1, z.2.2 + 1))
      (f := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hc_i.2.2.2.2.1
    have ht_in : Summable (fun z => (childProp i z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) := by
      have : (fun z => (childProp i z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) =
          fun z => (childProp i z).toReal * (z.2.2 : ℝ) + (childProp i z).toReal := by
        ext z; push_cast; ring
      rw [this]; exact hc_i.2.2.2.2.2.2.1.add (pmf_toReal_summable _)
    have ht_m := pmfExp_map_nonneg (childProp i) (fun z => (isNonemptyEven z.1, z.2.1, z.2.2 + 1))
      (f := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) ht_in
    refine ⟨?_, hq_m.1, ?_, ht_m.1, ?_⟩
    · unfold finalCheckPMF costMap; rw [pmfProb_map]
      have hcomp := pmfProb_compl (childProp i) (fun z => isNonemptyEven z.1 = true)
      have heq : pmfProb (childProp i) (fun z => isNonemptyEven z.1 = false) =
          pmfProb (childProp i) (fun z => ¬(isNonemptyEven z.1 = true)) := by
        unfold pmfProb pmfExp; refine tsum_congr fun z => by cases isNonemptyEven z.1 <;> simp
      rw [heq]; linarith [hc_i.1, hcomp]
    · unfold pmfExpQueries finalCheckPMF costMap; rw [hq_m.2]; exact hc_i.2.2.2.2.2.1
    · unfold pmfExpSteps finalCheckPMF costMap; rw [ht_m.2]; unfold pmfExp
      simp only [Function.comp_apply]
      have : (fun z => (childProp i z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) =
          fun z => (childProp i z).toReal * (z.2.2 : ℝ) + (childProp i z).toReal := by
        ext z; push_cast; ring
      rw [this, hc_i.2.2.2.2.2.2.1.tsum_add (pmf_toReal_summable _), pmf_toReal_tsum]
      change pmfExpSteps (childProp i) + 1 ≤ _
      have hti : pmfExpSteps (childProp i) ≤ T_bound + Γ * (T.card : ℝ) := hc_i.2.2.2.2.2.2.2
      linarith
  have hsc_all := shortCircuitPassPMF_spec (S2 ++ S3) (by
    intro μ hμ; rcases List.mem_append.mp hμ with h2 | h3
    · rcases List.mem_map.mp h2 with ⟨c, hcS, rfl⟩
      have hcT : c ∈ T := (Finset.mem_sort (· ≤ ·)).mp hcS
      exact ⟨(hS2_each c hcT).2.1, (hS2_each c hcT).2.2.2.1⟩
    · rcases List.mem_map.mp h3 with ⟨i, _, rfl⟩
      exact ⟨(hS3_each i).2.1, (hS3_each i).2.2.2.1⟩)
  -- Exact product of Stage 2 pass probabilities:
  have hS2_prod : (S2.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod =
      (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
      (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
      (∏ i : Fin Dlist.length, (1 - r_i i)⁻¹ * (1 - W_ev i)⁻¹) := by
    simp only [S2, List.map_map]
    have hm : (T.sort (· ≤ ·)).map
        ((fun μ => pmfProb μ (fun z => z.1 = false)) ∘
          fun c => costMap 0 Bool.not (reciprocalTestCosted (𝒪_of c))) =
        (T.sort (· ≤ ·)).map (fun c => (2 * pmfProb (𝒪_of c) (fun z => z.1 = false))⁻¹) :=
      List.map_congr_left fun c hcS => (hS2_each c ((Finset.mem_sort (· ≤ ·)).mp hcS)).1
    rw [hm, prod_map_sort]
    have hstep : ∏ c ∈ T, (2 * pmfProb (𝒪_of c) (fun z => z.1 = false))⁻¹ =
        ∏ c ∈ T, (((1 + Φ.violProb c) / 2) *
          (∏ b ∈ assignedRejected Φ 𝒟 c₀ T c, (1 - Φ.violProb b) / (1 + Φ.violProb b))⁻¹ *
          (∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset, (1 - r_i i) * (1 - W_ev i))⁻¹) := by
      refine Finset.prod_congr rfl fun c hcT => ?_
      rw [(h𝒪_spec c hcT).1]
      have h1 : (2 * ((1 + Φ.violProb c)⁻¹ *
          (∏ b ∈ assignedRejected Φ 𝒟 c₀ T c, (1 - Φ.violProb b) / (1 + Φ.violProb b)) *
          (∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset, (1 - r_i i) * (1 - W_ev i))))⁻¹ =
        ((1 + Φ.violProb c) / 2) *
          (∏ b ∈ assignedRejected Φ 𝒟 c₀ T c, (1 - Φ.violProb b) / (1 + Φ.violProb b))⁻¹ *
          (∏ i ∈ (assignedNbrTwo Φ 𝒟 c₀ T c).toFinset, (1 - r_i i) * (1 - W_ev i))⁻¹ := by
        rw [mul_inv, mul_inv, mul_inv, inv_inv]; ring
      exact h1
    rw [hstep, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, Finset.prod_inv_distrib, hpart_R', hpart_D,
      ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun b _ => inv_div _ _
    · refine Finset.prod_congr rfl fun i _ => mul_inv _ _
  have hS3_prod : (S3.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod =
      ∏ i : Fin Dlist.length, (1 - W_ev i) := by
    simp only [S3, List.map_map]
    have hm : (List.finRange Dlist.length).map
        ((fun μ => pmfProb μ (fun z => z.1 = false)) ∘ fun i => finalCheckPMF (childProp i)) =
        (List.finRange Dlist.length).map (fun i => 1 - W_ev i) :=
      List.map_congr_left fun i _ => (hS3_each i).1
    rw [hm, ← Fin.prod_univ_def]
  have hcard_S2 :
      (Finset.univ.filter (fun j : Fin (S2 ++ S3).length => j.1 < S2.length)).card ≤ T.card := by
    calc _ ≤ (Finset.range S2.length).card :=
          Finset.card_le_card_of_injOn Fin.val
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h)
      _ = S2.length := Finset.card_range _
      _ = T.card := by simp [S2, Finset.length_sort]
  have hcard_S3 :
      (Finset.univ.filter (fun j : Fin (S2 ++ S3).length => ¬j.1 < S2.length)).card ≤
      Dlist.length := by
    calc _ ≤ (Finset.range S3.length).card :=
          Finset.card_le_card_of_injOn (fun j => j.1 - S2.length)
            (fun j hj => by
              have hge := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
              have hlt : j.1 < S2.length + S3.length := by
                simpa only [List.length_append] using j.2
              dsimp only; exact Finset.mem_range.mpr (by omega))
            (fun j₁ h₁ j₂ h₂ heq => by
              have hge1 := Nat.le_of_not_lt (Finset.mem_filter.mp h₁).2
              have hge2 := Nat.le_of_not_lt (Finset.mem_filter.mp h₂).2
              dsimp only at heq; exact Fin.ext (by omega))
      _ = S3.length := Finset.card_range _
      _ = Dlist.length := by simp [S3]
  have hpref_S3 : ∀ j : Fin (S2 ++ S3).length, S2.length ≤ j.1 →
      (((S2 ++ S3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod ≤
      (S2.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod := fun j hge => by
    rw [List.take_append, List.take_of_length_le hge, List.map_append, List.prod_append]
    exact mul_le_of_le_one_right (list_prod_pmfProb_nonneg S2)
      (list_prod_pmfProb_le_one (S3.take (j.1 - S2.length)))
  -- `proposeStage23PMF` maps `false ↦ some T` and `true ↦ none` with 0 extra cost!
  let μ_sc := shortCircuitPassPMF (S2 ++ S3)
  have hK_eq : proposeStage23PMF Φ 𝒟 c₀ T childRaw =
      μ_sc.map (fun z => (if z.1 then none else some T, z.2.1, z.2.2)) := by
    ext z
    simp only [proposeStage23PMF, costBind, costPure, addCost, μ_sc, S2, S3, 𝒪_of, childProp,
      Dlist, prepSteps, PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun x => ?_
    cases hx : x.1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply]
      rw [tsum_eq_single (some T, 0, 0)]
      · simp
      · intro a ha; simp [ha]
    | true =>
      simp only [↓reduceIte, PMF.pure_apply]
      rw [tsum_eq_single (none, 0, 0)]
      · simp
      · intro a ha; simp [ha]
  have hq_K := pmfExp_map_nonneg μ_sc (fun z => (if z.1 then none else some T, z.2.1, z.2.2))
    (f := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hsc_all.2.1
  have ht_K := pmfExp_map_nonneg μ_sc (fun z => (if z.1 then none else some T, z.2.1, z.2.2))
    (f := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) hsc_all.2.2.1
  rw [hK_eq]
  refine ⟨?_, hq_K.1, ?_, ht_K.1, ?_⟩
  · intro T'
    rw [pmfProb_map]
    by_cases hEq : T' = T
    · subst T'; simp only [↓reduceIte]
      have hev : pmfProb μ_sc (fun z => (if z.1 then none else some T) = some T) =
          pmfProb μ_sc (fun z => z.1 = false) := by
        unfold pmfProb pmfExp; refine tsum_congr fun z => by cases z.1 <;> simp
      rw [hev, hsc_all.1, List.map_append, List.prod_append, hS2_prod, hS3_prod, mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1W : 1 - W_ev i ≠ 0 := by
        have hpos' : 0 < (1 - r_i i) * (1 - W_ev i) :=
          lt_of_lt_of_le h1m12p (hchild i).2.2.2.1
        intro h0; rw [h0, mul_zero] at hpos'; exact lt_irrefl 0 hpos'
      rw [mul_assoc, inv_mul_cancel₀ h1W, mul_one]
    · simp only [hEq, ↓reduceIte]
      unfold pmfProb pmfExp
      exact (tsum_congr fun z => by cases z.1 <;> simp [Ne.symm hEq]).trans tsum_zero
  · -- Expected queries of `proposeStage23PMF`!
    unfold pmfExpQueries; rw [hq_K.2]; change pmfExpQueries μ_sc ≤ _
    rw [hsc_all.2.2.2.1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (S2 ++ S3).length => j.1 < S2.length)]
    have hS2_q : ∑ j ∈ Finset.univ.filter (fun j : Fin (S2 ++ S3).length => j.1 < S2.length),
          (((S2 ++ S3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
            pmfExpQueries ((S2 ++ S3)[j.1]'j.2) ≤
        (T.card : ℝ) * (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200) := by
      calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (S2 ++ S3).length => j.1 < S2.length),
            (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hlt : j.1 < S2.length := (Finset.mem_filter.mp hj).2
            have hp1 := list_prod_pmfProb_le_one ((S2 ++ S3).take j.1)
            have hmem : (S2 ++ S3)[j.1]'j.2 ∈ S2 := by
              rw [List.getElem_append_left hlt]; exact List.getElem_mem _
            rcases List.mem_map.mp hmem with ⟨c, hcS, hcEq⟩
            rw [← hcEq]
            exact (mul_le_of_le_one_left (tsum_nonneg fun _ => by positivity) hp1).trans
              (hS2_each c ((Finset.mem_sort (· ≤ ·)).mp hcS)).2.2.1
        _ ≤ (T.card : ℝ) * (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_S2) (by positivity)
    have hS3_q : ∑ j ∈ Finset.univ.filter (fun j : Fin (S2 ++ S3).length => ¬j.1 < S2.length),
          (((S2 ++ S3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
            pmfExpQueries ((S2 ++ S3)[j.1]'j.2) ≤
        (S2.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod * (Dlist.length : ℝ) * 200 := by
      calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (S2 ++ S3).length => ¬j.1 < S2.length),
            ((S2.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod * 200) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hge : S2.length ≤ j.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
            have hmem : (S2 ++ S3)[j.1]'j.2 ∈ S3 := by
              rw [List.getElem_append_right hge]; exact List.getElem_mem _
            rcases List.mem_map.mp hmem with ⟨i, _, hiEq⟩
            rw [← hiEq]
            exact mul_le_mul (hpref_S3 j hge) (hS3_each i).2.2.1
              (tsum_nonneg fun _ => by positivity) (list_prod_pmfProb_nonneg S2)
        _ ≤ (Dlist.length : ℝ) *
              ((S2.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod * 200) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_S3)
              (mul_nonneg (list_prod_pmfProb_nonneg S2) (by norm_num))
        _ = (S2.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
              (Dlist.length : ℝ) * 200 := by ring
    rw [hS2_prod] at hS3_q
    linarith
  · -- Expected steps of `proposeStage23PMF`!
    unfold pmfExpSteps; rw [ht_K.2]; change pmfExpSteps μ_sc ≤ _
    rw [hsc_all.2.2.2.2, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (S2 ++ S3).length => j.1 < S2.length)]
    have hS2_t : ∑ j ∈ Finset.univ.filter (fun j : Fin (S2 ++ S3).length => j.1 < S2.length),
          (((S2 ++ S3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
            pmfExpSteps ((S2 ++ S3)[j.1]'j.2) ≤
        (T.card : ℝ) *
          (25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1)) := by
      calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (S2 ++ S3).length => j.1 < S2.length),
            (25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hlt : j.1 < S2.length := (Finset.mem_filter.mp hj).2
            have hp1 := list_prod_pmfProb_le_one ((S2 ++ S3).take j.1)
            have hmem : (S2 ++ S3)[j.1]'j.2 ∈ S2 := by
              rw [List.getElem_append_left hlt]; exact List.getElem_mem _
            rcases List.mem_map.mp hmem with ⟨c, hcS, hcEq⟩
            rw [← hcEq]
            exact (mul_le_of_le_one_left (tsum_nonneg fun _ => by positivity) hp1).trans
              (hS2_each c ((Finset.mem_sort (· ≤ ·)).mp hcS)).2.2.2.2
        _ ≤ (T.card : ℝ) *
              (25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_S2) (by positivity)
    have hS3_t : ∑ j ∈ Finset.univ.filter (fun j : Fin (S2 ++ S3).length => ¬j.1 < S2.length),
          (((S2 ++ S3).take j.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
            pmfExpSteps ((S2 ++ S3)[j.1]'j.2) ≤
        (S2.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod * (Dlist.length : ℝ) *
          (T_bound + Γ * (T.card : ℝ) + 1) := by
      calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (S2 ++ S3).length => ¬j.1 < S2.length),
            ((S2.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
              (T_bound + Γ * (T.card : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hge : S2.length ≤ j.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
            have hmem : (S2 ++ S3)[j.1]'j.2 ∈ S3 := by
              rw [List.getElem_append_right hge]; exact List.getElem_mem _
            rcases List.mem_map.mp hmem with ⟨i, _, hiEq⟩
            rw [← hiEq]
            exact mul_le_mul (hpref_S3 j hge) (hS3_each i).2.2.2.2
              (tsum_nonneg fun _ => by positivity) (list_prod_pmfProb_nonneg S2)
        _ ≤ (Dlist.length : ℝ) * ((S2.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
              (T_bound + Γ * (T.card : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_S3)
              (mul_nonneg (list_prod_pmfProb_nonneg S2) (by positivity))
        _ = (S2.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod * (Dlist.length : ℝ) *
              (T_bound + Γ * (T.card : ℝ) + 1) := by ring
    rw [hS2_prod] at hS3_t
    linarith

end ProposeStage23

end Papers.arxiv_2608_08616
