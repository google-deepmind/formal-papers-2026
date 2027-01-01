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

public import Papers.arxiv_2608_08616.DynamicPass

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 6.2 (Core): Solution PMFs, Costed Bind Calculus, and Loop Linearity

This module supplies the reusable probabilistic and loop-linearity infrastructure for
**Algorithm 4** (`Update`, `alg:samp-update`, Section 6.2), **Lemma 6.2**
(`lem:samp-insert-erase-completed`), and **Theorem 1.4** (`thm:fpaus-sampling-LLL`) of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Solution measure as a `PMF` and prefix erasure** (`solMeasurePMF`, `solMeasurePMF_toReal`,
   `solMeasurePMF_apply`, `pure_le_partitionFun_mul_solMeasurePMF`, `nbrTwoPrefix_zero`,
   `nbrTwoPrefix_length`, `nbrTwoPrefix_erase_getElem` for the **Lemma 5.1** prefix sequence).
2. **Finite-domain costed bind and fair-coin combinators** (`CostBindFintypeSpec`,
   `costBind_fintype_spec`, `costBind_fintype_spec_support`, `FairCoinBindSpec`,
   `fairCoin_bind_spec`, `seqKernel_hasFiniteCost`, and `addCost` / `pmfProb` helpers building on
   `CostedPMF.lean`).
3. **Loop linearity, pointwise domination, and `iterLoopOrPure`** (`iterLoopOrPure`,
   `iterLoopOrPure_eq_iterLoopPMF`, `loopContLaw_mono_scale`, `loopContMass_tendsto_of_scale`,
   `stepRetProb_eq_ofReal_pmfProb`, `stepContProb_eq_ofReal_pmfProb`, `iterLoopPMF_marginal_avg`,
   `iterLoopPMF_cost_avg_le`, `iterLoopPMF_queries_avg_le`, `iterLoopPMF_steps_avg_le`,
   `iterLoopPMF_summable_of_contMass_tsum`, and `iterLoopPMF_hasFiniteCost_of_contMass_tsum`).
-/

public section

open Finset Filter Topology
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. `solMeasurePMF` and Prefix Erasure Helpers -/

section SolMeasurePMF

variable {V : Type*} {Q : V → Type*} {C : Type*}

/-- The uniform solution distribution `μ_𝒞` packaged as a `PMF (Assignment V Q)`. -/
@[expose] noncomputable def solMeasurePMF [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (hpos : 0 < Φ.partitionFun 𝒞) :
    PMF (Assignment V Q) :=
  have : Nonempty {X : Assignment V Q // X ∈ Φ.solSet 𝒞} :=
    ⟨⟨(Finset.card_pos.mp hpos).choose, (Finset.card_pos.mp hpos).choose_spec⟩⟩
  (uniformPMF {X : Assignment V Q // X ∈ Φ.solSet 𝒞}).map Subtype.val

lemma solMeasurePMF_toReal [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    (hpos : 0 < Φ.partitionFun 𝒞) (X : Assignment V Q) :
    (solMeasurePMF Φ 𝒞 hpos X).toReal = Φ.solMeasure 𝒞 X := by
  classical
  unfold solMeasurePMF CSPFormula.solMeasure CSPFormula.partitionFun
  rw [PMF.map_apply]
  by_cases hX : X ∈ Φ.solSet 𝒞
  · rw [ite_eq_left hX, tsum_eq_single (⟨X, hX⟩ : {Y : Assignment V Q // Y ∈ Φ.solSet 𝒞})]
    · simp only [↓reduceIte, uniformPMF_apply, Fintype.card_coe, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, one_div]
    · intro ⟨Y, _⟩ hne
      rw [ite_eq_right]
      intro h
      exact hne (Subtype.ext h.symm)
  · rw [ite_eq_right hX,
      tsum_eq_zero_iff.mpr fun ⟨Y, hY⟩ => by rw [ite_eq_right]; rintro rfl; exact hX hY,
      ENNReal.toReal_zero]

lemma solMeasurePMF_apply [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    (hpos : 0 < Φ.partitionFun 𝒞) (X : Assignment V Q) :
    solMeasurePMF Φ 𝒞 hpos X = ENNReal.ofReal (Φ.solMeasure 𝒞 X) := by
  rw [← solMeasurePMF_toReal Φ hpos X, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

lemma pure_le_partitionFun_mul_solMeasurePMF [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} (hpos : 0 < Φ.partitionFun 𝒞)
    {X : Assignment V Q} (hX : X ∈ Φ.solSet 𝒞) (Y : Assignment V Q) :
    PMF.pure X Y ≤ (Φ.partitionFun 𝒞 : ℝ≥0∞) * solMeasurePMF Φ 𝒞 hpos Y := by
  classical
  rw [PMF.pure_apply]
  split_ifs with hYX
  · subst hYX
    unfold solMeasurePMF
    unfold CSPFormula.partitionFun at hpos ⊢
    rw [PMF.map_apply, tsum_eq_single (⟨Y, hX⟩ : {Z : Assignment V Q // Z ∈ Φ.solSet 𝒞})]
    · simp only [↓reduceIte, uniformPMF_apply, Fintype.card_coe]
      rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hpos)) (ENNReal.natCast_ne_top _)]
    · intro ⟨Z, _⟩ hne
      rw [ite_eq_right]
      intro h
      exact hne (Subtype.ext h.symm)
  · exact zero_le

lemma nbrTwoPrefix_zero [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    nbrTwoPrefix Φ 𝒞 c₀ T 0 = nbrTwoBase Φ 𝒞 T := by
  simp only [nbrTwoPrefix, List.take_zero, List.toFinset_nil, Finset.union_empty]

lemma nbrTwoPrefix_length [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} (hc₀T : c₀ ∈ T) (hT : T ⊆ 𝒞) :
    nbrTwoPrefix Φ 𝒞 c₀ T (nbrTwoList Φ 𝒞 c₀ T).length = 𝒞.erase c₀ := by
  unfold nbrTwoPrefix
  rw [List.take_length, nbrTwoBase_union_nbrTwoList Φ hc₀T hT]

lemma nbrTwoPrefix_erase_getElem [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (i : Fin (nbrTwoList Φ 𝒞 c₀ T).length) :
    (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1)).erase ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2) =
      nbrTwoPrefix Φ 𝒞 c₀ T i.1 := by
  have hnd : (nbrTwoList Φ 𝒞 c₀ T).Nodup :=
    Finset.sort_nodup ((Φ.inclNbrTwo 𝒞 T).erase c₀) (· ≤ ·)
  have htake : (nbrTwoList Φ 𝒞 c₀ T).take (i.1 + 1) =
      (nbrTwoList Φ 𝒞 c₀ T).take i.1 ++ [(nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2] :=
    (List.take_add_one (l := nbrTwoList Φ 𝒞 c₀ T) (i := i.1)).trans
      (by simp only [List.getElem?_eq_getElem i.2, Option.toList_some])
  have hnot_take : (nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2 ∉ (nbrTwoList Φ 𝒞 c₀ T).take i.1 :=
    fun hmem => by
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      rw [List.length_take, min_eq_left (le_of_lt i.2)] at hj_lt
      rw [List.getElem_take] at hj_eq
      have := (List.Nodup.getElem_inj_iff hnd).mp hj_eq
      omega
  have hnot_base : (nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2 ∉ nbrTwoBase Φ 𝒞 T := fun h =>
    (Finset.mem_sdiff.mp h).2
      (Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.2))).2
  ext c
  simp only [nbrTwoPrefix, htake, Finset.mem_erase, Finset.mem_union, List.mem_toFinset,
    List.mem_append, List.mem_singleton]
  exact ⟨fun ⟨hne, hc⟩ => hc.elim Or.inl fun hc' => hc'.elim Or.inr (absurd · hne),
    fun hc => hc.elim (fun h => ⟨fun he => hnot_base (he ▸ h), Or.inl h⟩)
      (fun h => ⟨fun he => hnot_take (he ▸ h), Or.inr (Or.inl h)⟩)⟩

end SolMeasurePMF

/-! ### 2. Finite-Domain Costed Bind and Fair-Coin Combinators -/

section CostBindHelpers

/-- Collapse `pmfExp μ (fun s => g s.val)` on a finite output type `α` into a finite sum weighted
by `pmfProb μ (fun s => s.val = a)`. -/
lemma pmfExp_val_eq_sum_pmfProb {α : Type*} [Fintype α] (μ : CostedPMF α) (g : α → ℝ) :
    pmfExp μ (fun s => g s.val) = ∑ a : α, pmfProb μ (fun s => s.val = a) * g a := by
  classical
  have hpart : ∀ s : CostedOutcome α,
      (μ s).toReal * g s.val =
        ∑ a : α, ((μ s).toReal * (if s.val = a then (1 : ℝ) else 0)) * g a := fun s => by
    rw [Finset.sum_eq_single s.val]
    · simp only [↓reduceIte, mul_one]
    · intro b _ hb
      simp only [Ne.symm hb, ↓reduceIte, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ s.val) h
  rw [pmfExp_def]
  simp_rw [hpart]
  rw [Summable.tsum_finsetSum fun a _ =>
    (pmf_indicator_summable μ (fun s => s.val = a)).mul_right (g a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_mul_right, pmfProb_eq_pmfExp, pmfExp_def]

/-- Total value-marginal probability over a finite output type `α` equals `1`. -/
lemma sum_pmfProb_val_eq_one {α : Type*} [Fintype α] (μ : CostedPMF α) :
    ∑ a : α, pmfProb μ (fun s => s.val = a) = 1 := by
  have h := pmfExp_val_eq_sum_pmfProb μ (fun _ => (1 : ℝ))
  simp only [mul_one, pmfExp_const] at h
  exact h.symm

lemma pmfExpQueries_addCost {α : Type*} (dq dt : ℕ) {μ : CostedPMF α} (h : HasFiniteCost μ) :
    pmfExpQueries (addCost dq dt μ) = (dq : ℝ) + pmfExpQueries μ := by
  rw [(addCost_queries dq dt h.summable_queries).2, add_comm]

lemma pmfExpSteps_addCost {α : Type*} (dq dt : ℕ) {μ : CostedPMF α} (h : HasFiniteCost μ) :
    pmfExpSteps (addCost dq dt μ) = (dt : ℝ) + pmfExpSteps μ := by
  rw [(addCost_steps dq dt h.summable_steps).2, add_comm]

lemma addCost_costPure_hasFiniteCost {α : Type*} (dq dt : ℕ) (a : α) :
    HasFiniteCost (addCost dq dt (costPure a)) :=
  addCost_hasFiniteCost dq dt (costPure_hasFiniteCost a)

lemma pmfExpQueries_addCost_costPure {α : Type*} (dq dt : ℕ) (a : α) :
    pmfExpQueries (addCost dq dt (costPure a)) = (dq : ℝ) := by
  rw [pmfExpQueries_addCost dq dt (costPure_hasFiniteCost a), pmfExpQueries_costPure, add_zero]

lemma pmfExpSteps_addCost_costPure {α : Type*} (dq dt : ℕ) (a : α) :
    pmfExpSteps (addCost dq dt (costPure a)) = (dt : ℝ) := by
  rw [pmfExpSteps_addCost dq dt (costPure_hasFiniteCost a), pmfExpSteps_costPure, add_zero]

/-- Exact event probability, finite cost, and expected query/step formulas for `costBind μ K`
over a finite intermediate type `α`. -/
structure CostBindFintypeSpec {α β : Type*} [Fintype α]
    (μ : CostedPMF α) (K : α → CostedPMF β) : Prop where
  /-- Exact pushforward probability for any predicate `P : β → Prop`. -/
  prob : ∀ P : β → Prop,
    pmfProb (costBind μ K) (fun s => P s.val) =
      ∑ a : α, pmfProb μ (fun s => s.val = a) * pmfProb (K a) (fun s => P s.val)
  /-- Finite expected oracle queries and time steps of `costBind μ K`. -/
  finiteCost : HasFiniteCost (costBind μ K)
  /-- Exact additive expected oracle queries. -/
  expQueries :
    pmfExpQueries (costBind μ K) =
      pmfExpQueries μ + ∑ a : α, pmfProb μ (fun s => s.val = a) * pmfExpQueries (K a)
  /-- Exact additive expected time steps. -/
  expSteps :
    pmfExpSteps (costBind μ K) =
      pmfExpSteps μ + ∑ a : α, pmfProb μ (fun s => s.val = a) * pmfExpSteps (K a)

private lemma summable_val_of_fintype_nonneg {α : Type*} [Finite α] (μ : CostedPMF α)
    {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    Summable (fun s : CostedOutcome α => (μ s).toReal * g s.val) := by
  let _ : Fintype α := Fintype.ofFinite α
  by_cases hne : (Finset.univ : Finset α).Nonempty
  · exact Summable.of_nonneg_of_le (fun s => mul_nonneg ENNReal.toReal_nonneg (hg _))
      (fun s => mul_le_mul_of_nonneg_left
        (Finset.le_sup' g (Finset.mem_univ s.val)) ENNReal.toReal_nonneg)
      ((pmf_toReal_summable μ).mul_right (Finset.univ.sup' hne g))
  · exact summable_of_ne_finset_zero (s := ∅) fun s _ =>
      (hne ⟨s.val, Finset.mem_univ s.val⟩).elim

/-- Exact event probability, finite cost, and expected query/step formulas for `costBind μ K`
when `α` is finite and both `μ` and every `K a` have finite expected costs. -/
lemma costBind_fintype_spec {α β : Type*} [Fintype α] (μ : CostedPMF α) (K : α → CostedPMF β)
    (hμ : HasFiniteCost μ) (hK : ∀ a : α, HasFiniteCost (K a)) :
    CostBindFintypeSpec μ K := by
  have hq_nn : ∀ a : α, 0 ≤ pmfExpQueries (K a) := fun a =>
    pmfExp_nonneg (K a) fun _ => Nat.cast_nonneg _
  have ht_nn : ∀ a : α, 0 ≤ pmfExpSteps (K a) := fun a =>
    pmfExp_nonneg (K a) fun _ => Nat.cast_nonneg _
  have hq := costBind_queries μ K hμ.summable_queries (fun a => (hK a).summable_queries)
    (summable_val_of_fintype_nonneg μ hq_nn)
  have ht := costBind_steps μ K hμ.summable_steps (fun a => (hK a).summable_steps)
    (summable_val_of_fintype_nonneg μ ht_nn)
  refine ⟨fun P => ?_, ⟨hq.1, ht.1⟩, ?_, ?_⟩
  · rw [pmfProb_costBind (P := P),
      pmfExp_val_eq_sum_pmfProb μ (fun a => pmfProb (K a) (fun z => P z.val))]
  · rw [hq.2, pmfExp_val_eq_sum_pmfProb μ (fun a => pmfExpQueries (K a))]
  · rw [ht.2, pmfExp_val_eq_sum_pmfProb μ (fun a => pmfExpSteps (K a))]

private lemma pmfProb_val_ne_zero_of_apply_ne_zero {α : Type*} {μ : CostedPMF α}
    {s : CostedOutcome α} (hs : μ s ≠ 0) :
    pmfProb μ (fun w => w.val = s.val) ≠ 0 := by
  classical
  have hsp : 0 < (μ s).toReal := ENNReal.toReal_pos hs (μ.apply_ne_top s)
  have hge : (μ s).toReal ≤ pmfProb μ (fun w => w.val = s.val) := by
    rw [pmfProb_eq_pmfExp, pmfExp_def]
    have hterm := (pmf_indicator_summable μ (fun w => w.val = s.val)).le_tsum s
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
    simpa only [↓reduceIte, mul_one] using hterm
  linarith

/-- Support-restricted version of `costBind_fintype_spec`, requiring `HasFiniteCost (K a)` only on
values `a` assigned positive probability by `μ`. -/
lemma costBind_fintype_spec_support {α β : Type*} [Fintype α] (μ : CostedPMF α)
    (K : α → CostedPMF β) (hμ : HasFiniteCost μ)
    (hK : ∀ a : α, pmfProb μ (fun s => s.val = a) ≠ 0 → HasFiniteCost (K a)) :
    CostBindFintypeSpec μ K := by
  classical
  have ⟨s₀, hs₀⟩ : ∃ s₀ : CostedOutcome α, μ s₀ ≠ 0 := by
    by_contra hall
    have hz : ∀ s, μ s = 0 := fun s => by_contra fun hne => hall ⟨s, hne⟩
    have h1 := μ.tsum_coe
    simp only [hz, tsum_zero, zero_ne_one] at h1
  let K' : α → CostedPMF β := fun a =>
    if pmfProb μ (fun w => w.val = a) ≠ 0 then K a else K s₀.val
  have heq : costBind μ K = costBind μ K' := by
    ext z
    simp only [costBind, PMF.bind_apply]
    refine tsum_congr fun s => ?_
    by_cases hs : μ s = 0
    · simp only [hs, zero_mul]
    · dsimp only [K']
      rw [ite_eq_left (pmfProb_val_ne_zero_of_apply_ne_zero hs)]
  have hK' : ∀ a : α, HasFiniteCost (K' a) := fun a => by
    dsimp only [K']
    split_ifs with h
    · exact hK a h
    · exact hK s₀.val (pmfProb_val_ne_zero_of_apply_ne_zero hs₀)
  have hsp := costBind_fintype_spec μ K' hμ hK'
  have hsum : ∀ F : CostedPMF β → ℝ,
      ∑ a : α, pmfProb μ (fun s => s.val = a) * F (K' a) =
        ∑ a : α, pmfProb μ (fun s => s.val = a) * F (K a) := fun F =>
    Finset.sum_congr rfl fun a _ => by
      by_cases h : pmfProb μ (fun s => s.val = a) = 0
      · simp only [h, zero_mul]
      · dsimp only [K']
        rw [ite_eq_left h]
  exact
    { prob := fun P => by
        rw [heq]
        exact (hsp.prob P).trans (hsum fun ν => pmfProb ν (fun s => P s.val))
      finiteCost := heq ▸ hsp.finiteCost
      expQueries := by
        rw [heq]
        exact hsp.expQueries.trans (by rw [hsum pmfExpQueries])
      expSteps := by
        rw [heq]
        exact hsp.expSteps.trans (by rw [hsum pmfExpSteps]) }

/-- Exact event probability, finite cost, and expected query/step formulas for binding a fair
Boolean coin `uniformPMF Bool` with a costed branch kernel `K : Bool → CostedPMF β`. -/
structure FairCoinBindSpec {β : Type*} (K : Bool → CostedPMF β) : Prop where
  /-- Exact event probability as the `(1/2, 1/2)` mixture of the two branches. -/
  prob : ∀ P : β → Prop,
    pmfProb ((uniformPMF Bool).bind K) (fun s => P s.val) =
      (1 / 2 : ℝ) * pmfProb (K true) (fun s => P s.val) +
      (1 / 2 : ℝ) * pmfProb (K false) (fun s => P s.val)
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost ((uniformPMF Bool).bind K)
  /-- Expected oracle queries as the `(1/2, 1/2)` mixture of the two branches. -/
  expQueries :
    pmfExpQueries ((uniformPMF Bool).bind K) =
      (1 / 2 : ℝ) * pmfExpQueries (K true) + (1 / 2 : ℝ) * pmfExpQueries (K false)
  /-- Expected time steps as the `(1/2, 1/2)` mixture of the two branches. -/
  expSteps :
    pmfExpSteps ((uniformPMF Bool).bind K) =
      (1 / 2 : ℝ) * pmfExpSteps (K true) + (1 / 2 : ℝ) * pmfExpSteps (K false)

/-- Fair-coin mixture specification for `(uniformPMF Bool).bind K`. -/
lemma fairCoin_bind_spec {β : Type*} (K : Bool → CostedPMF β)
    (hK : ∀ b : Bool, HasFiniteCost (K b)) :
    FairCoinBindSpec K := by
  have hq := pmfExp_bind_nonneg (uniformPMF Bool) K (h := fun z => (z.queries : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun b => (hK b).summable_queries) Summable.of_finite
  have ht := pmfExp_bind_nonneg (uniformPMF Bool) K (h := fun z => (z.steps : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun b => (hK b).summable_steps) Summable.of_finite
  refine ⟨fun P => ?_, ⟨hq.1, ht.1⟩, ?_, ?_⟩
  · rw [pmfProb_bind, pmfExp_uniformBool]
  · rw [pmfExpQueries_def, hq.2, pmfExp_uniformBool, ← pmfExpQueries_def, ← pmfExpQueries_def]
  · rw [pmfExpSteps_def, ht.2, pmfExp_uniformBool, ← pmfExpSteps_def, ← pmfExpSteps_def]

/-- Sequential kernel composition preserves `HasFiniteCost` on a finite state space. -/
lemma seqKernel_hasFiniteCost {α : Type*} [Finite α] (L : List (α → CostedPMF α))
    (hL : ∀ K ∈ L, ∀ x : α, HasFiniteCost (K x)) :
    ∀ x : α, HasFiniteCost (seqKernel L x) := by
  let _ : Fintype α := Fintype.ofFinite α
  induction L with
  | nil => intro x; exact costPure_hasFiniteCost x
  | cons K rest ih =>
    intro x
    exact (costBind_fintype_spec (K x) (seqKernel rest) (hL K List.mem_cons_self x)
      (ih fun K' hK' => hL K' (List.mem_cons_of_mem K hK'))).finiteCost

end CostBindHelpers

/-! ### 3. Loop Linearity, Pointwise Domination, and `iterLoopOrPure` -/

section LoopLinearity

private def costedOutcomeEquiv (α : Type*) : CostedOutcome α ≃ α × ℕ × ℕ where
  toFun s := (s.val, s.queries, s.steps)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma ennreal_tsum_costedOutcome {α : Type*} (f : CostedOutcome α → ℝ≥0∞) :
    ∑' s : CostedOutcome α, f s = ∑' a : α, ∑' p : ℕ × ℕ, f ⟨a, p.1, p.2⟩ := by
  rw [← (costedOutcomeEquiv α).symm.tsum_eq f, tsum_prod']
  rfl

lemma loopContMass_antitone {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) :
    Antitone (loopContMass step μ₀) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [← loop_mass_conservation step μ₀ n]
  exact le_add_self

private lemma loop_ret_sum_add {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) :
    (∑' z, ∑' j, loopRetWeight step μ₀ j z) + (⨅ n, loopContMass step μ₀ n) = 1 := by
  rw [tsum_comm]
  have h : Tendsto (fun N => ∑ j ∈ Finset.range N, ∑' z, loopRetWeight step μ₀ j z)
      atTop (𝓝 (∑' j, ∑' z, loopRetWeight step μ₀ j z)) :=
    CompleteLattice.summable.hasSum.tendsto_sum_nat
  have hl := h.add (tendsto_atTop_iInf (loopContMass_antitone step μ₀))
  simp_rw [loop_mass_sum_range] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

open scoped Classical in
/-- The mass of every returning path includes all its preceding passes. Only infinite paths
contribute to the default, with mass equal to the limit of the continuation probabilities.
This definition requires no test of the initial state or of almost-sure termination. -/
@[expose] noncomputable def iterLoopOrPure {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (fallback : α) : CostedPMF α :=
  ⟨fun z => (∑' j, loopRetWeight step μ₀ j z) +
      if z = ⟨fallback, 0, 0⟩ then ⨅ n, loopContMass step μ₀ n else 0, by
    rw [CompleteLattice.summable.hasSum_iff, tsum_add, tsum_ite_eq]
    exact loop_ret_sum_add step μ₀⟩

lemma iterLoopOrPure_eq_iterLoopPMF {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (fallback : α) (hterm : Tendsto (loopContMass step μ₀) atTop (𝓝 0)) :
    iterLoopOrPure step μ₀ fallback = iterLoopPMF step μ₀ hterm := by
  have h := tendsto_nhds_unique (tendsto_atTop_iInf (loopContMass_antitone step μ₀)) hterm
  ext z
  simp only [iterLoopOrPure, h, ite_self, add_zero, iterLoopPMF_apply]
  rfl

lemma loopContPMF_linear {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ)
    (s : Option (CostedOutcome α)) :
    loopContPMF step μ₀ j s = ∑' x : α, μ₀ x * loopContPMF step (PMF.pure x) j s := by
  classical
  induction j generalizing s with
  | zero =>
    cases s with
    | none =>
      have hzero : ∀ ν : PMF α, loopContPMF step ν 0 none = 0 := fun ν => by
        simp only [loopContPMF, PMF.map_apply, reduceCtorEq, ↓reduceIte, tsum_zero]
      simp only [hzero, mul_zero, tsum_zero]
    | some z =>
      rcases z with ⟨y, q, t⟩
      by_cases hqt : q = 0 ∧ t = 0
      · rcases hqt with ⟨rfl, rfl⟩
        have hsingle : ∀ ν : PMF α, loopContPMF step ν 0 (some ⟨y, 0, 0⟩) = ν y := fun ν => by
          simp only [loopContPMF, PMF.map_apply]
          rw [tsum_eq_single y]
          · simp only [↓reduceIte]
          · intro a ha
            have hne : ¬(some (CostedOutcome.mk y 0 0) = some (CostedOutcome.mk a 0 0)) :=
              fun h => by injection h with h1; injection h1 with h2; exact ha h2.symm
            simp only [hne, ↓reduceIte]
        rw [hsingle μ₀]
        simp_rw [hsingle]
        rw [tsum_eq_single y]
        · rw [PMF.pure_apply_self, mul_one]
        · intro x hx
          rw [PMF.pure_apply, ite_eq_right (Ne.symm hx), mul_zero]
      · have hzero : ∀ ν : PMF α, loopContPMF step ν 0 (some ⟨y, q, t⟩) = 0 := fun ν => by
          simp only [loopContPMF, PMF.map_apply]
          refine tsum_eq_zero_iff.mpr fun a => ?_
          have hne : ¬(some (CostedOutcome.mk y q t) = some (CostedOutcome.mk a 0 0)) :=
            fun h => by injection h with h1; injection h1 with _ hq ht; exact hqt ⟨hq, ht⟩
          simp only [hne, ↓reduceIte]
        simp only [hzero, mul_zero, tsum_zero]
  | succ k ih =>
    simp only [loopContPMF, PMF.bind_apply]
    simp_rw [ih, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => mul_assoc _ _ _

lemma loopRetWeight_linear {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ)
    (z : CostedOutcome α) :
    loopRetWeight step μ₀ j z = ∑' x : α, μ₀ x * loopRetWeight step (PMF.pure x) j z := by
  unfold loopRetWeight
  simp_rw [loopContPMF_linear step μ₀ j, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => mul_assoc _ _ _

lemma loopContLaw_linear {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ)
    (y : α) :
    loopContLaw step μ₀ j y = ∑' x : α, μ₀ x * loopContLaw step (PMF.pure x) j y := by
  unfold loopContLaw
  simp_rw [loopContPMF_linear step μ₀ j]
  rw [tsum_comm]
  exact tsum_congr fun _ => ENNReal.tsum_mul_left

lemma loopContLaw_mono_scale {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₁ μ₂ : PMF α)
    (K : ℝ≥0∞) (h : ∀ x, μ₁ x ≤ K * μ₂ x) (j : ℕ) :
    ∀ y, loopContLaw step μ₁ j y ≤ K * loopContLaw step μ₂ j y := by
  induction j with
  | zero =>
    intro y
    rw [loopContLaw_zero, loopContLaw_zero]
    exact h y
  | succ k ih =>
    intro y
    rw [loopContLaw_succ, loopContLaw_succ, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    calc loopContLaw step μ₁ k x * stepContProb step x y
        ≤ (K * loopContLaw step μ₂ k x) * stepContProb step x y := mul_le_mul' (ih x) le_rfl
      _ = K * (loopContLaw step μ₂ k x * stepContProb step x y) := mul_assoc _ _ _

lemma loopContMass_tendsto_of_scale {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₁ μ₂ : PMF α)
    (K : ℝ≥0∞) (hK : K ≠ ⊤) (h : ∀ x, μ₁ x ≤ K * μ₂ x)
    (hterm : Tendsto (loopContMass step μ₂) atTop (𝓝 0)) :
    Tendsto (loopContMass step μ₁) atTop (𝓝 0) := by
  have hle : ∀ j, loopContMass step μ₁ j ≤ K * loopContMass step μ₂ j := fun j => by
    rw [loopContMass_eq_tsum_law, loopContMass_eq_tsum_law, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun y => loopContLaw_mono_scale step μ₁ μ₂ K h j y
  have htop : Tendsto (fun j => K * loopContMass step μ₂ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hterm (Or.inr hK)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun _ => zero_le) hle

lemma costedOutcome_val_tsum_toReal {α : Type*} (μ : CostedPMF α) (a : α) :
    (∑' p : ℕ × ℕ, μ ⟨a, p.1, p.2⟩).toReal = pmfProb μ (fun s => s.val = a) := by
  classical
  have h1 : ∑' p : ℕ × ℕ, μ ⟨a, p.1, p.2⟩ =
      ∑' z : CostedOutcome α, if z.val = a then μ z else 0 := by
    symm
    rw [ennreal_tsum_costedOutcome, tsum_eq_single a]
    · simp only [↓reduceIte]
    · intro b hb
      exact tsum_eq_zero_iff.mpr fun p => by simp only [hb, ↓reduceIte]
  rw [h1, ENNReal.tsum_toReal_eq fun z => by
    by_cases h : z.val = a
    · simp only [h, ↓reduceIte]; exact PMF.apply_ne_top μ z
    · simp only [h, ↓reduceIte]; exact ENNReal.zero_ne_top]
  rw [pmfProb_eq_pmfExp, pmfExp_def]
  refine tsum_congr fun z => ?_
  by_cases h : z.val = a
  · simp only [h, ↓reduceIte, mul_one]
  · simp only [h, ↓reduceIte, ENNReal.toReal_zero, mul_zero]

private lemma costedOutcome_val_tsum_le_one {α : Type*} (μ : CostedPMF α) (a : α) :
    ∑' p : ℕ × ℕ, μ ⟨a, p.1, p.2⟩ ≤ 1 :=
  calc ∑' p : ℕ × ℕ, μ ⟨a, p.1, p.2⟩
      ≤ ∑' z : CostedOutcome α, μ z := by
        rw [ennreal_tsum_costedOutcome]
        exact le_tsum (fun b => ∑' p : ℕ × ℕ, μ ⟨b, p.1, p.2⟩) a
    _ = 1 := μ.tsum_coe

lemma stepRetProb_eq_ofReal_pmfProb {α : Type*} (step : α → CostedPMF (α ⊕ α)) (x y : α) :
    stepRetProb step x y = ENNReal.ofReal (pmfProb (step x) (fun s => s.val = Sum.inl y)) := by
  have hle : stepRetProb step x y ≤ 1 := costedOutcome_val_tsum_le_one (step x) (Sum.inl y)
  unfold stepRetProb at hle ⊢
  rw [← costedOutcome_val_tsum_toReal (step x) (Sum.inl y),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)]

lemma stepContProb_eq_ofReal_pmfProb {α : Type*} (step : α → CostedPMF (α ⊕ α)) (x y : α) :
    stepContProb step x y = ENNReal.ofReal (pmfProb (step x) (fun s => s.val = Sum.inr y)) := by
  have hle : stepContProb step x y ≤ 1 := costedOutcome_val_tsum_le_one (step x) (Sum.inr y)
  unfold stepContProb at hle ⊢
  rw [← costedOutcome_val_tsum_toReal (step x) (Sum.inr y),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)]

/-- A mixture with vanishing continuing mass terminates from each supported input. -/
lemma loopContMass_tendsto_of_mem_support {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ : PMF α) (hterm : Tendsto (loopContMass step μ) atTop (𝓝 0)) {x : α}
    (hx : μ x ≠ 0) : Tendsto (loopContMass step (PMF.pure x)) atTop (𝓝 0) := by
  classical
  refine loopContMass_tendsto_of_scale step _ μ (μ x)⁻¹ (ENNReal.inv_ne_top.mpr hx) ?_ hterm
  intro y
  by_cases he : y = x
  · subst y
    rw [PMF.pure_apply_self, ENNReal.inv_mul_cancel hx (μ.apply_ne_top _)]
  · rw [PMF.pure_apply, ite_eq_right he]
    exact zero_le

/-- Disintegrate a terminating run over its initial law. No pointwise hypothesis is
needed at inputs of zero probability. -/
lemma iterLoopPMF_linear {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α)
    (hterm₀ : Tendsto (loopContMass step μ₀) atTop (𝓝 0))
    (z : CostedOutcome α) :
    iterLoopPMF step μ₀ hterm₀ z =
      ∑' x : α, μ₀ x * iterLoopOrPure step (PMF.pure x) x z := by
  rw [iterLoopPMF_apply]
  simp_rw [loopRetWeight_linear step μ₀]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left]
  by_cases hx : μ₀ x = 0
  · rw [hx, zero_mul, zero_mul]
  · rw [iterLoopOrPure_eq_iterLoopPMF step _ _
      (loopContMass_tendsto_of_mem_support step μ₀ hterm₀ hx), iterLoopPMF_apply]

lemma iterLoopPMF_marginal_avg {α : Type*} [Fintype α] (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (hterm₀ : Tendsto (loopContMass step μ₀) atTop (𝓝 0))
    (y : α) :
    ∑ x : α, (μ₀ x).toReal *
        pmfProb (iterLoopOrPure step (PMF.pure x) x) (fun s => s.val = y) =
      (∑' j : ℕ, loopRetLaw step μ₀ j y).toReal := by
  simp_rw [← costedOutcome_val_tsum_toReal _ y]
  have hsum_enn : ∑' j : ℕ, loopRetLaw step μ₀ j y =
      ∑ x : α, μ₀ x * ∑' p : ℕ × ℕ, iterLoopOrPure step (PMF.pure x) x ⟨y, p.1, p.2⟩ := by
    rw [← iterLoopPMF_marginal step μ₀ hterm₀ y]
    simp_rw [iterLoopPMF_linear step μ₀ hterm₀]
    rw [tsum_comm, tsum_fintype]
    exact Finset.sum_congr rfl fun _ _ => ENNReal.tsum_mul_left
  rw [hsum_enn, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul.symm
  · intro x _
    exact ENNReal.mul_ne_top (μ₀.apply_ne_top x)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (costedOutcome_val_tsum_le_one _ y))

lemma iterLoopPMF_cost_avg_le {α : Type*} [Fintype α] (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (hterm₀ : Tendsto (loopContMass step μ₀) atTop (𝓝 0))
    (f : ℕ × ℕ → ℕ) (hf0 : f (0, 0) = 0)
    (hf_add : ∀ p₁ p₂, f (p₁.1 + p₂.1, p₁.2 + p₂.2) = f p₁ + f p₂)
    (hs_all : ∀ x : α, Summable (fun z : CostedOutcome α =>
      (iterLoopOrPure step (PMF.pure x) x z).toReal * (f (z.queries, z.steps) : ℝ)))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hbound : ∑' j : ℕ, ∑' x : α, loopContLaw step μ₀ j x *
        (∑' w : CostedOutcome (α ⊕ α), step x w * (f (w.queries, w.steps) : ℝ≥0∞)) ≤
        ENNReal.ofReal B) :
    ∑ x : α, (μ₀ x).toReal * pmfExp (iterLoopOrPure step (PMF.pure x) x)
      (fun z => (f (z.queries, z.steps) : ℝ)) ≤ B := by
  have hc0 : ((f (0, 0) : ℕ) : ℝ≥0∞) = 0 := by rw [hf0, Nat.cast_zero]
  have hc_add : ∀ p₁ p₂ : ℕ × ℕ,
      ((f (p₁.1 + p₂.1, p₁.2 + p₂.2) : ℕ) : ℝ≥0∞) = (f p₁ : ℝ≥0∞) + (f p₂ : ℝ≥0∞) :=
    fun p₁ p₂ => by rw [hf_add, Nat.cast_add]
  have hwald := (iterLoopPMF_exp_cost_le step μ₀ hterm₀ (fun p => (f p : ℝ≥0∞)) hc0 hc_add).trans
    hbound
  have hlin : ∑' z : CostedOutcome α,
        iterLoopPMF step μ₀ hterm₀ z * (f (z.queries, z.steps) : ℝ≥0∞) =
      ∑ x : α, μ₀ x * ∑' z : CostedOutcome α,
        iterLoopOrPure step (PMF.pure x) x z * (f (z.queries, z.steps) : ℝ≥0∞) := by
    simp_rw [iterLoopPMF_linear step μ₀ hterm₀, ← ENNReal.tsum_mul_right]
    rw [tsum_comm, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => mul_assoc _ _ _
  rw [hlin] at hwald
  have hrew : ∀ x : α,
      μ₀ x * (∑' z : CostedOutcome α,
        iterLoopOrPure step (PMF.pure x) x z * (f (z.queries, z.steps) : ℝ≥0∞)) =
      ENNReal.ofReal ((μ₀ x).toReal *
        pmfExp (iterLoopOrPure step (PMF.pure x) x)
          (fun z => (f (z.queries, z.steps) : ℝ))) := fun x => by
    rw [tsum_ennreal_eq_ofReal_pmfExp (iterLoopOrPure step (PMF.pure x) x)
        (fun z => f (z.queries, z.steps)) (hs_all x),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ₀.apply_ne_top x)]
  simp_rw [hrew] at hwald
  have hnn : ∀ x ∈ (Finset.univ : Finset α),
      0 ≤ (μ₀ x).toReal *
        pmfExp (iterLoopOrPure step (PMF.pure x) x)
          (fun z => (f (z.queries, z.steps) : ℝ)) :=
    fun x _ => mul_nonneg ENNReal.toReal_nonneg (pmfExp_nonneg _ fun _ => Nat.cast_nonneg _)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn] at hwald
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp hwald

lemma iterLoopPMF_queries_avg_le {α : Type*} [Fintype α] (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (hterm₀ : Tendsto (loopContMass step μ₀) atTop (𝓝 0))
    (hfin : ∀ x : α, HasFiniteCost (iterLoopOrPure step (PMF.pure x) x))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hbound : ∑' j : ℕ, ∑' x : α, loopContLaw step μ₀ j x *
        (∑' w : CostedOutcome (α ⊕ α), step x w * (w.queries : ℝ≥0∞)) ≤ ENNReal.ofReal B) :
    ∑ x : α, (μ₀ x).toReal * pmfExpQueries (iterLoopOrPure step (PMF.pure x) x) ≤ B :=
  iterLoopPMF_cost_avg_le step μ₀ hterm₀ Prod.fst rfl (fun _ _ => rfl)
    (fun x => (hfin x).summable_queries) hB0 hbound

lemma iterLoopPMF_steps_avg_le {α : Type*} [Fintype α] (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (hterm₀ : Tendsto (loopContMass step μ₀) atTop (𝓝 0))
    (hfin : ∀ x : α, HasFiniteCost (iterLoopOrPure step (PMF.pure x) x))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hbound : ∑' j : ℕ, ∑' x : α, loopContLaw step μ₀ j x *
        (∑' w : CostedOutcome (α ⊕ α), step x w * (w.steps : ℝ≥0∞)) ≤ ENNReal.ofReal B) :
    ∑ x : α, (μ₀ x).toReal * pmfExpSteps (iterLoopOrPure step (PMF.pure x) x) ≤ B :=
  iterLoopPMF_cost_avg_le step μ₀ hterm₀ Prod.snd rfl (fun _ _ => rfl)
    (fun x => (hfin x).summable_steps) hB0 hbound

private lemma exists_step_cost_bound {α : Type*} [Finite α]
    (step : α → CostedPMF (α ⊕ α)) (f : ℕ × ℕ → ℕ)
    (hstep_summ : ∀ y : α,
      Summable (fun w : CostedOutcome (α ⊕ α) =>
        (step y w).toReal * (f (w.queries, w.steps) : ℝ))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : α,
      ∑' w : CostedOutcome (α ⊕ α), step y w * (f (w.queries, w.steps) : ℝ≥0∞) ≤
        ENNReal.ofReal M := by
  let _ : Fintype α := Fintype.ofFinite α
  by_cases hne : (Finset.univ : Finset α).Nonempty
  · let g : α → ℝ := fun y => pmfExp (step y) (fun w => (f (w.queries, w.steps) : ℝ))
    have hg0 : ∀ y, 0 ≤ g y := fun y => pmfExp_nonneg (step y) fun _ => Nat.cast_nonneg _
    refine ⟨Finset.univ.sup' hne g,
      (hg0 hne.choose).trans (Finset.le_sup' g hne.choose_spec), fun y => ?_⟩
    rw [tsum_ennreal_eq_ofReal_pmfExp (step y) (fun w => f (w.queries, w.steps)) (hstep_summ y)]
    exact ENNReal.ofReal_le_ofReal (Finset.le_sup' g (Finset.mem_univ y))
  · exact ⟨0, le_rfl, fun y => absurd ⟨y, Finset.mem_univ y⟩ hne⟩

lemma iterLoopPMF_summable_of_contMass_tsum {α : Type*} [Finite α]
    (step : α → CostedPMF (α ⊕ α)) (x : α)
    (hterm : Tendsto (loopContMass step (PMF.pure x)) atTop (𝓝 0))
    (hcont_fin : ∑' j : ℕ, loopContMass step (PMF.pure x) j ≠ ⊤)
    (f : ℕ × ℕ → ℕ) (hf0 : f (0, 0) = 0)
    (hf_add : ∀ p₁ p₂, f (p₁.1 + p₂.1, p₁.2 + p₂.2) = f p₁ + f p₂)
    (hstep_summ : ∀ y : α, Summable (fun w : CostedOutcome (α ⊕ α) =>
      (step y w).toReal * (f (w.queries, w.steps) : ℝ))) :
    Summable (fun z : CostedOutcome α =>
      (iterLoopPMF step (PMF.pure x) hterm z).toReal * (f (z.queries, z.steps) : ℝ)) := by
  let _ : Fintype α := Fintype.ofFinite α
  have hc0 : ((f (0, 0) : ℕ) : ℝ≥0∞) = 0 := by rw [hf0, Nat.cast_zero]
  have hc_add : ∀ p₁ p₂ : ℕ × ℕ,
      ((f (p₁.1 + p₂.1, p₁.2 + p₂.2) : ℕ) : ℝ≥0∞) = (f p₁ : ℝ≥0∞) + (f p₂ : ℝ≥0∞) :=
    fun p₁ p₂ => by rw [hf_add, Nat.cast_add]
  rcases exists_step_cost_bound step f hstep_summ with ⟨M, _, hM_le⟩
  have hwald := iterLoopPMF_exp_cost_le step (PMF.pure x) hterm (fun p => (f p : ℝ≥0∞)) hc0 hc_add
  have hfin : ∑' z : CostedOutcome α,
      iterLoopPMF step (PMF.pure x) hterm z * (f (z.queries, z.steps) : ℝ≥0∞) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hcont_fin (@ENNReal.ofReal_ne_top M))
      (hwald.trans ?_)
    calc ∑' j : ℕ, ∑' y : α, loopContLaw step (PMF.pure x) j y *
            (∑' w : CostedOutcome (α ⊕ α), step y w * (f (w.queries, w.steps) : ℝ≥0∞))
        ≤ ∑' j : ℕ, ∑' y : α, loopContLaw step (PMF.pure x) j y * ENNReal.ofReal M :=
          tsum_le_tsum fun j => tsum_le_tsum fun y => mul_le_mul' le_rfl (hM_le y)
      _ = (∑' j : ℕ, loopContMass step (PMF.pure x) j) * ENNReal.ofReal M := by
          simp_rw [ENNReal.tsum_mul_right, ← loopContMass_eq_tsum_law]
  refine (ENNReal.summable_toReal hfin).congr fun z => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Finite expected query and step costs for `iterLoopPMF` from finite total continuation mass
and pointwise finite step costs on a finite state space. -/
lemma iterLoopPMF_hasFiniteCost_of_contMass_tsum {α : Type*} [Finite α]
    (step : α → CostedPMF (α ⊕ α)) (x : α)
    (hterm : Tendsto (loopContMass step (PMF.pure x)) atTop (𝓝 0))
    (hcont_fin : ∑' j : ℕ, loopContMass step (PMF.pure x) j ≠ ⊤)
    (hstep : ∀ y : α, HasFiniteCost (step y)) :
    HasFiniteCost (iterLoopPMF step (PMF.pure x) hterm) :=
  ⟨iterLoopPMF_summable_of_contMass_tsum step x hterm hcont_fin Prod.fst rfl (fun _ _ => rfl)
      (fun y => (hstep y).summable_queries),
   iterLoopPMF_summable_of_contMass_tsum step x hterm hcont_fin Prod.snd rfl (fun _ _ => rfl)
      (fun y => (hstep y).summable_steps)⟩

end LoopLinearity

end Papers.arxiv_2608_08616
