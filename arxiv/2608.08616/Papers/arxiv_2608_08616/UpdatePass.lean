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
public import Papers.arxiv_2608_08616.SamplingPropose
public import Papers.arxiv_2608_08616.SamplingRoute

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 6.2 (One-Pass Kernel & Loop Linearity): `UpdatePass`

Infrastructure for Algorithm 4 (`Update`, Section 6.2 of `arXiv:2608.08616v3`):
`solMeasurePMF`, `nbrTwoPrefix_*`, `CostBindHelpers`, `LoopLinearity` (`iterLoopOrPure` and
linearity/domination lemmas for `iterLoopPMF`), `updatePostRoutePMF`, `updateTreeBranchPMF`,
`updatePassPMF`, and component-level transport/cost averaging lemmas for `updatePassPMF_spec`.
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
  unfold solMeasurePMF CSPFormula.solMeasure CSPFormula.partitionFun; rw [PMF.map_apply]
  by_cases hX : X ∈ Φ.solSet 𝒞
  · rw [ite_eq_left hX, tsum_eq_single (⟨X, hX⟩ : {Y : Assignment V Q // Y ∈ Φ.solSet 𝒞})]
    · simp only [↓reduceIte, uniformPMF_apply, Fintype.card_coe, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, one_div]
    · intro ⟨Y, _⟩ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
  · rw [ite_eq_right hX,
      tsum_eq_zero_iff.mpr fun ⟨Y, hY⟩ => by rw [ite_eq_right]; rintro rfl; exact hX hY]
    simp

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
  rw [PMF.pure_apply]; split_ifs with hYX
  · subst hYX; unfold solMeasurePMF; unfold CSPFormula.partitionFun at hpos ⊢
    rw [PMF.map_apply, tsum_eq_single (⟨Y, hX⟩ : {Z : Assignment V Q // Z ∈ Φ.solSet 𝒞})]
    · simp only [↓reduceIte, uniformPMF_apply, Fintype.card_coe]
      rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hpos)) (ENNReal.natCast_ne_top _)]
    · intro ⟨Z, _⟩ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
  · exact zero_le

lemma nbrTwoPrefix_zero [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    nbrTwoPrefix Φ 𝒞 c₀ T 0 = nbrTwoBase Φ 𝒞 T := by
  simp [nbrTwoPrefix]

lemma nbrTwoPrefix_length [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} (hc₀T : c₀ ∈ T) (hT : T ⊆ 𝒞) :
    nbrTwoPrefix Φ 𝒞 c₀ T (nbrTwoList Φ 𝒞 c₀ T).length = 𝒞.erase c₀ := by
  unfold nbrTwoPrefix; rw [List.take_length, nbrTwoBase_union_nbrTwoList Φ hc₀T hT]

lemma nbrTwoPrefix_erase_getElem [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (i : Fin (nbrTwoList Φ 𝒞 c₀ T).length) :
    (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1)).erase ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2) =
      nbrTwoPrefix Φ 𝒞 c₀ T i.1 := by
  have hnd : (nbrTwoList Φ 𝒞 c₀ T).Nodup :=
    Finset.sort_nodup ((Φ.inclNbrTwo 𝒞 T).erase c₀) (· ≤ ·)
  have htake : (nbrTwoList Φ 𝒞 c₀ T).take (i.1 + 1) =
      (nbrTwoList Φ 𝒞 c₀ T).take i.1 ++ [(nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2] :=
    (List.take_add_one (l := nbrTwoList Φ 𝒞 c₀ T) (i := i.1)).trans (by simp)
  have hnot_take : (nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2 ∉ (nbrTwoList Φ 𝒞 c₀ T).take i.1 :=
    fun hmem => by
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      rw [List.length_take, min_eq_left (le_of_lt i.2)] at hj_lt; rw [List.getElem_take] at hj_eq
      have := (List.Nodup.getElem_inj_iff hnd).mp hj_eq; omega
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

/-! ### 2. Cost/Probability Bind Calculus (`CostBindHelpers`) -/

section CostBindHelpers

private lemma summable_indicator_pmf {α : Type*} (μ : PMF α) (P : α → Prop) :
    Summable (fun s => (μ s).toReal * (@ite ℝ (P s) (Classical.propDecidable _) 1 0)) :=
  Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
    (fun s => by have := pmf_toReal_nonneg μ s; split_ifs <;> linarith) (pmf_toReal_summable μ)

lemma costPure_prob {α : Type*} (a : α) (P : α → Prop) [Decidable (P a)] :
    pmfProb (costPure a) (fun s => P s.1) = if P a then 1 else 0 := by
  unfold pmfProb pmfExp costPure; rw [tsum_eq_single (a, 0, 0)]
  · by_cases h : P a <;> simp [h]
  · intro s hs; simp [PMF.pure_apply, hs]

lemma costPure_cost {α : Type*} (a : α) :
    Summable (fun z : α × ℕ × ℕ => (costPure a z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (costPure a) = 0 ∧
    Summable (fun z : α × ℕ × ℕ => (costPure a z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (costPure a) = 0 := by
  have hs : ∀ f : ℕ × ℕ → ℕ, f (0, 0) = 0 →
      Summable (fun z : α × ℕ × ℕ => (costPure a z).toReal * (f z.2 : ℝ)) ∧
      pmfExp (costPure a) (fun z => (f z.2 : ℝ)) = 0 := fun f hf0 =>
    ⟨summable_of_ne_finset_zero (s := {(a, 0, 0)}) fun s hs => by
        have hne : s ≠ (a, 0, 0) := by simpa using hs
        simp [costPure, PMF.pure_apply, hne],
     by unfold pmfExp costPure; rw [tsum_eq_single (a, 0, 0)]
        · simp [PMF.pure_apply, hf0]
        · intro s hs; simp [PMF.pure_apply, hs]⟩
  exact ⟨(hs Prod.fst rfl).1, (hs Prod.fst rfl).2, (hs Prod.snd rfl).1, (hs Prod.snd rfl).2⟩

lemma addCost_prob {α : Type*} (dq dt : ℕ) (μ : CostedPMF α) (P : α → Prop) :
    pmfProb (addCost dq dt μ) (fun s => P s.1) = pmfProb μ (fun s => P s.1) :=
  (pmfExp_map_nonneg μ _ (fun _ => by split_ifs <;> norm_num)
    (summable_indicator_pmf μ (fun s => P s.1))).2

lemma addCost_qt {α : Type*} (dq dt : ℕ) (μ : CostedPMF α)
    (hq : Summable (fun z => (μ z).toReal * (z.2.1 : ℝ)))
    (ht : Summable (fun z => (μ z).toReal * (z.2.2 : ℝ))) :
    Summable (fun z => (addCost dq dt μ z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (addCost dq dt μ) = (dq : ℝ) + pmfExpQueries μ ∧
    Summable (fun z => (addCost dq dt μ z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (addCost dq dt μ) = (dt : ℝ) + pmfExpSteps μ := by
  have hproj : ∀ (f : ℕ × ℕ → ℕ) (d : ℕ), (∀ p : ℕ × ℕ, f (p.1 + dq, p.2 + dt) = f p + d) →
      Summable (fun z => (μ z).toReal * (f z.2 : ℝ)) →
      Summable (fun z => (addCost dq dt μ z).toReal * (f z.2 : ℝ)) ∧
      pmfExp (addCost dq dt μ) (fun z => (f z.2 : ℝ)) =
        (d : ℝ) + pmfExp μ (fun z => (f z.2 : ℝ)) := fun f d hadd hf => by
    have heq : (fun z : α × ℕ × ℕ => (μ z).toReal * (f (z.2.1 + dq, z.2.2 + dt) : ℝ)) =
        fun z => (μ z).toReal * (f z.2 : ℝ) + (d : ℝ) * (μ z).toReal := by
      ext z; rw [hadd]; push_cast; ring
    have hm := pmfExp_map_nonneg μ (fun s => (s.1, s.2.1 + dq, s.2.2 + dt))
      (f := fun s => (f s.2 : ℝ)) (fun _ => Nat.cast_nonneg _)
      (by rw [heq]; exact hf.add ((pmf_toReal_summable _).mul_left _))
    refine ⟨hm.1, ?_⟩; unfold addCost; rw [hm.2]; unfold pmfExp; simp only [Function.comp_apply]
    rw [heq, hf.tsum_add ((pmf_toReal_summable _).mul_left _), tsum_mul_left, pmf_toReal_tsum,
      mul_one]; ring
  exact ⟨(hproj Prod.fst dq (fun _ => rfl) hq).1, (hproj Prod.fst dq (fun _ => rfl) hq).2,
    (hproj Prod.snd dt (fun _ => rfl) ht).1, (hproj Prod.snd dt (fun _ => rfl) ht).2⟩

lemma addCost_pure_qt {α : Type*} (dq dt : ℕ) (a : α) :
    Summable (fun z => (addCost dq dt (costPure a) z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (addCost dq dt (costPure a)) = (dq : ℝ) ∧
    Summable (fun z => (addCost dq dt (costPure a) z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (addCost dq dt (costPure a)) = (dt : ℝ) := by
  have hc := costPure_cost a; have ha := addCost_qt dq dt (costPure a) hc.1 hc.2.2.1
  rw [hc.2.1, hc.2.2.2, add_zero, add_zero] at ha; exact ha

lemma costMap_prob {α β : Type*} (g : α → β) (μ : CostedPMF α) (P : β → Prop) :
    pmfProb (costMap 0 g μ) (fun s => P s.1) = pmfProb μ (fun s => P (g s.1)) :=
  (pmfExp_map_nonneg μ _ (fun _ => by split_ifs <;> norm_num)
    (summable_indicator_pmf μ (fun s => P (g s.1)))).2

lemma costMap_qt {α β : Type*} (g : α → β) (μ : CostedPMF α)
    (hq : Summable (fun z => (μ z).toReal * (z.2.1 : ℝ)))
    (ht : Summable (fun z => (μ z).toReal * (z.2.2 : ℝ))) :
    Summable (fun z => (costMap 0 g μ z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (costMap 0 g μ) = pmfExpQueries μ ∧
    Summable (fun z => (costMap 0 g μ z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (costMap 0 g μ) = pmfExpSteps μ :=
  let hq' := pmfExp_map_nonneg μ (fun s => (g s.1, s.2.1, s.2.2 + 0))
    (f := fun s => (s.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hq
  let ht' := pmfExp_map_nonneg μ (fun s => (g s.1, s.2.1, s.2.2 + 0))
    (f := fun s => (s.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) ht
  ⟨hq'.1, hq'.2, ht'.1, ht'.2⟩

lemma costBind_fintype_spec {α β : Type*} [Fintype α] (μ : CostedPMF α) (K : α → CostedPMF β)
    (hμq : Summable (fun z => (μ z).toReal * (z.2.1 : ℝ)))
    (hμt : Summable (fun z => (μ z).toReal * (z.2.2 : ℝ)))
    (hKq : ∀ a : α, Summable (fun z => (K a z).toReal * (z.2.1 : ℝ)))
    (hKt : ∀ a : α, Summable (fun z => (K a z).toReal * (z.2.2 : ℝ))) :
    (∀ P : β → Prop, pmfProb (costBind μ K) (fun s => P s.1) =
      ∑ a : α, pmfProb μ (fun s => s.1 = a) * pmfProb (K a) (fun s => P s.1)) ∧
    Summable (fun z => (costBind μ K z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (costBind μ K) =
      pmfExpQueries μ + ∑ a : α, pmfProb μ (fun s => s.1 = a) * pmfExpQueries (K a) ∧
    Summable (fun z => (costBind μ K z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (costBind μ K) =
      pmfExpSteps μ + ∑ a : α, pmfProb μ (fun s => s.1 = a) * pmfExpSteps (K a) := by
  classical
  have hcol : ∀ g : α → ℝ,
      ∑' s : α × ℕ × ℕ, (μ s).toReal * g s.1 = ∑ a : α, pmfProb μ (fun s => s.1 = a) * g a :=
    fun g => by
      simp_rw [fun s : α × ℕ × ℕ => show (μ s).toReal * g s.1 =
        ∑ a : α, ((μ s).toReal * (@ite ℝ (s.1 = a) (Classical.propDecidable _) 1 0)) * g a by
          rw [Finset.sum_eq_single s.1]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h]
      rw [Summable.tsum_finsetSum fun a _ =>
        (summable_indicator_pmf μ (fun s => s.1 = a)).mul_right _]
      exact Finset.sum_congr rfl fun a _ => by rw [tsum_mul_right]; rfl
  have hsg : ∀ g : α → ℝ, (∀ a, 0 ≤ g a) →
      Summable (fun s : α × ℕ × ℕ => (μ s).toReal * g s.1) := fun g hg => by
    by_cases hne : (Finset.univ : Finset α).Nonempty
    · exact Summable.of_nonneg_of_le (fun s => mul_nonneg ENNReal.toReal_nonneg (hg _))
        (fun s => mul_le_mul_of_nonneg_left
          (Finset.le_sup' g (Finset.mem_univ s.1)) ENNReal.toReal_nonneg)
        ((pmf_toReal_summable _).mul_right (Finset.univ.sup' hne g))
    · exact summable_of_ne_finset_zero (s := ∅) fun s _ =>
        absurd ⟨s.1, Finset.mem_univ s.1⟩ hne
  have hqt := fun s : α × ℕ × ℕ => addCost_qt s.2.1 s.2.2 (K s.1) (hKq s.1) (hKt s.1)
  have hproj : ∀ (f : ℕ × ℕ → ℕ), Summable (fun z => (μ z).toReal * (f z.2 : ℝ)) →
      (∀ s : α × ℕ × ℕ,
        Summable (fun z => (addCost s.2.1 s.2.2 (K s.1) z).toReal * (f z.2 : ℝ)) ∧
        pmfExp (addCost s.2.1 s.2.2 (K s.1)) (fun z => (f z.2 : ℝ)) =
          (f s.2 : ℝ) + pmfExp (K s.1) (fun z => (f z.2 : ℝ))) →
      Summable (fun z => (costBind μ K z).toReal * (f z.2 : ℝ)) ∧
      pmfExp (costBind μ K) (fun z => (f z.2 : ℝ)) = pmfExp μ (fun z => (f z.2 : ℝ)) +
        ∑ a : α, pmfProb μ (fun s => s.1 = a) * pmfExp (K a) (fun z => (f z.2 : ℝ)) :=
    fun f hμf hsf => by
      have hsp : (fun s : α × ℕ × ℕ =>
            (μ s).toReal * ((f s.2 : ℝ) + pmfExp (K s.1) (fun z => (f z.2 : ℝ)))) =
          fun s => (μ s).toReal * (f s.2 : ℝ) +
            (μ s).toReal * pmfExp (K s.1) (fun z => (f z.2 : ℝ)) := by ext s; ring
      have hg := hsg (fun a => pmfExp (K a) (fun z => (f z.2 : ℝ)))
        fun _ => tsum_nonneg fun _ => by positivity
      have hb := pmfExp_bind_nonneg μ (fun s => addCost s.2.1 s.2.2 (K s.1))
        (h := fun z => (f z.2 : ℝ)) (fun _ => Nat.cast_nonneg _)
        (fun s => (hsf s).1) (by simp_rw [(hsf _).2, hsp]; exact hμf.add hg)
      refine ⟨hb.1, ?_⟩; unfold costBind; rw [hb.2]; simp_rw [(hsf _).2]
      change ∑' s, (μ s).toReal * ((f s.2 : ℝ) + pmfExp (K s.1) (fun z => (f z.2 : ℝ))) = _
      rw [hsp, hμf.tsum_add hg, hcol (fun a => pmfExp (K a) (fun z => (f z.2 : ℝ)))]; rfl
  have h1 := hproj Prod.fst hμq (fun s => ⟨(hqt s).1, (hqt s).2.1⟩)
  have h2 := hproj Prod.snd hμt (fun s => ⟨(hqt s).2.2.1, (hqt s).2.2.2⟩)
  refine ⟨fun P => ?_, h1.1, h1.2, h2.1, h2.2⟩
  unfold pmfProb costBind; dsimp only
  have hadd : ∀ s : α × ℕ × ℕ, pmfExp (addCost s.2.1 s.2.2 (K s.1))
      (fun z => @ite ℝ (P z.1) (Classical.propDecidable _) 1 0) =
      pmfProb (K s.1) (fun z => P z.1) := fun s => addCost_prob _ _ _ P
  have hb := pmfExp_bind_nonneg μ (fun s => addCost s.2.1 s.2.2 (K s.1))
    (h := fun z => @ite ℝ (P z.1) (Classical.propDecidable _) 1 0)
    (fun _ => by split_ifs <;> norm_num) (fun s => summable_indicator_pmf _ _)
    (by simp_rw [hadd]; exact hsg _ fun a => pmfProb_nonneg _ _)
  rw [hb.2]; simp_rw [hadd]; exact hcol (fun a => pmfProb (K a) (fun z => P z.1))

lemma costBind_fintype_spec_support {α β : Type*} [Fintype α] (μ : CostedPMF α)
    (K : α → CostedPMF β)
    (hμq : Summable (fun z => (μ z).toReal * (z.2.1 : ℝ)))
    (hμt : Summable (fun z => (μ z).toReal * (z.2.2 : ℝ)))
    (hKq : ∀ a : α, pmfProb μ (fun s => s.1 = a) ≠ 0 →
      Summable (fun z => (K a z).toReal * (z.2.1 : ℝ)))
    (hKt : ∀ a : α, pmfProb μ (fun s => s.1 = a) ≠ 0 →
      Summable (fun z => (K a z).toReal * (z.2.2 : ℝ))) :
    (∀ P : β → Prop, pmfProb (costBind μ K) (fun s => P s.1) =
      ∑ a : α, pmfProb μ (fun s => s.1 = a) * pmfProb (K a) (fun s => P s.1)) ∧
    Summable (fun z => (costBind μ K z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (costBind μ K) =
      pmfExpQueries μ + ∑ a : α, pmfProb μ (fun s => s.1 = a) * pmfExpQueries (K a) ∧
    Summable (fun z => (costBind μ K z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (costBind μ K) =
      pmfExpSteps μ + ∑ a : α, pmfProb μ (fun s => s.1 = a) * pmfExpSteps (K a) := by
  classical
  have hpos : ∀ s : α × ℕ × ℕ, μ s ≠ 0 → pmfProb μ (fun w => w.1 = s.1) ≠ 0 := fun s hs => by
    have hsp : 0 < (μ s).toReal := ENNReal.toReal_pos hs (μ.apply_ne_top s)
    have hge : (μ s).toReal ≤ pmfProb μ (fun w => w.1 = s.1) := by
      unfold pmfProb pmfExp
      calc (μ s).toReal = (μ s).toReal * (@ite ℝ (s.1 = s.1) (Classical.propDecidable _) 1 0) :=
            by simp
        _ ≤ _ := (summable_indicator_pmf μ (fun w => w.1 = s.1)).le_tsum s
            (fun _ _ => by split_ifs <;> positivity)
    linarith
  have ⟨s₀, hs₀⟩ : ∃ s₀ : α × ℕ × ℕ, μ s₀ ≠ 0 := by
    by_contra hall
    have hz : ∀ s, μ s = 0 := fun s => by_contra fun hne => hall ⟨s, hne⟩
    have h1 := μ.tsum_coe; simp [hz] at h1
  let K' : α → CostedPMF β := fun a => if pmfProb μ (fun w => w.1 = a) ≠ 0 then K a else K s₀.1
  have heq : costBind μ K = costBind μ K' := by
    ext z; simp only [costBind, PMF.bind_apply]; refine tsum_congr fun s => ?_
    by_cases hs : μ s = 0
    · simp [hs]
    · simp [K', hpos s hs]
  have hsp := costBind_fintype_spec μ K' hμq hμt
    (fun a => by
      dsimp only [K']; split_ifs with h
      · exact hKq a h
      · exact hKq s₀.1 (hpos s₀ hs₀))
    (fun a => by
      dsimp only [K']; split_ifs with h
      · exact hKt a h
      · exact hKt s₀.1 (hpos s₀ hs₀))
  rw [← heq] at hsp
  have hsum : ∀ F : CostedPMF β → ℝ, ∑ a : α, pmfProb μ (fun s => s.1 = a) * F (K' a) =
      ∑ a : α, pmfProb μ (fun s => s.1 = a) * F (K a) := fun F =>
    Finset.sum_congr rfl fun a _ => by
      by_cases h : pmfProb μ (fun s => s.1 = a) = 0 <;> simp [K', h]
  exact ⟨fun P => (hsp.1 P).trans (hsum fun ν => pmfProb ν (fun s => P s.1)), hsp.2.1,
    hsp.2.2.1.trans (by rw [hsum pmfExpQueries]), hsp.2.2.2.1,
    hsp.2.2.2.2.trans (by rw [hsum pmfExpSteps])⟩

lemma fairCoin_bind_spec {β : Type*} (K : Bool → CostedPMF β)
    (hKq : ∀ b : Bool, Summable (fun z => (K b z).toReal * (z.2.1 : ℝ)))
    (hKt : ∀ b : Bool, Summable (fun z => (K b z).toReal * (z.2.2 : ℝ))) :
    (∀ P : β → Prop, pmfProb ((uniformPMF Bool).bind K) (fun s => P s.1) =
      (1 / 2 : ℝ) * pmfProb (K true) (fun s => P s.1) +
      (1 / 2 : ℝ) * pmfProb (K false) (fun s => P s.1)) ∧
    Summable (fun z => ((uniformPMF Bool).bind K z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries ((uniformPMF Bool).bind K) =
      (1 / 2 : ℝ) * pmfExpQueries (K true) + (1 / 2 : ℝ) * pmfExpQueries (K false) ∧
    Summable (fun z => ((uniformPMF Bool).bind K z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps ((uniformPMF Bool).bind K) =
      (1 / 2 : ℝ) * pmfExpSteps (K true) + (1 / 2 : ℝ) * pmfExpSteps (K false) := by
  have hhalf : ∀ b : Bool, (uniformPMF Bool b).toReal = (1 / 2 : ℝ) := fun b => by
    rw [uniformPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_bool]; norm_num
  have hbind : ∀ (h : β × ℕ × ℕ → ℝ), (∀ z, 0 ≤ h z) →
      (∀ b, Summable (fun z => (K b z).toReal * h z)) →
      Summable (fun z => ((uniformPMF Bool).bind K z).toReal * h z) ∧
      pmfExp ((uniformPMF Bool).bind K) h =
        (1 / 2 : ℝ) * pmfExp (K true) h + (1 / 2 : ℝ) * pmfExp (K false) h := fun h hh hs => by
    have hb := pmfExp_bind_nonneg (uniformPMF Bool) K hh hs (hasSum_fintype _).summable
    exact ⟨hb.1, by rw [hb.2]; unfold pmfExp; rw [tsum_fintype, Fintype.sum_bool, hhalf, hhalf]⟩
  have hq := hbind (fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hKq
  have ht := hbind (fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) hKt
  refine ⟨fun P => ?_, hq.1, hq.2, ht.1, ht.2⟩; unfold pmfProb; dsimp only
  exact (hbind (fun z => @ite ℝ (P z.1) (Classical.propDecidable _) 1 0)
    (fun _ => by split_ifs <;> norm_num) (fun _ => summable_indicator_pmf _ _)).2

lemma pmfExp_le_of_support_le {α : Type*} (μ : PMF α) (f : α → ℝ) (B : ℝ)
    (hs : Summable (fun z => (μ z).toReal * f z)) (hle : ∀ z ∈ μ.support, f z ≤ B) :
    pmfExp μ f ≤ B := by
  unfold pmfExp
  calc ∑' z, (μ z).toReal * f z ≤ ∑' z, (μ z).toReal * B := hs.tsum_le_tsum (fun z => by
        by_cases hz : z ∈ μ.support
        · exact mul_le_mul_of_nonneg_left (hle z hz) ENNReal.toReal_nonneg
        · simp [not_ne_iff.mp ((PMF.mem_support_iff μ z).not.mp hz)])
        ((pmf_toReal_summable μ).mul_right B)
    _ = B := by rw [tsum_mul_right, pmf_toReal_tsum, one_mul]

lemma seqKernel_qt_summable {α : Type*} [Finite α] (L : List (α → CostedPMF α))
    (hL : ∀ K ∈ L, ∀ x : α, Summable (fun z => (K x z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (K x z).toReal * (z.2.2 : ℝ))) :
    ∀ x : α, Summable (fun z => (seqKernel L x z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (seqKernel L x z).toReal * (z.2.2 : ℝ)) := by
  have : Fintype α := Fintype.ofFinite α
  induction L with
  | nil => intro x; exact ⟨(costPure_cost x).1, (costPure_cost x).2.2.1⟩
  | cons K rest ih =>
    intro x; have hK := hL K List.mem_cons_self x
    have hrest := ih (fun K' hK' => hL K' (List.mem_cons_of_mem K hK'))
    have hb := costBind_fintype_spec (K x) (seqKernel rest) hK.1 hK.2
      (fun y => (hrest y).1) (fun y => (hrest y).2)
    exact ⟨hb.2.1, hb.2.2.2.1⟩

end CostBindHelpers

/-! ### 3. Loop Linearity, Pointwise Domination, and `iterLoopOrPure` -/

section LoopLinearity

open scoped Classical in
/-- Wrapper around `iterLoopPMF` that requires no termination proof in its definition and reduces
definitionally to `iterLoopPMF` whenever `Tendsto (loopContMass step μ₀) atTop (𝓝 0)` holds. -/
@[expose] noncomputable def iterLoopOrPure {α : Type*} (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (fallback : α) : CostedPMF α :=
  if h : Tendsto (loopContMass step μ₀) atTop (𝓝 0) then iterLoopPMF step μ₀ h
  else costPure fallback

lemma loopContPMF_linear {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ)
    (s : Option (α × ℕ × ℕ)) :
    loopContPMF step μ₀ j s = ∑' x : α, μ₀ x * loopContPMF step (PMF.pure x) j s := by
  classical
  induction j generalizing s with
  | zero =>
    cases s with
    | none => simp [loopContPMF]
    | some z =>
      rcases z with ⟨y, q, t⟩
      simp only [loopContPMF, PMF.map_apply, PMF.pure_apply]
      by_cases hqt : q = 0 ∧ t = 0
      · rcases hqt with ⟨rfl, rfl⟩
        rw [tsum_eq_single y]
        · rw [tsum_eq_single y]
          · rw [tsum_eq_single y]
            · simp
            · intro a ha; simp [Ne.symm ha]
          · intro x hx
            refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun a => ?_)
            by_cases h1 : (some (y, 0, 0) : Option (α × ℕ × ℕ)) = some (a, 0, 0)
            · injection h1 with h1'; injection h1' with hya _
              have : a ≠ x := fun h2 => hx (hya.trans h2).symm
              simp [this]
            · simp [h1]
        · intro a ha; simp [Ne.symm ha]
      · have hne : ∀ a : α, (some (y, q, t) : Option (α × ℕ × ℕ)) ≠ some (a, 0, 0) :=
          fun a h => by
            injection h with h1; injection h1 with _ h2
            exact hqt ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
        simp [hne]
  | succ k ih =>
    simp only [loopContPMF, PMF.bind_apply]
    simp_rw [ih, ← ENNReal.tsum_mul_right]; rw [tsum_comm]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => mul_assoc _ _ _

lemma loopRetWeight_linear {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ)
    (z : α × ℕ × ℕ) :
    loopRetWeight step μ₀ j z = ∑' x : α, μ₀ x * loopRetWeight step (PMF.pure x) j z := by
  unfold loopRetWeight; simp_rw [loopContPMF_linear step μ₀ j, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]; refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => mul_assoc _ _ _

lemma loopContLaw_linear {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α) (j : ℕ)
    (y : α) :
    loopContLaw step μ₀ j y = ∑' x : α, μ₀ x * loopContLaw step (PMF.pure x) j y := by
  unfold loopContLaw; simp_rw [loopContPMF_linear step μ₀ j]; rw [tsum_comm]
  exact tsum_congr fun _ => ENNReal.tsum_mul_left

lemma loopContLaw_mono_scale {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₁ μ₂ : PMF α)
    (K : ℝ≥0∞) (h : ∀ x, μ₁ x ≤ K * μ₂ x) (j : ℕ) :
    ∀ y, loopContLaw step μ₁ j y ≤ K * loopContLaw step μ₂ j y := by
  induction j with
  | zero => intro y; simpa [loopContLaw_zero] using h y
  | succ k ih =>
    intro y; rw [loopContLaw_succ, loopContLaw_succ, ← ENNReal.tsum_mul_left]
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
    simpa using ENNReal.Tendsto.const_mul hterm (Or.inr hK)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun _ => zero_le) hle

lemma costed_fst_toReal_eq_pmfProb {α : Type*} (μ : CostedPMF α) (a : α) :
    (∑' p : ℕ × ℕ, μ (a, p.1, p.2)).toReal = pmfProb μ (fun s => s.1 = a) := by
  classical
  have h1 : ∑' p : ℕ × ℕ, μ (a, p.1, p.2) = ∑' z : α × ℕ × ℕ, if z.1 = a then μ z else 0 := by
    symm; rw [tsum_prod', tsum_eq_single a]
    · simp
    · intro b hb; exact tsum_eq_zero_iff.mpr fun p => by simp [hb]
  rw [h1, ENNReal.tsum_toReal_eq fun z => by by_cases h : z.1 = a <;> simp [h, PMF.apply_ne_top]]
  unfold pmfProb pmfExp; exact tsum_congr fun z => by by_cases h : z.1 = a <;> simp [h]

lemma stepRetProb_eq_ofReal_pmfProb {α : Type*} (step : α → CostedPMF (α ⊕ α)) (x y : α) :
    stepRetProb step x y = ENNReal.ofReal (pmfProb (step x) (fun s => s.1 = Sum.inl y)) := by
  have hle : stepRetProb step x y ≤ 1 := by
    unfold stepRetProb
    calc ∑' p : ℕ × ℕ, step x (Sum.inl y, p.1, p.2)
        ≤ ∑' z : (α ⊕ α) × ℕ × ℕ, step x z := by
          conv_rhs => rw [tsum_prod']
          exact le_tsum (fun a => ∑' p : ℕ × ℕ, step x (a, p.1, p.2)) (Sum.inl y)
      _ = 1 := (step x).tsum_coe
  unfold stepRetProb at hle ⊢
  rw [← costed_fst_toReal_eq_pmfProb (step x) (Sum.inl y),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)]

lemma stepContProb_eq_ofReal_pmfProb {α : Type*} (step : α → CostedPMF (α ⊕ α)) (x y : α) :
    stepContProb step x y = ENNReal.ofReal (pmfProb (step x) (fun s => s.1 = Sum.inr y)) := by
  have hle : stepContProb step x y ≤ 1 := by
    unfold stepContProb
    calc ∑' p : ℕ × ℕ, step x (Sum.inr y, p.1, p.2)
        ≤ ∑' z : (α ⊕ α) × ℕ × ℕ, step x z := by
          conv_rhs => rw [tsum_prod']
          exact le_tsum (fun a => ∑' p : ℕ × ℕ, step x (a, p.1, p.2)) (Sum.inr y)
      _ = 1 := (step x).tsum_coe
  unfold stepContProb at hle ⊢
  rw [← costed_fst_toReal_eq_pmfProb (step x) (Sum.inr y),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)]

lemma iterLoopPMF_linear {α : Type*} (step : α → CostedPMF (α ⊕ α)) (μ₀ : PMF α)
    (hterm₀ : Tendsto (loopContMass step μ₀) atTop (𝓝 0))
    (hterm : ∀ x : α, Tendsto (loopContMass step (PMF.pure x)) atTop (𝓝 0)) (z : α × ℕ × ℕ) :
    iterLoopPMF step μ₀ hterm₀ z =
      ∑' x : α, μ₀ x * iterLoopPMF step (PMF.pure x) (hterm x) z := by
  change (∑' j, loopRetWeight step μ₀ j z) =
    ∑' x : α, μ₀ x * (∑' j, loopRetWeight step (PMF.pure x) j z)
  simp_rw [loopRetWeight_linear step μ₀]
  rw [tsum_comm]; exact tsum_congr fun _ => ENNReal.tsum_mul_left

lemma iterLoopPMF_marginal_avg {α : Type*} [Fintype α] (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (hterm₀ : Tendsto (loopContMass step μ₀) atTop (𝓝 0))
    (hterm : ∀ x : α, Tendsto (loopContMass step (PMF.pure x)) atTop (𝓝 0)) (y : α) :
    ∑ x : α, (μ₀ x).toReal * pmfProb (iterLoopPMF step (PMF.pure x) (hterm x)) (fun s => s.1 = y) =
      (∑' j : ℕ, loopRetLaw step μ₀ j y).toReal := by
  simp_rw [← costed_fst_toReal_eq_pmfProb _ y]
  have hsum_enn : ∑' j : ℕ, loopRetLaw step μ₀ j y =
      ∑ x : α, μ₀ x * ∑' p : ℕ × ℕ, iterLoopPMF step (PMF.pure x) (hterm x) (y, p.1, p.2) := by
    rw [← iterLoopPMF_marginal step μ₀ hterm₀ y]
    simp_rw [iterLoopPMF_linear step μ₀ hterm₀ hterm]
    rw [tsum_comm, tsum_fintype]
    exact Finset.sum_congr rfl fun _ _ => ENNReal.tsum_mul_left
  rw [hsum_enn, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul.symm
  · intro x _
    have hle1 : ∑' p : ℕ × ℕ, iterLoopPMF step (PMF.pure x) (hterm x) (y, p.1, p.2) ≤ 1 := by
      calc _ ≤ ∑' z : α × ℕ × ℕ, iterLoopPMF step (PMF.pure x) (hterm x) z := by
              conv_rhs => rw [tsum_prod']
              exact le_tsum (fun a => ∑' p : ℕ × ℕ,
                iterLoopPMF step (PMF.pure x) (hterm x) (a, p.1, p.2)) y
        _ = 1 := (iterLoopPMF step (PMF.pure x) (hterm x)).tsum_coe
    exact ENNReal.mul_ne_top (μ₀.apply_ne_top x) (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)

lemma iterLoopPMF_cost_avg_le {α : Type*} [Fintype α] (step : α → CostedPMF (α ⊕ α))
    (μ₀ : PMF α) (hterm₀ : Tendsto (loopContMass step μ₀) atTop (𝓝 0))
    (hterm : ∀ x : α, Tendsto (loopContMass step (PMF.pure x)) atTop (𝓝 0))
    (f : ℕ × ℕ → ℕ) (hf0 : f (0, 0) = 0)
    (hf_add : ∀ p₁ p₂, f (p₁.1 + p₂.1, p₁.2 + p₂.2) = f p₁ + f p₂)
    (hs_all : ∀ x : α, Summable (fun z : α × ℕ × ℕ =>
      (iterLoopPMF step (PMF.pure x) (hterm x) z).toReal * (f z.2 : ℝ)))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hbound : ∑' j : ℕ, ∑' x : α, loopContLaw step μ₀ j x *
        (∑' w : (α ⊕ α) × ℕ × ℕ, step x w * (f w.2 : ℝ≥0∞)) ≤ ENNReal.ofReal B) :
    ∑ x : α, (μ₀ x).toReal * pmfExp (iterLoopPMF step (PMF.pure x) (hterm x))
      (fun z => (f z.2 : ℝ)) ≤ B := by
  have hc0 : ((f (0, 0) : ℕ) : ℝ≥0∞) = 0 := by rw [hf0]; simp
  have hc_add : ∀ p₁ p₂ : ℕ × ℕ,
      ((f (p₁.1 + p₂.1, p₁.2 + p₂.2) : ℕ) : ℝ≥0∞) = (f p₁ : ℝ≥0∞) + (f p₂ : ℝ≥0∞) :=
    fun p₁ p₂ => by rw [hf_add, Nat.cast_add]
  have hwald := (iterLoopPMF_exp_cost_le step μ₀ hterm₀ (fun p => (f p : ℝ≥0∞)) hc0 hc_add).trans
    hbound
  have hlin : ∑' z : α × ℕ × ℕ, iterLoopPMF step μ₀ hterm₀ z * (f z.2 : ℝ≥0∞) =
      ∑ x : α, μ₀ x * ∑' z : α × ℕ × ℕ,
        iterLoopPMF step (PMF.pure x) (hterm x) z * (f z.2 : ℝ≥0∞) := by
    simp_rw [iterLoopPMF_linear step μ₀ hterm₀ hterm, ← ENNReal.tsum_mul_right]
    rw [tsum_comm, tsum_fintype]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => mul_assoc _ _ _
  rw [hlin] at hwald
  have hrew : ∀ x : α,
      μ₀ x * (∑' z : α × ℕ × ℕ, iterLoopPMF step (PMF.pure x) (hterm x) z * (f z.2 : ℝ≥0∞)) =
      ENNReal.ofReal ((μ₀ x).toReal *
        pmfExp (iterLoopPMF step (PMF.pure x) (hterm x)) (fun z => (f z.2 : ℝ))) := fun x => by
    rw [tsum_ennreal_eq_ofReal_pmfExp (iterLoopPMF step (PMF.pure x) (hterm x))
        (fun z => f z.2) (hs_all x),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ₀.apply_ne_top x)]
  simp_rw [hrew] at hwald
  have hnn : ∀ x ∈ (Finset.univ : Finset α),
      0 ≤ (μ₀ x).toReal *
        pmfExp (iterLoopPMF step (PMF.pure x) (hterm x)) (fun z => (f z.2 : ℝ)) :=
    fun x _ => mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun z => by positivity)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn] at hwald
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp hwald

lemma iterLoopPMF_summable_of_contMass_tsum {α : Type*} [Finite α]
    (step : α → CostedPMF (α ⊕ α)) (x : α)
    (hterm : Tendsto (loopContMass step (PMF.pure x)) atTop (𝓝 0))
    (hcont_fin : ∑' j : ℕ, loopContMass step (PMF.pure x) j ≠ ⊤)
    (f : ℕ × ℕ → ℕ) (hf0 : f (0, 0) = 0)
    (hf_add : ∀ p₁ p₂, f (p₁.1 + p₂.1, p₁.2 + p₂.2) = f p₁ + f p₂)
    (hstep_summ : ∀ y : α, Summable (fun w : (α ⊕ α) × ℕ × ℕ => (step y w).toReal * (f w.2 : ℝ))) :
    Summable (fun z : α × ℕ × ℕ =>
      (iterLoopPMF step (PMF.pure x) hterm z).toReal * (f z.2 : ℝ)) := by
  have : Fintype α := Fintype.ofFinite α
  have hc0 : ((f (0, 0) : ℕ) : ℝ≥0∞) = 0 := by rw [hf0]; simp
  have hc_add : ∀ p₁ p₂ : ℕ × ℕ,
      ((f (p₁.1 + p₂.1, p₁.2 + p₂.2) : ℕ) : ℝ≥0∞) = (f p₁ : ℝ≥0∞) + (f p₂ : ℝ≥0∞) :=
    fun p₁ p₂ => by rw [hf_add, Nat.cast_add]
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : α,
      ∑' w : (α ⊕ α) × ℕ × ℕ, step y w * (f w.2 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    by_cases hne : (Finset.univ : Finset α).Nonempty
    · let g : α → ℝ := fun y => pmfExp (step y) (fun w => (f w.2 : ℝ))
      have hg0 : ∀ y, 0 ≤ g y := fun y => tsum_nonneg fun _ =>
        mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      refine ⟨Finset.univ.sup' hne g,
        (hg0 hne.choose).trans (Finset.le_sup' g hne.choose_spec), fun y => ?_⟩
      rw [tsum_ennreal_eq_ofReal_pmfExp (step y) (fun w => f w.2) (hstep_summ y)]
      exact ENNReal.ofReal_le_ofReal (Finset.le_sup' g (Finset.mem_univ y))
    · exact ⟨0, le_rfl, fun y => absurd ⟨y, Finset.mem_univ y⟩ hne⟩
  rcases hM with ⟨M, _, hM_le⟩
  have hwald := iterLoopPMF_exp_cost_le step (PMF.pure x) hterm (fun p => (f p : ℝ≥0∞)) hc0 hc_add
  have hfin : ∑' z : α × ℕ × ℕ, iterLoopPMF step (PMF.pure x) hterm z * (f z.2 : ℝ≥0∞) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hcont_fin (@ENNReal.ofReal_ne_top M))
      (hwald.trans ?_)
    calc ∑' j : ℕ, ∑' y : α, loopContLaw step (PMF.pure x) j y *
            (∑' w : (α ⊕ α) × ℕ × ℕ, step y w * (f w.2 : ℝ≥0∞))
        ≤ ∑' j : ℕ, ∑' y : α, loopContLaw step (PMF.pure x) j y * ENNReal.ofReal M :=
          tsum_le_tsum fun j => tsum_le_tsum fun y => mul_le_mul' le_rfl (hM_le y)
      _ = (∑' j : ℕ, loopContMass step (PMF.pure x) j) * ENNReal.ofReal M := by
          simp_rw [ENNReal.tsum_mul_right, ← loopContMass_eq_tsum_law]
  have hs := ENNReal.summable_toReal hfin
  have hterm_eq : ∀ z : α × ℕ × ℕ,
      (iterLoopPMF step (PMF.pure x) hterm z * (f z.2 : ℝ≥0∞)).toReal =
      (iterLoopPMF step (PMF.pure x) hterm z).toReal * (f z.2 : ℝ) := fun z => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  simpa only [hterm_eq] using hs

end LoopLinearity

/-! ### 4. One-Pass Kernel Definitions (`updatePassPMF`) -/

section UpdatePassDef

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

/-- Local uniform redraw and recursive insertions stage of Algorithm 4 (Lines 14–15). -/
@[expose] noncomputable def updateRedrawPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (childUpd : (𝒟 : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (T' : Finset C) (X' : Assignment V Q) : CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
  costBind (localUnifRedrawPMF Φ 𝒞 c₀ T' X') fun X₁ =>
    let L := nbrTwoList Φ 𝒞 c₀ T'
    let insList := (List.finRange L.length).map fun i =>
      childUpd (nbrTwoPrefix Φ 𝒞 c₀ T' (i.1 + 1)) (L[i.1]'i.2) true
    costMap 0 Sum.inr (seqKernel insList X₁)

/-- Post-`Route` stage of Algorithm 4 (Lines 12–15). -/
@[expose] noncomputable def updatePostRoutePMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (op : Bool)
    (childUpd : (𝒟 : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (T : Finset C) (X : Assignment V Q) : CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
  costBind (routePMF Φ 𝒞 c₀ T X) fun p =>
    if !op && Odd p.1.card then costPure (Sum.inr p.2)
    else updateRedrawPMF Φ 𝒞 c₀ childUpd p.1 p.2

/-- Forward-transport stage of Algorithm 4 (Lines 8–15) for a fixed tree `T`. -/
@[expose] noncomputable def updateTreeBranchPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (op : Bool)
    (childUpd : (𝒟 : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (T : Finset C) (X : Assignment V Q) : CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
  let L := nbrTwoList Φ 𝒞 c₀ T
  let remList := (List.finRange L.length).reverse.map fun i =>
    childUpd (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1)) (L[i.1]'i.2) false
  costBind (seqKernel remList X) fun X₁ =>
    costBind (localCondDrawPMF Φ 𝒞 c₀ T X₁) fun X₂ =>
      updatePostRoutePMF Φ 𝒞 c₀ op childUpd T X₂

/-- Post-`Propose` branching kernel of one outer iteration of Algorithm 4 (`Update`). -/
@[expose] noncomputable def updatePassKernel (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (op : Bool)
    (childUpd : (𝒟 : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (X : Assignment V Q) (optT : Option (Finset C)) :
    CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
  match op, optT with
  | false, some T =>
    if Even T.card then addCost 0 1 (costPure (Sum.inl X))
    else (uniformPMF Bool).bind fun heads =>
      addCost 0 1 (if heads then costPure (Sum.inr X)
        else updateTreeBranchPMF Φ 𝒞 c₀ false childUpd T X)
  | false, none =>
    (uniformPMF Bool).bind fun heads =>
      addCost 0 1 (if heads then costPure (Sum.inr X) else costPure (Sum.inl X))
  | true, _ =>
    (uniformPMF Bool).bind fun heads =>
      if heads then
        addCost 1 (Φ.maxWidth 𝒞 + 1) (if Φ.satisfies c₀ X then costPure (Sum.inl X)
          else updatePostRoutePMF Φ 𝒞 c₀ true childUpd {c₀} X)
      else
        addCost 0 1 (match optT with
          | some T => if Even T.card then updateTreeBranchPMF Φ 𝒞 c₀ true childUpd T X
              else costPure (Sum.inr X)
          | none => costPure (Sum.inr X))

/-- One outer iteration of Algorithm 4 (`Update`), guarded outside `solSet (𝒞.erase c₀)`. -/
@[expose] noncomputable def updatePassPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (op : Bool)
    (childUpd : (𝒟 : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q))
    (X : Assignment V Q) : CostedPMF (Assignment V Q ⊕ Assignment V Q) :=
  if X ∈ Φ.solSet (𝒞.erase c₀) then
    costBind (proposePMF Φ 𝒞 c₀) (updatePassKernel Φ 𝒞 c₀ op childUpd X)
  else costPure (Sum.inl X)

end UpdatePassDef

/-! ### 5. Component-Level One-Pass Transport and Cost Averaging Lemmas -/

section UpdatePassComponents

variable {V : Type*} {Q : V → Type*} {C : Type*}

/-- Inductive correctness and expected-cost specification for recursive `childUpd` calls on all
strict subfamilies `ℰ ⊂ 𝒟`. -/
@[expose] def ChildUpdOK [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [DecidableEq C] (Φ : CSPFormula V Q C) (𝒟 : Finset C)
    (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)) (Q_upd T_upd : ℝ) : Prop :=
  ∀ ℰ ⊆ 𝒟, ℰ.card < 𝒟.card → ∀ d ∈ ℰ,
    (∀ Y, ∑ X, Φ.solMeasure (ℰ.erase d) X *
      pmfProb (childUpd ℰ d true X) (fun s => s.1 = Y) = Φ.solMeasure ℰ Y) ∧
    (∀ Y, ∑ X, Φ.solMeasure ℰ X *
      pmfProb (childUpd ℰ d false X) (fun s => s.1 = Y) = Φ.solMeasure (ℰ.erase d) Y) ∧
    (∑ X, Φ.solMeasure (ℰ.erase d) X * pmfExpQueries (childUpd ℰ d true X) ≤ Q_upd) ∧
    (∑ X, Φ.solMeasure (ℰ.erase d) X * pmfExpSteps (childUpd ℰ d true X) ≤ T_upd) ∧
    (∑ X, Φ.solMeasure ℰ X * pmfExpQueries (childUpd ℰ d false X) ≤ Q_upd) ∧
    (∑ X, Φ.solMeasure ℰ X * pmfExpSteps (childUpd ℰ d false X) ≤ T_upd)

/-- Uniform query- and step-cost summability hypothesis for a recursive `childUpd` kernel. -/
@[expose] def ChildUpdSumm (childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
    CostedPMF (Assignment V Q)) : Prop :=
  ∀ ℰ d op' X, Summable (fun z => (childUpd ℰ d op' X z).toReal * (z.2.1 : ℝ)) ∧
    Summable (fun z => (childUpd ℰ d op' X z).toReal * (z.2.2 : ℝ))

private lemma mem_twoTrees_iff [DecidableEq V]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔ T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [CSPFormula.twoTrees]

lemma singleton_mem_twoTrees [DecidableEq V]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C} (hc₀ : c₀ ∈ 𝒞) :
    ({c₀} : Finset C) ∈ Φ.twoTrees 𝒞 c₀ := by
  rw [mem_twoTrees_iff]
  refine ⟨Finset.singleton_subset_iff.mpr hc₀, Finset.mem_singleton_self c₀,
    Finset.singleton_nonempty c₀, fun u hu v hv => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact (Φ.depGraph 𝒞).loopless.irrefl _
  · have : Nonempty ↑({c₀} : Finset C) := ⟨⟨c₀, Finset.mem_coe.mpr (Finset.mem_singleton_self c₀)⟩⟩
    exact SimpleGraph.Connected.mk fun a b => by
      have : a = b := Subtype.ext
        ((Finset.mem_singleton.mp (Finset.mem_coe.mp a.2)).trans
          (Finset.mem_singleton.mp (Finset.mem_coe.mp b.2)).symm)
      subst this; exact SimpleGraph.Reachable.refl a

lemma treeEvent_nonempty_of_treeWeight_ne_zero [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
    [DecidableEq C] [LinearOrder C] (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hw : treeWeight Φ 𝒞 c₀ T ≠ 0) : (treeEvent Φ 𝒞 c₀ T).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  exact hw (by simp [treeWeight, uniformProb, hemp])

lemma pmfProb_eq_sum_fst {α : Type*} [Fintype α] (μ : CostedPMF α) :
    ∑ a : α, pmfProb μ (fun s => s.1 = a) = 1 := by
  classical
  have hterm : ∀ a : α, pmfProb μ (fun s => s.1 = a) =
      ∑' s : α × ℕ × ℕ, (μ s).toReal * (@ite ℝ (s.1 = a) (Classical.propDecidable _) 1 0) :=
    fun _ => rfl
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum fun a _ => summable_indicator_pmf μ (fun s => s.1 = a)]
  simp_rw [fun s : α × ℕ × ℕ => show ∑ a : α,
    (μ s).toReal * (@ite ℝ (s.1 = a) (Classical.propDecidable _) 1 0) = (μ s).toReal by
      rw [Finset.sum_eq_single s.1]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h]
  exact pmf_toReal_tsum μ

private lemma sum_swap_push {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → ℝ) (K : α → β → ℝ) (ν : β → ℝ)
    (htrans : ∀ y, ∑ x, μ x * K x y = ν y) (g : β → ℝ) :
    ∑ x, μ x * (∑ y, K x y * g y) = ∑ y, ν y * g y := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← htrans y, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma qt_summable_of_finite_support {α : Type*} (μ : CostedPMF α)
    (hfin : μ.support.Finite) :
    Summable (fun z => (μ z).toReal * (z.2.1 : ℝ)) ∧
    Summable (fun z => (μ z).toReal * (z.2.2 : ℝ)) :=
  have hsub : ∀ f : α × ℕ × ℕ → ℝ, Summable (fun z => (μ z).toReal * f z) := fun f =>
    summable_of_ne_finset_zero (s := hfin.toFinset) fun z hz => by
      have h0 : μ z = 0 := not_ne_iff.mp ((PMF.mem_support_iff μ z).not.mp (by simpa using hz))
      simp [h0]
  ⟨hsub _, hsub _⟩

lemma routePMF_qt_summable [DecidableEq V] [Fintype C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) (X : Assignment V Q) :
    Summable (fun z => (routePMF Φ 𝒞 c₀ T X z).toReal * (z.2.1 : ℝ)) ∧
    Summable (fun z => (routePMF Φ 𝒞 c₀ T X z).toReal * (z.2.2 : ℝ)) :=
  qt_summable_of_finite_support _ (by
    unfold routePMF; dsimp only; split_ifs
    · exact (Set.finite_range _).subset fun s hs => by
        obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs; exact ⟨c, rfl⟩
    · simp [PMF.support_pure])

private lemma localUnifRedrawPMF_qt_summable [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) (X : Assignment V Q) :
    Summable (fun z => (localUnifRedrawPMF Φ 𝒞 c₀ T X z).toReal * (z.2.1 : ℝ)) ∧
    Summable (fun z => (localUnifRedrawPMF Φ 𝒞 c₀ T X z).toReal * (z.2.2 : ℝ)) :=
  qt_summable_of_finite_support _ (by
    unfold localUnifRedrawPMF
    exact (Set.finite_range _).subset fun s hs => by
      obtain ⟨σ, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs; exact ⟨σ, rfl⟩)

private lemma routePMF_sum_pair [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [Fintype C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) (X : Assignment V Q)
    (hX_pres : ∀ s ∈ (routePMF Φ 𝒞 c₀ T X).support, s.1.2 = X)
    (g : Finset C × Assignment V Q → ℝ) :
    ∑ p : Finset C × Assignment V Q,
      pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1 = p) * g p =
    ∑ T' : Finset C, pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') * g (T', X) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T' _ => (Finset.sum_eq_single X (fun X' _ hne => ?_)
    (fun h => absurd (Finset.mem_univ X) h)).trans ?_
  · have hz : pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1 = (T', X')) = 0 := by
      unfold pmfProb pmfExp
      refine (tsum_congr fun s => ?_).trans tsum_zero
      by_cases hs : s ∈ (routePMF Φ 𝒞 c₀ T X).support
      · have : s.1 ≠ (T', X') := fun h => hne ((congrArg Prod.snd h).symm.trans (hX_pres s hs))
        simp [this]
      · simp [not_ne_iff.mp ((PMF.mem_support_iff _ s).not.mp hs)]
    rw [hz, zero_mul]
  · congr 1; unfold pmfProb pmfExp; refine tsum_congr fun s => ?_
    by_cases hs : s ∈ (routePMF Φ 𝒞 c₀ T X).support
    · have hiff : s.1 = (T', X) ↔ s.1.1 = T' :=
        ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (hX_pres s hs)⟩
      by_cases h1 : s.1.1 = T' <;> simp [hiff, h1]
    · simp [not_ne_iff.mp ((PMF.mem_support_iff _ s).not.mp hs)]

lemma routePMF_transport_fn [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [Fintype C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (X : Assignment V Q)
    (hX_pres : ∀ T s, s ∈ (routePMF Φ 𝒞 c₀ T X).support → s.1.2 = X)
    (ν_in ν_out : Finset C → Assignment V Q → ℝ)
    (hnn : ∀ T ∈ Φ.twoTrees 𝒞 c₀, 0 ≤ ν_in T X)
    (hbal : ∑ T ∈ Φ.twoTrees 𝒞 c₀, ν_in T X = ∑ T' ∈ Φ.twoTrees 𝒞 c₀, ν_out T' X)
    (htrans : ∀ T' ∈ Φ.twoTrees 𝒞 c₀, ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') = ν_out T' X)
    (g : Finset C → Assignment V Q → ℝ) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀, ν_in T X * (∑ p : Finset C × Assignment V Q,
      pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1 = p) * g p.1 p.2) =
    ∑ T' ∈ Φ.twoTrees 𝒞 c₀, ν_out T' X * g T' X := by
  have hsum1 : ∀ T, ∑ T' : Finset C, pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') = 1 :=
    fun T => by
      have h := routePMF_sum_pair Φ 𝒞 c₀ T X (hX_pres T) (fun _ => 1)
      simp only [mul_one] at h; rw [← h]; exact pmfProb_eq_sum_fst _
  have hout_zero : ∀ T' ∉ Φ.twoTrees 𝒞 c₀, ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') = 0 := by
    have htot : ∑ T' : Finset C, ∑ T ∈ Φ.twoTrees 𝒞 c₀,
          ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') =
        ∑ T' ∈ Φ.twoTrees 𝒞 c₀, ∑ T ∈ Φ.twoTrees 𝒞 c₀,
          ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') := by
      rw [Finset.sum_comm,
        Finset.sum_congr rfl fun T _ => by rw [← Finset.mul_sum, hsum1 T, mul_one], hbal]
      exact (Finset.sum_congr rfl fun T' hT' => htrans T' hT').symm
    have hsdiff := Finset.sum_sdiff (Finset.subset_univ (Φ.twoTrees 𝒞 c₀))
      (f := fun T' => ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T'))
    have hsdiff_zero : ∑ T' ∈ Finset.univ \ Φ.twoTrees 𝒞 c₀, ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') = 0 := by linarith
    intro T' hT'
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun T hT => mul_nonneg (hnn T hT) (pmfProb_nonneg _ _))).mp hsdiff_zero
      T' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ T', hT'⟩)
  have hstep : ∑ T ∈ Φ.twoTrees 𝒞 c₀, ν_in T X * (∑ p : Finset C × Assignment V Q,
        pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1 = p) * g p.1 p.2) =
      ∑ T' : Finset C, (∑ T ∈ Φ.twoTrees 𝒞 c₀,
        ν_in T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T')) * g T' X := by
    rw [Finset.sum_congr rfl fun T _ => by
      rw [routePMF_sum_pair Φ 𝒞 c₀ T X (hX_pres T) (fun p => g p.1 p.2), Finset.mul_sum],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun T' _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by dsimp only; ring
  rw [hstep, ← Finset.sum_subset (Finset.subset_univ (Φ.twoTrees 𝒞 c₀))]
  · exact Finset.sum_congr rfl fun T' hT' => by rw [htrans T' hT']
  · intro T' _ hT'; rw [hout_zero T' hT', zero_mul]

lemma updatePostRoutePMF_pointwise [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (op : Bool)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} (hsumm : ChildUpdSumm childUpd)
    (T : Finset C) (X : Assignment V Q) :
    let post : Finset C × Assignment V Q → CostedPMF (Assignment V Q ⊕ Assignment V Q) := fun p =>
      if !op && Odd p.1.card then costPure (Sum.inr p.2)
      else updateRedrawPMF Φ 𝒟 c₀ childUpd p.1 p.2
    Summable (fun z => (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X z).toReal * (z.2.1 : ℝ)) ∧
    Summable (fun z => (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X z).toReal * (z.2.2 : ℝ)) ∧
    (∀ Y, pmfProb (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) (fun s => s.1 = Sum.inl Y) = 0) ∧
    (∀ Y, pmfProb (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) (fun s => s.1 = Sum.inr Y) =
      ∑ p : Finset C × Assignment V Q, pmfProb (routePMF Φ 𝒟 c₀ T X) (fun s => s.1 = p) *
        pmfProb (post p) (fun s => s.1 = Sum.inr Y)) ∧
    pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) =
      pmfExpQueries (routePMF Φ 𝒟 c₀ T X) + ∑ p : Finset C × Assignment V Q,
        pmfProb (routePMF Φ 𝒟 c₀ T X) (fun s => s.1 = p) * pmfExpQueries (post p) ∧
    pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) =
      pmfExpSteps (routePMF Φ 𝒟 c₀ T X) + ∑ p : Finset C × Assignment V Q,
        pmfProb (routePMF Φ 𝒟 c₀ T X) (fun s => s.1 = p) * pmfExpSteps (post p) := by
  classical
  intro post
  have hpost : ∀ p : Finset C × Assignment V Q,
      Summable (fun z => (post p z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (post p z).toReal * (z.2.2 : ℝ)) ∧
      (∀ Y, pmfProb (post p) (fun s => s.1 = Sum.inl Y) = 0) := by
    intro p; dsimp only [post]; split_ifs
    · refine ⟨(costPure_cost _).1, (costPure_cost _).2.2.1, fun Y => ?_⟩
      rw [costPure_prob (Sum.inr p.2) (fun x => x = Sum.inl Y)]; simp
    · have hl := localUnifRedrawPMF_qt_summable Φ 𝒟 c₀ p.1 p.2
      have hs := seqKernel_qt_summable
        ((List.finRange (nbrTwoList Φ 𝒟 c₀ p.1).length).map fun i =>
          childUpd (nbrTwoPrefix Φ 𝒟 c₀ p.1 (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ p.1)[i.1]'i.2) true)
        (fun K hK => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hK; exact hsumm _ _ _)
      have hb := costBind_fintype_spec (localUnifRedrawPMF Φ 𝒟 c₀ p.1 p.2) _ hl.1 hl.2
        (fun X₁ => (costMap_qt (Sum.inr : Assignment V Q → Assignment V Q ⊕ Assignment V Q) _
          (hs X₁).1 (hs X₁).2).1)
        (fun X₁ => (costMap_qt (Sum.inr : Assignment V Q → Assignment V Q ⊕ Assignment V Q) _
          (hs X₁).1 (hs X₁).2).2.2.1)
      refine ⟨hb.2.1, hb.2.2.2.1, fun Y => ?_⟩
      dsimp only [updateRedrawPMF]; rw [hb.1 (fun x => x = Sum.inl Y)]
      exact Finset.sum_eq_zero fun X₁ _ => by
        rw [costMap_prob _ _ (fun x => x = Sum.inl Y)]; simp [pmfProb, pmfExp]
  have hr := routePMF_qt_summable Φ 𝒟 c₀ T X
  have hb := costBind_fintype_spec (routePMF Φ 𝒟 c₀ T X) post hr.1 hr.2
    (fun p => (hpost p).1) (fun p => (hpost p).2.1)
  refine ⟨hb.2.1, hb.2.2.2.1, fun Y => ?_, fun Y => hb.1 (fun x => x = Sum.inr Y),
    hb.2.2.1, hb.2.2.2.2⟩
  change pmfProb (costBind (routePMF Φ 𝒟 c₀ T X) post) (fun s => s.1 = Sum.inl Y) = 0
  rw [hb.1 (fun x => x = Sum.inl Y)]
  exact Finset.sum_eq_zero fun p _ => by rw [(hpost p).2.2 Y, mul_zero]

section CoreHelpers

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [DecidableEq C] [LinearOrder C]

private lemma insList_transport (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdSumm childUpd) :
    let L := nbrTwoList Φ 𝒟 c₀ T
    let insList := (List.finRange L.length).map fun i =>
      childUpd (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (L[i.1]'i.2) true
    (∀ Y, ∑ X, Φ.solMeasure (nbrTwoBase Φ 𝒟 T) X *
      pmfProb (seqKernel insList X) (fun s => s.1 = Y) = Φ.solMeasure (𝒟.erase c₀) Y) ∧
    (∀ X, Summable (fun z => (seqKernel insList X z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (seqKernel insList X z).toReal * (z.2.2 : ℝ))) ∧
    (∑ X, Φ.solMeasure (nbrTwoBase Φ 𝒟 T) X * pmfExpQueries (seqKernel insList X) ≤
      (L.length : ℝ) * Q_upd) ∧
    (∑ X, Φ.solMeasure (nbrTwoBase Φ 𝒟 T) X * pmfExpSteps (seqKernel insList X) ≤
      (L.length : ℝ) * T_upd) := by
  intro L insList; have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
  have hlen : insList.length = L.length := by simp [insList]
  have hpref_len : nbrTwoPrefix Φ 𝒟 c₀ T L.length = 𝒟.erase c₀ :=
    nbrTwoPrefix_length Φ hT'.2.1 hT'.1
  let laws : Fin (insList.length + 1) → PMF (Assignment V Q) := fun j =>
    solMeasurePMF Φ (nbrTwoPrefix Φ 𝒟 c₀ T j.1)
      (hpos_D _ ((nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 j.1).trans (Finset.erase_subset _ _)))
  have htr := seqKernel_transport insList laws (fun _ => Q_upd) (fun _ => T_upd) (fun i => by
    have hi_lt : i.1 < L.length := hlen ▸ i.2
    have hget : insList[i.1]'i.2 =
        childUpd (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (L[i.1]'hi_lt) true := by
      simp only [insList, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    simp only [hget, laws, solMeasurePMF_toReal, Fin.val_castSucc, Fin.val_succ]
    rw [← nbrTwoPrefix_erase_getElem Φ 𝒟 c₀ T ⟨i.1, hi_lt⟩]
    have h := hchild _ ((nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 _).trans (Finset.erase_subset _ _))
      (nbrTwoPrefix_card_lt Φ hT'.2.1 hT'.1 _) _
      (nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T ⟨i.1, hi_lt⟩)
    exact ⟨h.1, fun X => hsumm _ _ true X, h.2.2.1, h.2.2.2.1⟩)
  simpa only [laws, solMeasurePMF_toReal, Fin.val_zero, Fin.val_last, hlen, nbrTwoPrefix_zero,
    hpref_len, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using htr

private lemma remList_transport (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdSumm childUpd) :
    let L := nbrTwoList Φ 𝒟 c₀ T
    let remList := (List.finRange L.length).reverse.map fun i =>
      childUpd (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (L[i.1]'i.2) false
    (∀ Y, ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
      pmfProb (seqKernel remList X) (fun s => s.1 = Y) = Φ.solMeasure (nbrTwoBase Φ 𝒟 T) Y) ∧
    (∀ X, Summable (fun z => (seqKernel remList X z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (seqKernel remList X z).toReal * (z.2.2 : ℝ))) ∧
    (∑ X, Φ.solMeasure (𝒟.erase c₀) X * pmfExpQueries (seqKernel remList X) ≤
      (L.length : ℝ) * Q_upd) ∧
    (∑ X, Φ.solMeasure (𝒟.erase c₀) X * pmfExpSteps (seqKernel remList X) ≤
      (L.length : ℝ) * T_upd) := by
  intro L remList; have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
  have hlen : remList.length = L.length := by simp [remList]
  have hpref_len : nbrTwoPrefix Φ 𝒟 c₀ T L.length = 𝒟.erase c₀ :=
    nbrTwoPrefix_length Φ hT'.2.1 hT'.1
  let laws : Fin (remList.length + 1) → PMF (Assignment V Q) := fun j =>
    solMeasurePMF Φ (nbrTwoPrefix Φ 𝒟 c₀ T (remList.length - j.1))
      (hpos_D _ ((nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 _).trans (Finset.erase_subset _ _)))
  have htr := seqKernel_transport remList laws (fun _ => Q_upd) (fun _ => T_upd) (fun i => by
    have hi_lt : i.1 < L.length := hlen ▸ i.2
    have hidx : L.length - 1 - i.1 < L.length := by omega
    have hget : remList[i.1]'i.2 =
        childUpd (nbrTwoPrefix Φ 𝒟 c₀ T (L.length - 1 - i.1 + 1))
          (L[L.length - 1 - i.1]'hidx) false := by
      simp only [remList, List.getElem_map, List.getElem_reverse, List.length_finRange,
        List.getElem_finRange, Fin.val_cast]
    simp only [hget, laws, solMeasurePMF_toReal,
      show remList.length - i.castSucc.1 = L.length - 1 - i.1 + 1 by
        simp only [Fin.val_castSucc, hlen]; omega,
      show remList.length - i.succ.1 = L.length - 1 - i.1 by simp only [Fin.val_succ, hlen]; omega]
    rw [← nbrTwoPrefix_erase_getElem Φ 𝒟 c₀ T ⟨L.length - 1 - i.1, hidx⟩]
    have h := hchild _ ((nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 _).trans (Finset.erase_subset _ _))
      (nbrTwoPrefix_card_lt Φ hT'.2.1 hT'.1 _) _
      (nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T ⟨L.length - 1 - i.1, hidx⟩)
    exact ⟨h.2.1, fun X => hsumm _ _ false X, h.2.2.2.2.1, h.2.2.2.2.2⟩)
  simpa only [laws, solMeasurePMF_toReal, Fin.val_zero, Fin.val_last, Nat.sub_zero, Nat.sub_self,
    hlen, nbrTwoPrefix_zero, hpref_len, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using htr

lemma onePass_numeric_bounds [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟) :
    let r := Φ.marginalViolProb 𝒟 c₀; let Γ : ℝ := ((D : ℝ) + 1) ^ 2
    (∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) * Γ ≤ 1 / 2 ∧
    (r + ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) * Γ ≤ 1 ∧
    ((D : ℝ) ^ 2 + 1) * (r + ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) ≤ 1 ∧
    (∑ T ∈ Φ.twoTrees 𝒟 c₀, ((k : ℝ) + 1) * ((D : ℝ) + 1) * (T.card : ℝ) *
      treeWeight Φ 𝒟 c₀ T) ≤ (1 / 2) * (((k : ℝ) + 1) * Γ) := by
  intro r Γ; set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  obtain ⟨hpΓ, _, hH_lt, _, _⟩ := lemma17_constants hLLL.p_nonneg hD hLLL.lll
  change p * Γ < 1 / 10.87 at hpΓ; change H < 9 / 8 at hH_lt
  have hmb := Φ.marginalViolProb_bounds hLLL hc₀
  have hr_le : r ≤ 1.2 * p := hmb.2.trans (by nlinarith [hLLL.violProb_le c₀ hc₀])
  have hcard_le : ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T ≤ (7 / 5) * p * H :=
    (Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left
      (treeWeight_le_pow Φ hLLL hD hT).2.2 (Nat.cast_nonneg _)).trans
      (sum_card_mul_pow_le Φ hLLL hD)
  have hsum_nn : 0 ≤ ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T :=
    Finset.sum_nonneg fun T hT => mul_nonneg (Nat.cast_nonneg _) (treeWeight_le_pow Φ hLLL hD hT).1
  have hpΓH : p * Γ * H ≤ (1 / 10.87) * (9 / 8) := by
    have := mul_le_mul_of_nonneg_left hH_lt.le
      (mul_nonneg hLLL.p_nonneg (sq_nonneg ((D : ℝ) + 1)))
    nlinarith
  have h1 : (∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) * Γ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hcard_le (sq_nonneg ((D : ℝ) + 1))
    linarith [show (7 / 5) * p * H * Γ = (7 / 5) * (p * Γ * H) by ring]
  have h2 : (r + ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) * Γ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hr_le (sq_nonneg ((D : ℝ) + 1)); linarith
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  refine ⟨h1, h2, by nlinarith [hmb.1, show (D : ℝ) ^ 2 + 1 ≤ Γ by dsimp [Γ]; nlinarith], ?_⟩
  rw [show ∑ T ∈ Φ.twoTrees 𝒟 c₀, ((k : ℝ) + 1) * ((D : ℝ) + 1) * (T.card : ℝ) *
      treeWeight Φ 𝒟 c₀ T = ((k : ℝ) + 1) * (((D : ℝ) + 1) *
      ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * treeWeight Φ 𝒟 c₀ T) by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  have := mul_le_mul_of_nonneg_right (show (D : ℝ) + 1 ≤ Γ by dsimp [Γ]; nlinarith) hsum_nn
  nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]

lemma updateTreeBranchPMF_avg [∀ v, Nonempty (Q v)] [Fintype C]
    (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C} (op : Bool)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) (hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ)
    (hE : (treeEvent Φ 𝒟 c₀ T).Nonempty)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdSumm childUpd) :
    let q_exp := ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒟 c₀ T).card : ℝ)) *
      (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒟 c₀ T)
    (∀ X, Summable (fun z => (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X z).toReal * (z.2.2 : ℝ)) ∧
      (∀ Y, pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)
        (fun s => s.1 = Sum.inl Y) = 0)) ∧
    (∀ Y, ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
        pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X) (fun s => s.1 = Sum.inr Y) =
      ∑ X, treeCondMeasure Φ 𝒟 c₀ T X *
        pmfProb (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) (fun s => s.1 = Sum.inr Y)) ∧
    (∑ X, Φ.solMeasure (𝒟.erase c₀) X *
        pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X) ≤
      ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * Q_upd + q_exp +
      ∑ X, treeCondMeasure Φ 𝒟 c₀ T X *
        pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)) ∧
    (∑ X, Φ.solMeasure (𝒟.erase c₀) X *
        pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X) ≤
      ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * T_upd + (((Φ.maxWidth 𝒟 : ℝ) + 1) * q_exp + 1) +
      ∑ X, treeCondMeasure Φ 𝒟 c₀ T X *
        pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)) := by
  intro q_exp
  have hrem := remList_transport Φ hT hpos_D hchild hsumm
  have hloc := localCondDrawPMF_spec Φ hT hpos_D hE
  have hpr := fun X => updatePostRoutePMF_pointwise Φ 𝒟 c₀ op hsumm T X
  let remList := (List.finRange (nbrTwoList Φ 𝒟 c₀ T).length).reverse.map fun i =>
    childUpd (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) false
  have hin := fun X₁ => costBind_fintype_spec (localCondDrawPMF Φ 𝒟 c₀ T X₁)
    (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T) (hloc.2 X₁).1 (hloc.2 X₁).2.2.1
    (fun X₂ => (hpr X₂).1) (fun X₂ => (hpr X₂).2.1)
  have hout := fun X => costBind_fintype_spec (seqKernel remList X)
    (fun X₁ => costBind (localCondDrawPMF Φ 𝒟 c₀ T X₁) (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T))
    (hrem.2.1 X).1 (hrem.2.1 X).2 (fun X₁ => (hin X₁).2.1) (fun X₁ => (hin X₁).2.2.2.1)
  have hbase1 : ∑ X₁ : Assignment V Q, Φ.solMeasure (nbrTwoBase Φ 𝒟 T) X₁ = 1 := by
    have hsub : nbrTwoBase Φ 𝒟 T ⊆ 𝒟 := Finset.sdiff_subset
    have h := pmf_toReal_tsum (solMeasurePMF Φ (nbrTwoBase Φ 𝒟 T) (hpos_D _ hsub))
    rw [tsum_fintype] at h; simpa only [solMeasurePMF_toReal] using h
  have hp1 := sum_swap_push (Φ.solMeasure (𝒟.erase c₀))
    (fun X X₁ => pmfProb (seqKernel remList X) (fun s => s.1 = X₁)) _ hrem.1
  have hp2 := sum_swap_push (Φ.solMeasure (nbrTwoBase Φ 𝒟 T))
    (fun X₁ X₂ => pmfProb (localCondDrawPMF Φ 𝒟 c₀ T X₁) (fun s => s.1 = X₂)) _ hloc.1
  have hdef : ∀ X, updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X =
      costBind (seqKernel remList X) fun X₁ =>
        costBind (localCondDrawPMF Φ 𝒟 c₀ T X₁) (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T) :=
    fun _ => rfl
  simp_rw [hdef]
  refine ⟨fun X => ⟨(hout X).2.1, (hout X).2.2.2.1, fun Y => ?_⟩, fun Y => ?_, ?_, ?_⟩
  · rw [(hout X).1 (fun x => x = Sum.inl Y)]
    exact Finset.sum_eq_zero fun X₁ _ => by
      rw [(hin X₁).1 (fun x => x = Sum.inl Y),
        Finset.sum_eq_zero fun X₂ _ => by rw [(hpr X₂).2.2.1 Y, mul_zero], mul_zero]
  · simp_rw [(hout _).1 (fun x => x = Sum.inr Y), (hin _).1 (fun x => x = Sum.inr Y)]
    rw [hp1, hp2]
  · simp_rw [(hout _).2.2.1, (hin _).2.2.1, (hloc.2 _).2.1]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hp1 (fun _ => q_exp), hp1, hp2, ← Finset.sum_mul, hbase1, one_mul]; linarith [hrem.2.2.1]
  · simp_rw [(hout _).2.2.2.2, (hin _).2.2.2.2, (hloc.2 _).2.2.2]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hp1 (fun _ => ((Φ.maxWidth 𝒟 : ℝ) + 1) * q_exp), hp1 (fun _ => (1 : ℝ)), hp1, hp2,
      ← Finset.sum_mul, ← Finset.sum_mul, hbase1, one_mul, one_mul]
    linarith [hrem.2.2.2]

lemma redraw_filter_avg [∀ v, Nonempty (Q v)] [Finite C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdSumm childUpd)
    (P : Finset C → Prop) [DecidablePred P] :
    (∀ Y, ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T' *
        (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X *
          pmfProb (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X) (fun s => s.1 = Sum.inr Y)) =
      (∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T') * Φ.solMeasure (𝒟.erase c₀) Y) ∧
    (∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T' *
        (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X *
          pmfExpQueries (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X)) ≤
      ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        ((nbrTwoList Φ 𝒟 c₀ T').length : ℝ) * treeWeight Φ 𝒟 c₀ T' * Q_upd) ∧
    (∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T' *
        (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X *
          pmfExpSteps (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X)) ≤
      ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        ((nbrTwoList Φ 𝒟 c₀ T').length : ℝ) * treeWeight Φ 𝒟 c₀ T' * T_upd) := by
  have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono hℰ)
  have hsingle : ∀ T' ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T' ≠ 0 →
      (∀ Y, ∑ X, treeCondMeasure Φ 𝒟 c₀ T' X *
          pmfProb (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X) (fun s => s.1 = Sum.inr Y) =
        Φ.solMeasure (𝒟.erase c₀) Y) ∧
      (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X *
          pmfExpQueries (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X) ≤
        ((nbrTwoList Φ 𝒟 c₀ T').length : ℝ) * Q_upd) ∧
      (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X *
          pmfExpSteps (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X) ≤
        (((Φ.maxWidth 𝒟 + 1) * (Φ.maxDepDeg 𝒟 + 1) * T'.card + 1 : ℕ) : ℝ) +
          ((nbrTwoList Φ 𝒟 c₀ T').length : ℝ) * T_upd) := by
    intro T' hT' hw
    have hred := localUnifRedrawPMF_spec Φ hT' hpos_D
      (treeEvent_nonempty_of_treeWeight_ne_zero Φ hw)
    have hins := insList_transport Φ hT' hpos_D hchild hsumm
    have hsum1 : ∑ X : Assignment V Q, treeCondMeasure Φ 𝒟 c₀ T' X = 1 := by
      have h := sum_treeCondMeasure Φ hT' hpos_D; rw [← Finset.mul_sum] at h
      exact mul_left_cancel₀ hw (h.trans (mul_one _).symm)
    have hqt := fun X₁ =>
      costMap_qt (Sum.inr : Assignment V Q → Assignment V Q ⊕ Assignment V Q) _
        (hins.2.1 X₁).1 (hins.2.1 X₁).2
    have hb := fun X => costBind_fintype_spec (localUnifRedrawPMF Φ 𝒟 c₀ T' X) _
      (hred.2 X).1 (hred.2 X).2.2.1 (fun X₁ => (hqt X₁).1) (fun X₁ => (hqt X₁).2.2.1)
    have hpush := sum_swap_push (treeCondMeasure Φ 𝒟 c₀ T')
      (fun X X₁ => pmfProb (localUnifRedrawPMF Φ 𝒟 c₀ T' X) (fun s => s.1 = X₁)) _ hred.1
    refine ⟨fun Y => ?_, ?_, ?_⟩
    · simp_rw [updateRedrawPMF, (hb _).1 (fun x => x = Sum.inr Y),
        costMap_prob _ _ (fun x => x = Sum.inr Y), Sum.inr.injEq]
      rw [hpush]; exact hins.1 Y
    · simp_rw [updateRedrawPMF, (hb _).2.2.1, (hred.2 _).2.1, zero_add, (hqt _).2.1]
      rw [hpush]; exact hins.2.2.1
    · simp_rw [updateRedrawPMF, (hb _).2.2.2.2, (hred.2 _).2.2.2, (hqt _).2.2.2, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
      rw [hpush]; linarith [hins.2.2.2]
  have hW_le : (Φ.maxWidth 𝒟 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Finset.sup_le fun c hc => hk c hc
  have hM_le : (Φ.maxDepDeg 𝒟 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast Finset.sup_le fun c hc => hLLL.depDeg_le c hc
  have hnum := onePass_numeric_bounds (k := k) Φ hLLL hD hc₀
  have hw_b := sum_treeWeight_bounds Φ hLLL hD (c₀ := c₀)
  refine ⟨fun Y => ?_, ?_, ?_⟩
  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun T' hT' => ?_
    by_cases hw : treeWeight Φ 𝒟 c₀ T' = 0
    · simp [hw]
    · rw [(hsingle T' (Finset.mem_filter.mp hT').1 hw).1 Y]
  · refine Finset.sum_le_sum fun T' hT' => ?_
    by_cases hw : treeWeight Φ 𝒟 c₀ T' = 0
    · simp [hw]
    · have hT'm := (Finset.mem_filter.mp hT').1
      have := mul_le_mul_of_nonneg_left (hsingle T' hT'm hw).2.1
        (treeWeight_le_pow Φ hLLL hD hT'm).1
      linarith
  · have hstep : ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T' *
          (∑ X, treeCondMeasure Φ 𝒟 c₀ T' X *
            pmfExpSteps (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X)) ≤
        ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P,
          (treeWeight Φ 𝒟 c₀ T' * (((k : ℝ) + 1) * ((D : ℝ) + 1) * (T'.card : ℝ) + 1) +
            ((nbrTwoList Φ 𝒟 c₀ T').length : ℝ) * treeWeight Φ 𝒟 c₀ T' * T_upd) := by
      refine Finset.sum_le_sum fun T' hT' => ?_
      by_cases hw : treeWeight Φ 𝒟 c₀ T' = 0
      · simp [hw]
      · have hT'm := (Finset.mem_filter.mp hT').1
        have h12 : ((Φ.maxWidth 𝒟 : ℝ) + 1) * ((Φ.maxDepDeg 𝒟 : ℝ) + 1) ≤
            ((k : ℝ) + 1) * ((D : ℝ) + 1) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (Φ.maxWidth 𝒟), Nat.cast_nonneg (α := ℝ) D]
        have hcast : (((Φ.maxWidth 𝒟 + 1) * (Φ.maxDepDeg 𝒟 + 1) * T'.card + 1 : ℕ) : ℝ) ≤
            ((k : ℝ) + 1) * ((D : ℝ) + 1) * (T'.card : ℝ) + 1 := by
          push_cast; linarith [mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg (α := ℝ) T'.card)]
        have hsum_le : ∑ X, treeCondMeasure Φ 𝒟 c₀ T' X *
              pmfExpSteps (updateRedrawPMF Φ 𝒟 c₀ childUpd T' X) ≤
            (((k : ℝ) + 1) * ((D : ℝ) + 1) * (T'.card : ℝ) + 1) +
              ((nbrTwoList Φ 𝒟 c₀ T').length : ℝ) * T_upd :=
          (hsingle T' hT'm hw).2.2.trans (by linarith)
        exact (mul_le_mul_of_nonneg_left hsum_le
          (treeWeight_le_pow Φ hLLL hD hT'm).1).trans_eq (by ring)
    rw [Finset.sum_add_distrib] at hstep
    have hsub : ∑ T' ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T' *
          (((k : ℝ) + 1) * ((D : ℝ) + 1) * (T'.card : ℝ) + 1) ≤
        ∑ T' ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T' *
          (((k : ℝ) + 1) * ((D : ℝ) + 1) * (T'.card : ℝ) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T' hT' _ =>
        mul_nonneg (treeWeight_le_pow Φ hLLL hD hT').1 (by positivity)
    have hsp : ∑ T' ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T' *
          (((k : ℝ) + 1) * ((D : ℝ) + 1) * (T'.card : ℝ) + 1) =
        (∑ T' ∈ Φ.twoTrees 𝒟 c₀, ((k : ℝ) + 1) * ((D : ℝ) + 1) * (T'.card : ℝ) *
          treeWeight Φ 𝒟 c₀ T') + ∑ T' ∈ Φ.twoTrees 𝒟 c₀, treeWeight Φ 𝒟 c₀ T' := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hD2 : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
    have hS4 : (4 : ℝ) ≤ ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [hnum.2.2.2, hw_b.2.2.2]

lemma treeBranch_filter_avg [∀ v, Nonempty (Q v)] [Fintype C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ} {D k : ℕ} (op : Bool)
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hchild : ChildUpdOK Φ 𝒟 childUpd Q_upd T_upd) (hsumm : ChildUpdSumm childUpd)
    (P : Finset C → Prop) [DecidablePred P] :
    (∀ Y, ∑ X, Φ.solMeasure (𝒟.erase c₀) X * (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        treeWeight Φ 𝒟 c₀ T * pmfProb (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)
          (fun s => s.1 = Sum.inr Y)) =
      ∑ X, ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, (treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X) *
        pmfProb (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) (fun s => s.1 = Sum.inr Y)) ∧
    (∑ X, Φ.solMeasure (𝒟.erase c₀) X * (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        treeWeight Φ 𝒟 c₀ T * pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)) ≤
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * Q_upd) + 3 +
      ∑ X, ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, (treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X) *
        pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)) ∧
    (∑ X, Φ.solMeasure (𝒟.erase c₀) X * (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        treeWeight Φ 𝒟 c₀ T * pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)) ≤
      (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * T_upd) +
        ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
      ∑ X, ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, (treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X) *
        pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)) := by
  have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono hℰ)
  have hswap : ∀ f : Finset C → Assignment V Q → ℝ,
      ∑ X, Φ.solMeasure (𝒟.erase c₀) X * (∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        treeWeight Φ 𝒟 c₀ T * f T X) =
      ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
        ∑ X, Φ.solMeasure (𝒟.erase c₀) X * f T X := fun f => by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hq_nn : ∀ T, 0 ≤ ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒟 c₀ T).card : ℝ)) *
      (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒟 c₀ T) := fun T =>
    div_nonneg (mul_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ =>
      inv_nonneg.mpr (uniformProb_nonneg _)) (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun _ _ => uniformProb_nonneg _)) (uniformProb_nonneg _)
  have hq_loc : ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
      (if (treeEvent Φ 𝒟 c₀ T).Nonempty then
        ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒟 c₀ T).card : ℝ)) *
          (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒟 c₀ T) else 0) ≤ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hT _ =>
      mul_nonneg (treeWeight_le_pow Φ hLLL hD hT).1
        (by
          split_ifs
          · exact hq_nn T
          · exact le_rfl)).trans
      (sum_treeWeight_mul_localCondDraw_queries Φ hLLL hD)
  have hW_le : (Φ.maxWidth 𝒟 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Finset.sup_le fun c hc => hk c hc
  have hrew_nu : ∀ f : Finset C → Assignment V Q → ℝ,
      ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
        (∑ X, treeCondMeasure Φ 𝒟 c₀ T X * f T X) =
      ∑ X, ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
        (treeWeight Φ 𝒟 c₀ T * treeCondMeasure Φ 𝒟 c₀ T X) * f T X := fun f => by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨fun Y => ?_, ?_, ?_⟩
  · rw [hswap, ← hrew_nu]; refine Finset.sum_congr rfl fun T hT => ?_
    by_cases hw : treeWeight Φ 𝒟 c₀ T = 0
    · simp [hw]
    · rw [(updateTreeBranchPMF_avg Φ op (Finset.mem_filter.mp hT).1 hpos_D
        (treeEvent_nonempty_of_treeWeight_ne_zero Φ hw) hchild hsumm).2.1 Y]
  · rw [hswap, ← hrew_nu]
    have hle : ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
          (∑ X, Φ.solMeasure (𝒟.erase c₀) X *
            pmfExpQueries (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)) ≤
        ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
          (((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * Q_upd +
            treeWeight Φ 𝒟 c₀ T * (if (treeEvent Φ 𝒟 c₀ T).Nonempty then
              ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒟 c₀ T).card : ℝ)) *
                (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒟 c₀ T) else 0) +
            treeWeight Φ 𝒟 c₀ T * ∑ X, treeCondMeasure Φ 𝒟 c₀ T X *
              pmfExpQueries (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)) := by
      refine Finset.sum_le_sum fun T hT => ?_
      by_cases hw : treeWeight Φ 𝒟 c₀ T = 0
      · simp [hw]
      · have hTm := (Finset.mem_filter.mp hT).1
        have hE := treeEvent_nonempty_of_treeWeight_ne_zero Φ hw
        exact (mul_le_mul_of_nonneg_left
          (updateTreeBranchPMF_avg Φ op hTm hpos_D hE hchild hsumm).2.2.1
          (treeWeight_le_pow Φ hLLL hD hTm).1).trans_eq (by rw [ite_eq_left hE]; ring)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle; linarith
  · rw [hswap, ← hrew_nu]
    have hle : ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T *
          (∑ X, Φ.solMeasure (𝒟.erase c₀) X *
            pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X)) ≤
        ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P,
          (((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T * T_upd +
            ((k : ℝ) + 1) * (treeWeight Φ 𝒟 c₀ T * (if (treeEvent Φ 𝒟 c₀ T).Nonempty then
              ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒟 c₀ T).card : ℝ)) *
                (∏ c ∈ T, Φ.violProb c) / uniformProb (treeEvent Φ 𝒟 c₀ T) else 0)) +
            treeWeight Φ 𝒟 c₀ T +
            treeWeight Φ 𝒟 c₀ T * ∑ X, treeCondMeasure Φ 𝒟 c₀ T X *
              pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X)) := by
      refine Finset.sum_le_sum fun T hT => ?_
      by_cases hw : treeWeight Φ 𝒟 c₀ T = 0
      · simp [hw]
      · have hTm := (Finset.mem_filter.mp hT).1
        have hE := treeEvent_nonempty_of_treeWeight_ne_zero Φ hw
        have h1 : ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
              pmfExpSteps (updateTreeBranchPMF Φ 𝒟 c₀ op childUpd T X) ≤
            ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * T_upd +
              (((k : ℝ) + 1) * (((∑ c ∈ T, (Φ.violProb c)⁻¹) +
                ((freeOne Φ 𝒟 c₀ T).card : ℝ)) * (∏ c ∈ T, Φ.violProb c) /
                uniformProb (treeEvent Φ 𝒟 c₀ T)) + 1) +
              ∑ X, treeCondMeasure Φ 𝒟 c₀ T X *
                pmfExpSteps (updatePostRoutePMF Φ 𝒟 c₀ op childUpd T X) :=
          (updateTreeBranchPMF_avg Φ op hTm hpos_D hE hchild hsumm).2.2.2.trans
            (by nlinarith [hq_nn T])
        exact (mul_le_mul_of_nonneg_left h1
          (treeWeight_le_pow Φ hLLL hD hTm).1).trans_eq (by rw [ite_eq_left hE]; ring)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hle
    have hw_sub : ∑ T ∈ (Φ.twoTrees 𝒟 c₀).filter P, treeWeight Φ 𝒟 c₀ T ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hT _ =>
        (treeWeight_le_pow Φ hLLL hD hT).1).trans (sum_treeWeight_bounds Φ hLLL hD).2.2.2.le
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hD2 : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
    have hq3 := mul_le_mul_of_nonneg_left hq_loc (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    have h4k : ((k : ℝ) + 1) * 3 + 1 ≤ ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith

end CoreHelpers

end UpdatePassComponents

end Papers.arxiv_2608_08616
