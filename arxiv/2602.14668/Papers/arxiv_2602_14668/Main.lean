/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.Realloc
public import Papers.arxiv_2602_14668.CoarseAtomic910
public import Papers.arxiv_2602_14668.Chores
public import Papers.arxiv_2602_14668.Counterexamples
public import Papers.arxiv_2602_14668.FPTAS
public import Papers.arxiv_2602_14668.TwoAgents
public import Papers.arxiv_2602_14668.TwoAgentCounterexamples
public import Papers.arxiv_2602_14668.ThreeAgentsExistence
public import Papers.arxiv_2602_14668.RMMS
public import Papers.arxiv_2602_14668.ThreeAgentsPoly

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Entry Point & Non-Vacuity Witnesses for `arXiv:2602.14668v2`

Concrete non-degenerate finite witnesses exercising the headline theorems of
*Near-Optimal Best-of-Both-Worlds Fairness for Few Agents* (Babaioff & Frosh, arXiv:2602.14668v2),
verifying joint satisfiability of all hypotheses on non-trivial instances.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

section NonVacuityWitnesses

private noncomputable def witnessVal {m : ℕ} (w : Fin m → ℝ) (S : Set (Fin m)) : ℝ :=
  open scoped Classical in
  ∑ g ∈ Finset.univ, if g ∈ S then w g else 0

private lemma witnessVal_isAdditive {m : ℕ} (w : Fin m → ℝ) :
    GameTheory.IsAdditiveOn (Set.univ : Set (Fin m)) (witnessVal w) := by
  rw [GameTheory.isAdditiveOn_iff]
  intro S _ hS
  unfold witnessVal
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext g
  simp

private lemma witnessVal_isNonneg {m : ℕ} {w : Fin m → ℝ} (hw : ∀ g, 0 ≤ w g) :
    GameTheory.IsNonnegOn (Set.univ : Set (Fin m)) (witnessVal w) := by
  rw [GameTheory.isNonnegOn_iff]
  intro g _
  unfold witnessVal
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hw g

/-- Non-degenerate 3-agent, 4-good additive profile with heterogeneous strictly positive weights. -/
noncomputable def sample3Vals : Fin 3 → Set (Fin 4) → ℝ
  | 0 => witnessVal ![4, 3, 2, 1]
  | 1 => witnessVal ![1, 4, 3, 2]
  | 2 => witnessVal ![2, 1, 4, 3]

private lemma sample3Vals_additive (i : Fin 3) :
    GameTheory.IsAdditiveOn (Set.univ : Set (Fin 4)) (sample3Vals i) := by
  fin_cases i <;> exact witnessVal_isAdditive _

private lemma sample3Vals_nonneg (i : Fin 3) :
    GameTheory.IsNonnegOn (Set.univ : Set (Fin 4)) (sample3Vals i) := by
  fin_cases i <;>
    exact witnessVal_isNonneg fun g ↦ by fin_cases g <;> simp

/-- Non-degenerate 2-agent, 4-good additive profile with heterogeneous strictly positive weights. -/
noncomputable def sample2Vals : Fin 2 → Set (Fin 4) → ℝ
  | 0 => witnessVal ![5, 4, 2, 1]
  | 1 => witnessVal ![2, 5, 4, 1]

private lemma sample2Vals_additive (i : Fin 2) :
    GameTheory.IsAdditiveOn (Set.univ : Set (Fin 4)) (sample2Vals i) := by
  fin_cases i <;> exact witnessVal_isAdditive _

private lemma sample2Vals_nonneg (i : Fin 2) :
    GameTheory.IsNonnegOn (Set.univ : Set (Fin 4)) (sample2Vals i) := by
  fin_cases i <;>
    exact witnessVal_isNonneg fun g ↦ by fin_cases g <;> simp

/-- Non-vacuity witness for Theorem 1.1 (`thm:three-agents-main`) and Lemma F.1 (`RMMS`). -/
theorem witness_theorem_three_agents_main :
    ∃ μ : RandomizedAllocation (Set.univ : Set (Fin 4)) 3,
      μ.supportSize = 6 ∧
      IsExAnteProp μ sample3Vals ∧
      (∀ t, IsIMMX Set.univ 3 sample3Vals (μ.alloc t)) ∧
      (∀ t i, IsEEFXSatisfied Set.univ (sample3Vals i) (Fin 3) i (μ.alloc t i)) ∧
      (∀ t, IsAlphaMMS Set.univ sample3Vals (μ.alloc t) (9 / 10)) ∧
      (∀ t, IsRMMS Set.univ sample3Vals (μ.alloc t)) := by
  obtain ⟨μ, hsup, hprop, _, himmx, heefx, h910, hrmms⟩ :=
    theorem_three_agents_main Set.finite_univ sample3Vals_additive sample3Vals_nonneg
  exact ⟨μ, hsup, hprop, himmx, heefx, h910, hrmms⟩

/-- Non-vacuity witness for Theorem 1.2 (`cor:main`) at `ε = 1 / 10`. -/
theorem witness_theorem_two_agents_main :
    ∃ μ : RandomizedAllocation (Set.univ : Set (Fin 4)) 2,
      μ.supportSize ≤ 2 ∧
      IsExAnteEF μ sample2Vals ∧
      (∀ t, IsEFX sample2Vals (μ.alloc t)) ∧
      (∀ t, IsAlphaMMS Set.univ sample2Vals (μ.alloc t) (9 / 10)) := by
  obtain ⟨μ, hsup, hef, _, hefx, hmms⟩ :=
    theorem_two_agents_main Set.finite_univ sample2Vals_additive sample2Vals_nonneg
      (ε := 1 / 10) (by norm_num)
  have h1 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
  exact ⟨μ, hsup, hef, hefx, h1 ▸ hmms⟩

/-- Non-vacuity witness for Theorem 3.2 (`thm:bobw-poly-approx`) at `ε = 1 / 20`. -/
theorem witness_theorem_three_agents_fptas_approx :
    ∃ μ : RandomizedAllocation (Set.univ : Set (Fin 4)) 3,
      μ.supportSize = 6 ∧
      IsExAnteAlphaProp μ sample3Vals (19 / 20) ∧
      (∀ t, IsAlphaIMMX Set.univ 3 sample3Vals (μ.alloc t) (19 / 20)) ∧
      (∀ t, IsAlphaMMS Set.univ sample3Vals (μ.alloc t) (17 / 20)) ∧
      (∀ t, IsAlphaRMMS Set.univ sample3Vals (μ.alloc t) (19 / 20)) := by
  obtain ⟨μ, hsup, hprop, _, himmx, _, h910, hrmms⟩ :=
    theorem_three_agents_fptas_approx Set.finite_univ sample3Vals_additive sample3Vals_nonneg
      (ε := 1 / 20) (by norm_num)
  have h1 : (1 : ℝ) - 1 / 20 = 19 / 20 := by norm_num
  have h2 : (9 / 10 : ℝ) - 1 / 20 = 17 / 20 := by norm_num
  exact ⟨μ, hsup, h1 ▸ hprop, h1 ▸ himmx, h2 ▸ h910, h1 ▸ hrmms⟩

/-- Non-vacuity witness for Theorem 5.1 (`thm:bobw-poly`) at `ε = 1 / 20`. -/
theorem witness_theorem_three_agents_poly_bobw :
    ∃ μ : RandomizedAllocation (Set.univ : Set (Fin 4)) 3,
      μ.supportSize = 6 ∧
      IsExAnteProp μ sample3Vals ∧
      (∀ t, IsAlphaIMMX Set.univ 3 sample3Vals (μ.alloc t) (19 / 20)) ∧
      (∀ t, IsAlphaMMS Set.univ sample3Vals (μ.alloc t) (17 / 20)) := by
  obtain ⟨μ, hsup, hprop, _, himmx, h910⟩ :=
    theorem_three_agents_poly_bobw Set.finite_univ sample3Vals_additive sample3Vals_nonneg
      (ε := 1 / 20) (by norm_num)
  have h1 : (1 : ℝ) - 1 / 20 = 19 / 20 := by norm_num
  have h2 : (9 / 10 : ℝ) - 1 / 20 = 17 / 20 := by norm_num
  exact ⟨μ, hsup, hprop, h1 ▸ himmx, h2 ▸ h910⟩

/-- Non-vacuity witness for Theorem H.1 (`thm:chores-immx`) and Corollary H.2
(`cor:chores-immx-fptas`) on a non-degenerate 3-agent chore instance. -/
theorem witness_chores_immx_and_fptas :
    (∃ X : Fin 3 → Set (Fin 4), GameTheory.IsAllocationOn Set.univ X ∧
      IsChoresIMMX Set.univ 3 sample3Vals X) ∧
    (∃ X : Fin 3 → Set (Fin 4), GameTheory.IsAllocationOn Set.univ X ∧
      IsChoresEpsIMMX Set.univ 3 sample3Vals (1 / 10) X) := by
  constructor
  · obtain ⟨X, hX, _, _, _, himmx⟩ :=
      theorem_chores_immx Set.finite_univ sample3Vals_additive sample3Vals_nonneg
        (d := 0) (s := 1) (ch := 2) (by decide) (by decide) (by decide)
    exact ⟨X, hX, himmx⟩
  · obtain ⟨X, hX, _, _, _, himmx⟩ :=
      corollary_chores_immx_fptas Set.finite_univ sample3Vals_additive sample3Vals_nonneg
        (d := 0) (s := 1) (ch := 2) (by decide) (by decide) (by decide) (ε := 1 / 10) (by norm_num)
    exact ⟨X, hX, himmx⟩

end NonVacuityWitnesses

end Papers.arxiv_2602_14668
