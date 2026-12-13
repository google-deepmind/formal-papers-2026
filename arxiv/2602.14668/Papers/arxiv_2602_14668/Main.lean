/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.Chores
public import Papers.arxiv_2602_14668.Counterexamples
public import Papers.arxiv_2602_14668.AkramiCounterexample

import Papers.arxiv_2602_14668.FPTAS
import Papers.arxiv_2602_14668.TwoAgents
import Papers.arxiv_2602_14668.ThreeAgentsExistence
import Papers.arxiv_2602_14668.ThreeAgentsPoly
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Entry Point & Non-Vacuity Witnesses for `arXiv:2602.14668v2`

Concrete non-degenerate finite witnesses exercising the headline theorems of
*Near-Optimal Best-of-Both-Worlds Fairness for Few Agents* (Babaioff & Frosh, arXiv:2602.14668v2),
verifying joint satisfiability of all hypotheses on non-trivial instances.
-/

public section

namespace Papers.arxiv_2602_14668

section NonVacuityWitnesses

/-- Non-degenerate 3-agent, 4-good additive profile with heterogeneous strictly positive weights. -/
noncomputable def sample3Vals : Fin 3 → Set (Fin 4) → ℝ
  | 0 => finWeightVal ![4, 3, 2, 1]
  | 1 => finWeightVal ![1, 4, 3, 2]
  | 2 => finWeightVal ![2, 1, 4, 3]

private lemma sample3Vals_additive (i : Fin 3) :
    GameTheory.IsAdditiveOn (Set.univ : Set (Fin 4)) (sample3Vals i) := by
  fin_cases i <;> exact finWeightVal_isAdditive _

private lemma sample3Vals_nonneg (i : Fin 3) :
    GameTheory.IsNonnegOn (Set.univ : Set (Fin 4)) (sample3Vals i) := by
  fin_cases i <;>
    exact finWeightVal_isNonneg fun g ↦ by fin_cases g <;> simp

/-- Non-degenerate 2-agent, 4-good additive profile with heterogeneous strictly positive weights. -/
noncomputable def sample2Vals : Fin 2 → Set (Fin 4) → ℝ
  | 0 => finWeightVal ![5, 4, 2, 1]
  | 1 => finWeightVal ![2, 5, 4, 1]

private lemma sample2Vals_additive (i : Fin 2) :
    GameTheory.IsAdditiveOn (Set.univ : Set (Fin 4)) (sample2Vals i) := by
  fin_cases i <;> exact finWeightVal_isAdditive _

private lemma sample2Vals_nonneg (i : Fin 2) :
    GameTheory.IsNonnegOn (Set.univ : Set (Fin 4)) (sample2Vals i) := by
  fin_cases i <;>
    exact finWeightVal_isNonneg fun g ↦ by fin_cases g <;> simp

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
  obtain ⟨hsup, hef, _, hefx, hmms, _⟩ :=
    theorem_two_agents_main Set.finite_univ sample2Vals_additive sample2Vals_nonneg
      (ε := 1 / 10) (by norm_num)
  have h1 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
  exact ⟨_, hsup, hef, hefx, h1 ▸ hmms⟩

/-- Non-vacuity witness for Theorem 3.2 (`thm:bobw-poly-approx`) at `ε = 1 / 20`. -/
theorem witness_theorem_three_agents_fptas_approx :
    ∃ μ : RandomizedAllocation (Set.univ : Set (Fin 4)) 3,
      μ.supportSize = 6 ∧
      IsExAnteAlphaProp μ sample3Vals (19 / 20) ∧
      (∀ t, IsAlphaIMMX Set.univ 3 sample3Vals (μ.alloc t) (19 / 20)) ∧
      (∀ t, IsAlphaMMS Set.univ sample3Vals (μ.alloc t) (17 / 20)) ∧
      (∀ t, IsAlphaRMMS Set.univ sample3Vals (μ.alloc t) (19 / 20)) := by
  obtain ⟨hsup, hprop, _, himmx, _, h910, hrmms, _, _, _⟩ :=
    theorem_three_agents_fptas_approx Set.finite_univ sample3Vals_additive sample3Vals_nonneg
      (ε := 1 / 20) (by norm_num)
  have h1 : (1 : ℝ) - 1 / 20 = 19 / 20 := by norm_num
  have h2 : (9 / 10 : ℝ) - 1 / 20 = 17 / 20 := by norm_num
  exact ⟨_, hsup, h1 ▸ hprop, h1 ▸ himmx, h2 ▸ h910, h1 ▸ hrmms⟩

/-- Non-vacuity witness for Theorem 5.1 (`thm:bobw-poly`) at `ε = 1 / 20`. -/
theorem witness_theorem_three_agents_poly_bobw :
    ∃ μ : RandomizedAllocation (Set.univ : Set (Fin 4)) 3,
      μ.supportSize = 6 ∧
      IsExAnteProp μ sample3Vals ∧
      (∀ t, IsAlphaIMMX Set.univ 3 sample3Vals (μ.alloc t) (19 / 20)) ∧
      (∀ t, IsAlphaMMS Set.univ sample3Vals (μ.alloc t) (17 / 20)) := by
  obtain ⟨hsup, hprop, _, himmx, h910, _, _, _⟩ :=
    theorem_three_agents_poly_bobw Set.finite_univ sample3Vals_additive sample3Vals_nonneg
      (ε := 1 / 20) (by norm_num)
  have h1 : (1 : ℝ) - 1 / 20 = 19 / 20 := by norm_num
  have h2 : (9 / 10 : ℝ) - 1 / 20 = 17 / 20 := by norm_num
  exact ⟨_, hsup, hprop, h1 ▸ himmx, h2 ▸ h910⟩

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
  · obtain ⟨hX, _, _, _, himmx, _⟩ :=
      corollary_chores_immx_fptas Set.finite_univ sample3Vals_additive sample3Vals_nonneg
        (d := 0) (s := 1) (ch := 2) (by decide) (by decide) (by decide) (ε := 1 / 10) (by norm_num)
    exact ⟨_, hX, himmx⟩

/-- Non-vacuity witness exercising the unconditional monotone IMMX counterexamples
(Akrami et al. 2026 and MacKenzie–Shrestha 2026). -/
theorem witness_monotone_immx_counterexamples :
    (∃ X : Fin 3 → Set (Fin 8), GameTheory.IsAllocationOn Set.univ X ∧
      IsIMMX Set.univ 3 akramiVals X) ∧
    (∃ X : Fin 3 → Set (Fin 8), GameTheory.IsAllocationOn Set.univ X ∧
      IsIMMX Set.univ 3 msRankVal X) :=
  ⟨⟨akramiIMMXAlloc, claim_akrami_has_immx.1, claim_akrami_has_immx.2⟩,
    witness_mackenzie_shrestha_has_immx⟩

end NonVacuityWitnesses

end Papers.arxiv_2602_14668
