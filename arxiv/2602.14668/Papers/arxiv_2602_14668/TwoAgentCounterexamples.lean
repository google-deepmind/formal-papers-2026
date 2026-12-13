/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.TwoAgents
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two-Agent Lower-Bound and Failure Counterexamples

Formalizes the two-agent counterexamples from Appendices C.5 and E.1 of arXiv:2602.14668v2:
- Lemma C.3 (`lemma_bu_counterexample` / `lem:integer-approx`): 4-good instance where Algorithm 3
  of Bu et al. (2024) starting from `LocalSearch(∅, M)` terminates at `({1, 3}, {0, 2})` with
  minimum bundle value `17 = 0.85 * MMS`.
- Lemma C.4 (`lemma_eceg2_counterexample` / `lem:eceg2-integer-upper-bound`): 7-good instance
  where `ECEG2` attains at most `37 / 42 * MMS < 0.881 * MMS`.
- Appendix E.1 (`theorem_cut_and_choose_approx_failure` / `subsec:ptas-fail`): simulating
  2-agent cut-and-choose with `(1 - ε)`-MMS partitions fails both ex-ante proportionality and
  ex-post EFX.
-/

public section

namespace Papers.arxiv_2602_14668

/-! ## Appendix C.5 & Appendix E.1: Lower-Bound & Failure Counterexamples -/

section TwoAgentCounterexamples

variable {α : Type*}

/-- Weights for Lemma C.3 (`lem:integer-approx`): `(16, 12, 8, 5)`. -/
def buWeights : Fin 4 → ℝ := ![16, 12, 8, 5]

private lemma bu_mms_eq :
    mmsVal (Set.univ : Set (Fin 4)) 2 (finWeightVal buWeights) = 20 := by
  let v := finWeightVal buWeights
  have hv := finWeightVal_isAdditive buWeights
  have hM : (Set.univ : Set (Fin 4)).Finite := Set.finite_univ
  have hmms_ge : 20 ≤ mmsVal (Set.univ : Set (Fin 4)) 2 v := by
    have hopt : GameTheory.IsAllocationOn Set.univ (pairAlloc ({0, 3} : Set (Fin 4)) {1, 2}) := by
      rw [isAllocationOn_pairAlloc_iff]
      exact ⟨by ext x; fin_cases x <;> simp,
        by rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all⟩
    have hv1 : v ({0, 3} : Set (Fin 4)) = 21 := by
      simp only [v, finWeightVal_eq_sum, Fin.sum_univ_four, buWeights, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val]
      norm_num
    have hv2 : v ({1, 2} : Set (Fin 4)) = 20 := by
      simp only [v, finWeightVal_eq_sum, Fin.sum_univ_four, buWeights, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hbm : 20 ≤ GameTheory.bundleMin (pairAlloc ({0, 3} : Set (Fin 4)) {1, 2}) v := by
      rw [GameTheory.le_bundleMin_iff]; intro j; fin_cases j
      · simp only [Fin.zero_eta, pairAlloc_zero, hv1]; norm_num
      · simp only [Fin.mk_one, pairAlloc_one, hv2]; norm_num
    exact hbm.trans (bundleMin_le_mmsVal hM hopt)
  have hmms_le : mmsVal (Set.univ : Set (Fin 4)) 2 v ≤ 20 := by
    obtain ⟨P, hP, hEq⟩ := exists_mms_partition hM 2 v
    rw [hEq]
    have hvM : v Set.univ = 41 := by
      simp only [v, finWeightVal_eq_sum, Set.mem_univ, ↓reduceIte, Fin.sum_univ_four, buWeights,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hsum : v (P 0) + v (P 1) = 41 := by
      simpa [v, Fin.sum_univ_two, hvM] using (hv.sum_of_isAllocationOn hP hM).symm
    have hint : ∀ S : Set (Fin 4), ∃ z : ℤ, v S = (z : ℝ) := fun S ↦ by
      classical
      refine ⟨∑ g : Fin 4, if g ∈ S then (![16, 12, 8, 5] : Fin 4 → ℤ) g else 0, ?_⟩
      simp [v, finWeightVal_eq_sum, Fin.sum_univ_four, buWeights]
    obtain ⟨z0, hz0⟩ := hint (P 0)
    obtain ⟨z1, hz1⟩ := hint (P 1)
    have hsum_z : z0 + z1 = 41 := by
      exact_mod_cast (by push_cast; linarith : ((z0 + z1 : ℤ) : ℝ) = ((41 : ℤ) : ℝ))
    have hle_z : min z0 z1 ≤ 20 := by omega
    have hbm_le := le_min (GameTheory.bundleMin_le P v 0) (GameTheory.bundleMin_le P v 1)
    have hmin_le : min (v (P 0)) (v (P 1)) ≤ 20 := by rw [hz0, hz1]; exact_mod_cast hle_z
    linarith
  exact le_antisymm hmms_le hmms_ge

private lemma bu_localSearch_trace :
    localSearch Set.finite_univ (finWeightVal buWeights) ∅ Set.univ =
      (({1, 3} : Set (Fin 4)), ({0, 2} : Set (Fin 4))) := by
  let v := finWeightVal buWeights
  let A : Set (Fin 4) := {1, 3}
  let B : Set (Fin 4) := {0, 2}
  have hM : (Set.univ : Set (Fin 4)).Finite := Set.finite_univ
  have hvA : v A = 17 := by
    simp only [v, finWeightVal_eq_sum, A, Fin.sum_univ_four, buWeights, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hvB : v B = 24 := by
    simp only [v, finWeightVal_eq_sum, B, Fin.sum_univ_four, buWeights, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val]
    norm_num
  have hv_empty : v ∅ = 0 := finWeightVal_empty buWeights
  have hv_univ : v (Set.univ : Set (Fin 4)) = 41 := by
    simp only [v, finWeightVal_eq_sum, Set.mem_univ, ↓reduceIte, Fin.sum_univ_four, buWeights,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hv_s : ∀ g : Fin 4, v {g} = buWeights g := fun g ↦ finWeightVal_singleton buWeights g
  have hv_123 : v ({1, 2, 3} : Set (Fin 4)) = 25 := by
    simp only [v, finWeightVal_eq_sum, Fin.sum_univ_four, buWeights, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hst0 : (localSearchLoop hM v ∅ Set.univ 0).A = ∅ ∧
      (localSearchLoop hM v ∅ Set.univ 0).B = Set.univ := by
    have h0 := localSearchLoop_zero hM v ∅ Set.univ
    have hor := orientPair_eq_of_le v (A := ∅) (B := Set.univ) (by linarith)
    simpa [hor] using h0
  have hst1 : (localSearchLoop hM v ∅ Set.univ 1).A = {0} ∧
      (localSearchLoop hM v ∅ Set.univ 1).B = {1, 2, 3} := by
    have h1 := localSearchStep_unique_max hM v (localSearchLoop hM v ∅ Set.univ 0) (g := 0)
      (Set.mem_univ 0) (by rw [hst0.2]; exact Set.mem_univ 0)
      (by
        rw [hst0.1, hst0.2, hv_empty, hv_univ, hv_s 0]
        simp only [buWeights, Matrix.cons_val_zero]; norm_num)
      (fun x _ _ _ hx0 ↦ by
        rw [hv_s x, hv_s 0]
        fin_cases x
        · exact (hx0 rfl).elim
        · simp only [buWeights, Matrix.cons_val_zero]; norm_num
        · simp only [buWeights, Matrix.cons_val_zero]; norm_num
        · simp only [buWeights, Matrix.cons_val_zero]; norm_num)
    rw [← localSearchLoop_succ, hst0.1, hst0.2] at h1
    have hins : insert (0 : Fin 4) ∅ = ({0} : Set (Fin 4)) := by ext x; simp
    have hsdiff : (Set.univ : Set (Fin 4)) \ {0} = {1, 2, 3} := by ext x; fin_cases x <;> simp
    rw [hins, hsdiff] at h1
    have hle : v ({0} : Set (Fin 4)) ≤ v ({1, 2, 3} : Set (Fin 4)) := by
      rw [hv_s 0, hv_123]; simp only [buWeights, Matrix.cons_val_zero]; norm_num
    simp only [hle, ↓reduceIte] at h1
    exact Prod.mk.inj h1
  have hst2 : (localSearchLoop hM v ∅ Set.univ 2).A = A ∧
      (localSearchLoop hM v ∅ Set.univ 2).B = B := by
    have h2 := localSearchStep_unique_max hM v (localSearchLoop hM v ∅ Set.univ 1) (g := 2)
      (Set.mem_univ 2) (by rw [hst1.2]; simp)
      (by
        rw [hst1.1, hst1.2, hv_s 0, hv_s 2, hv_123]
        simp only [buWeights, Matrix.cons_val_zero, Matrix.cons_val]; norm_num)
      (fun x _ hxB hxlt hx2 ↦ by
        rw [hst1.1, hst1.2, hv_s 0, hv_s x, hv_123] at hxlt
        rw [hst1.2] at hxB; rw [hv_s x, hv_s 2]
        fin_cases x
        · simp at hxB
        · simp only [buWeights, Matrix.cons_val_zero] at hxlt; norm_num at hxlt
        · exact (hx2 rfl).elim
        · simp only [buWeights, Matrix.cons_val]; norm_num)
    rw [← localSearchLoop_succ, hst1.1, hst1.2] at h2
    have hins : insert (2 : Fin 4) ({0} : Set (Fin 4)) = B := by ext x; fin_cases x <;> simp [B]
    have hsdiff : ({1, 2, 3} : Set (Fin 4)) \ {2} = A := by ext x; fin_cases x <;> simp [A]
    rw [hins, hsdiff] at h2
    have hnotle : ¬ v B ≤ v A := by linarith
    simp only [hnotle, ↓reduceIte] at h2
    exact Prod.mk.inj h2
  have hfix_st : ∀ st : LocalSearchState (Fin 4), st.A = A → st.B = B →
      localSearchStep hM v st = st := fun st hA hB ↦
    localSearchStep_fixed hM v st fun x _ hxB hxlt ↦ by
      rw [hA, hB, hvA, hvB, hv_s x] at hxlt; rw [hB] at hxB
      fin_cases x <;> simp_all [B, buWeights] <;> linarith
  have hst3 : localSearchLoop hM v ∅ Set.univ 3 = localSearchLoop hM v ∅ Set.univ 2 := by
    rw [localSearchLoop_succ]; exact hfix_st _ hst2.1 hst2.2
  have hst4 : localSearchLoop hM v ∅ Set.univ 4 = localSearchLoop hM v ∅ Set.univ 2 := by
    rw [localSearchLoop_succ, hst3]; exact hfix_st _ hst2.1 hst2.2
  rw [localSearch_eq]
  have hcard : hM.toFinset.card = 4 := by
    have : hM.toFinset = (Finset.univ : Finset (Fin 4)) := by ext x; simp
    rw [this]; decide
  rw [hcard, hst4]
  exact Prod.ext hst2.1 hst2.2

/-- Lemma C.3 (`lem:integer-approx`):
With two identical agents over 4 goods of values `(16, 12, 8, 5)`, `MMS = 20`, yet executing
Algorithm 5 (`TwoAgents.localSearch Set.finite_univ v ∅ Set.univ`) follows the exact 2-step
trajectory `(∅, M) → ({g1}, {g2, g3, g4}) → ({g2, g4}, {g1, g3})` (moving `g1 = 0`, then moving
`g3 = 2` and swapping) and terminates at the EFX bipartition `({g2, g4}, {g1, g3})` with minimum
bundle value `17 = (17 / 20) * MMS = 0.85 * MMS`. -/
theorem lemma_bu_counterexample :
    let v : Set (Fin 4) → ℝ := finWeightVal buWeights
    let A : Set (Fin 4) := {1, 3}
    let B : Set (Fin 4) := {0, 2}
    GameTheory.IsAdditiveOn Set.univ v ∧
    GameTheory.IsNonnegOn Set.univ v ∧
    mmsVal (Set.univ : Set (Fin 4)) 2 v = 20 ∧
    localSearch Set.finite_univ v ∅ Set.univ = (A, B) ∧
    GameTheory.IsAllocationOn Set.univ (pairAlloc A B) ∧
    (∀ k, IsEFXSatisfied v (pairAlloc A B) k) ∧
    (∀ g ∈ B, ¬ v (A ∪ {g}) < v B) ∧
    v A = 17 ∧ v B = 24 ∧ v A = (17 / 20 : ℝ) * mmsVal (Set.univ : Set (Fin 4)) 2 v := by
  intro v A B
  have hv := finWeightVal_isAdditive buWeights
  have hnn := finWeightVal_isNonneg (w := buWeights) fun g ↦ by fin_cases g <;> simp [buWeights]
  have hvA : v A = 17 := by
    simp only [v, finWeightVal_eq_sum, A, Fin.sum_univ_four, buWeights, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hvB : v B = 24 := by
    simp only [v, finWeightVal_eq_sum, B, Fin.sum_univ_four, buWeights, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val]
    norm_num
  have hAB : GameTheory.IsAllocationOn Set.univ (pairAlloc A B) := by
    rw [isAllocationOn_pairAlloc_iff]
    exact ⟨by ext x; fin_cases x <;> simp [A, B],
      by rw [Set.disjoint_left]; intro x hxA hxB; fin_cases x <;> simp_all [A, B]⟩
  have hfix : ∀ g ∈ B, ¬ v (A ∪ {g}) < v B := fun g hgB ↦ by
    have hcases : g = 0 ∨ g = 2 := by simpa [B] using hgB
    rcases hcases with rfl | rfl
    · have h33 : v (A ∪ {0}) = 33 := by
        simp only [v, finWeightVal_eq_sum, A, Fin.sum_univ_four, buWeights, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
          ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      linarith
    · have h25 : v (A ∪ {2}) = 25 := by
        simp only [v, finWeightVal_eq_sum, A, Fin.sum_univ_four, buWeights, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
          ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      linarith
  have hefx : ∀ k, IsEFXSatisfied v (pairAlloc A B) k := fun k ↦ by
    fin_cases k
    · rw [isEFXSatisfied_iff]; intro j hj
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1; rw [efxDominates_iff]; intro g hg
      have hcases : g = 0 ∨ g = 2 := by simpa [B] using hg
      dsimp only [Fin.zero_eta, Fin.mk_one]; simp only [pairAlloc_zero, pairAlloc_one]
      rcases hcases with rfl | rfl
      · have h8 : v (B \ {0}) = 8 := by
          simp only [v, finWeightVal_eq_sum, B, Fin.sum_univ_four, buWeights, Set.mem_sdiff,
            Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
            not_true_eq_false, not_false_eq_true, and_self, and_false, and_true, ↓reduceIte,
            Matrix.cons_val]
          norm_num
        linarith
      · have h16 : v (B \ {2}) = 16 := by
          simp only [v, finWeightVal_eq_sum, B, Fin.sum_univ_four, buWeights, Set.mem_sdiff,
            Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
            not_true_eq_false, not_false_eq_true, and_self, and_false, and_true, ↓reduceIte,
            Matrix.cons_val_zero]
          norm_num
        linarith
    · exact top_isEFXSatisfied Set.finite_univ hv hnn hAB fun j ↦ by
        fin_cases j
        · simp only [Fin.zero_eta, Fin.mk_one, pairAlloc_zero, pairAlloc_one]
          have hle : v A ≤ v B := by rw [hvA, hvB]; norm_num
          exact hle
        · exact le_rfl
  exact ⟨hv, hnn, bu_mms_eq, bu_localSearch_trace, hAB, hefx, hfix, hvA, hvB,
    by rw [bu_mms_eq, hvA]; norm_num⟩

/-- Agent 0 weights for Lemma C.4 (`lem:eceg2-integer-upper-bound`). -/
def eceg2Weights0 : Fin 7 → ℝ := ![15, 14, 13, 12, 10, 10, 10]

/-- Agent 1 weights for Lemma C.4 (`lem:eceg2-integer-upper-bound`). -/
def eceg2Weights1 : Fin 7 → ℝ := ![13, 12, 9, 6, 5, 3, 3]

/-- One step of the two-agent `ECEG2` allocation rule on partial allocations `(A, B)`:
if agent 0 is unenvied in `A` (`v 1 (A 1) ≥ v 1 (A 0)`) and agent 1 is unenvied in `B`
(`v 0 (B 0) ≥ v 0 (B 1)`), assign `g` to `(A 0, B 1)`; else assign `g` to `(A 1, B 0)`. -/
noncomputable def eceg2Step (v0 v1 : Set α → ℝ)
    (st : (Set α × Set α) × (Set α × Set α)) (g : α) :
    (Set α × Set α) × (Set α × Set α) :=
  open scoped Classical in
  let A := st.1
  let B := st.2
  if v1 A.2 ≥ v1 A.1 ∧ v0 B.1 ≥ v0 B.2 then
    ((A.1 ∪ {g}, A.2), (B.1, B.2 ∪ {g}))
  else
    ((A.1, A.2 ∪ {g}), (B.1 ∪ {g}, B.2))

/-- Run `ECEG2` over a list of goods starting from empty allocations. -/
noncomputable def runECEG2 (v0 v1 : Set α → ℝ) (goods : List α) :
    (Set α × Set α) × (Set α × Set α) :=
  goods.foldl (eceg2Step v0 v1) ((∅, ∅), (∅, ∅))

private lemma eceg2_mms0_eq :
    mmsVal (Set.univ : Set (Fin 7)) 2 (finWeightVal eceg2Weights0) = 42 := by
  let v0 := finWeightVal eceg2Weights0
  have hv0 := finWeightVal_isAdditive eceg2Weights0
  have hv0M : v0 Set.univ = 84 := by
    simp only [v0, finWeightVal_eq_sum, Set.mem_univ, ↓reduceIte, Fin.sum_univ_seven,
      eceg2Weights0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  apply le_antisymm
  · have hle : mmsVal (Set.univ : Set (Fin 7)) 2 v0 ≤ propShare (Set.univ : Set (Fin 7)) 2 v0 :=
      mmsVal_le_propShare Set.finite_univ 2 hv0
    rw [propShare_def, hv0M] at hle; linarith
  · have hopt : GameTheory.IsAllocationOn Set.univ
        (pairAlloc ({0, 1, 2} : Set (Fin 7)) {3, 4, 5, 6}) := by
      rw [isAllocationOn_pairAlloc_iff]
      exact ⟨by ext x; fin_cases x <;> simp,
        by rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all⟩
    have h1 : v0 ({0, 1, 2} : Set (Fin 7)) = 42 := by
      simp only [v0, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights0, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have h2 : v0 ({3, 4, 5, 6} : Set (Fin 7)) = 42 := by
      simp only [v0, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights0, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
        Matrix.cons_val]
      norm_num
    have hbm : 42 ≤ GameTheory.bundleMin (pairAlloc ({0, 1, 2} : Set (Fin 7)) {3, 4, 5, 6}) v0 := by
      rw [GameTheory.le_bundleMin_iff]; intro j; fin_cases j <;> simp [h1, h2]
    exact hbm.trans (bundleMin_le_mmsVal Set.finite_univ hopt)

private lemma eceg2_step_eval_0123 :
    let v0 := finWeightVal eceg2Weights0
    let v1 := finWeightVal eceg2Weights1
    List.foldl (eceg2Step v0 v1) ((∅, ∅), (∅, ∅)) [0, 1, 2, 3] =
      (({0, 3}, {1, 2}), ({1, 2}, {0, 3})) := by
  intro v0 v1
  have h10 : v1 ({0} : Set (Fin 7)) = 13 := by
    simp [v1, finWeightVal_singleton, eceg2Weights1]
  have h11 : v1 ({1} : Set (Fin 7)) = 12 := by
    simp [v1, finWeightVal_singleton, eceg2Weights1]
  have h00 : v0 ({0} : Set (Fin 7)) = 15 := by
    simp [v0, finWeightVal_singleton, eceg2Weights0]
  have h112 : v1 ({1, 2} : Set (Fin 7)) = 21 := by
    simp only [v1, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights1, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h012 : v0 ({1, 2} : Set (Fin 7)) = 27 := by
    simp only [v0, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights0, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hstep0 : eceg2Step v0 v1 ((∅, ∅), (∅, ∅)) (0 : Fin 7) = (({0}, ∅), (∅, {0})) := by
    unfold eceg2Step; simp
  have hstep1 : eceg2Step v0 v1 (({0}, ∅), (∅, {0})) (1 : Fin 7) = (({0}, {1}), ({1}, {0})) := by
    unfold eceg2Step
    have hnot : ¬ (v1 ∅ ≥ v1 ({0} : Set (Fin 7)) ∧ v0 ∅ ≥ v0 ({0} : Set (Fin 7))) :=
      fun hc ↦ by linarith [hc.1, finWeightVal_empty eceg2Weights1]
    simp [hnot]
  have hstep2 : eceg2Step v0 v1 (({0}, {1}), ({1}, {0})) (2 : Fin 7) =
      (({0}, {1, 2}), ({1, 2}, {0})) := by
    unfold eceg2Step
    have hnot : ¬ (v1 ({1} : Set (Fin 7)) ≥ v1 ({0} : Set (Fin 7)) ∧
        v0 ({1} : Set (Fin 7)) ≥ v0 ({0} : Set (Fin 7))) := fun hc ↦ by linarith [hc.1]
    have hset : ({1} : Set (Fin 7)) ∪ {2} = {1, 2} := by ext x; fin_cases x <;> simp
    simp [hnot, hset]
  have hstep3 : eceg2Step v0 v1 (({0}, {1, 2}), ({1, 2}, {0})) (3 : Fin 7) =
      (({0, 3}, {1, 2}), ({1, 2}, {0, 3})) := by
    unfold eceg2Step
    have hc : v1 ({1, 2} : Set (Fin 7)) ≥ v1 ({0} : Set (Fin 7)) ∧
        v0 ({1, 2} : Set (Fin 7)) ≥ v0 ({0} : Set (Fin 7)) := ⟨by linarith, by linarith⟩
    have hset : ({0} : Set (Fin 7)) ∪ {3} = {0, 3} := by ext x; fin_cases x <;> simp
    simp [hc, hset]
  simp only [List.foldl_cons, List.foldl_nil, hstep0, hstep1, hstep2, hstep3]

private lemma eceg2_step_eval_456 :
    let v0 := finWeightVal eceg2Weights0
    let v1 := finWeightVal eceg2Weights1
    List.foldl (eceg2Step v0 v1) (({0, 3}, {1, 2}), ({1, 2}, {0, 3})) [4, 5, 6] =
      (({0, 3, 4, 6}, {1, 2, 5}), ({1, 2, 5}, {0, 3, 4, 6})) := by
  intro v0 v1
  have h103 : v1 ({0, 3} : Set (Fin 7)) = 19 := by
    simp only [v1, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights1, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val]
    norm_num
  have h112 : v1 ({1, 2} : Set (Fin 7)) = 21 := by
    simp only [v1, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights1, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h003 : v0 ({0, 3} : Set (Fin 7)) = 27 := by
    simp only [v0, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights0, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val]
    norm_num
  have h012 : v0 ({1, 2} : Set (Fin 7)) = 27 := by
    simp only [v0, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights0, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h1034 : v1 ({0, 3, 4} : Set (Fin 7)) = 24 := by
    simp only [v1, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights1, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val]
    norm_num
  have h1125 : v1 ({1, 2, 5} : Set (Fin 7)) = 24 := by
    simp only [v1, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights1, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h0034 : v0 ({0, 3, 4} : Set (Fin 7)) = 37 := by
    simp only [v0, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights0, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val]
    norm_num
  have h0125 : v0 ({1, 2, 5} : Set (Fin 7)) = 37 := by
    simp only [v0, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights0, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hstep4 : eceg2Step v0 v1 (({0, 3}, {1, 2}), ({1, 2}, {0, 3})) (4 : Fin 7) =
      (({0, 3, 4}, {1, 2}), ({1, 2}, {0, 3, 4})) := by
    unfold eceg2Step
    have hc : v1 ({1, 2} : Set (Fin 7)) ≥ v1 ({0, 3} : Set (Fin 7)) ∧
        v0 ({1, 2} : Set (Fin 7)) ≥ v0 ({0, 3} : Set (Fin 7)) := ⟨by linarith, by linarith⟩
    have hset : ({0, 3} : Set (Fin 7)) ∪ {4} = {0, 3, 4} := by ext x; fin_cases x <;> simp
    simp [hc, hset]
  have hstep5 : eceg2Step v0 v1 (({0, 3, 4}, {1, 2}), ({1, 2}, {0, 3, 4})) (5 : Fin 7) =
      (({0, 3, 4}, {1, 2, 5}), ({1, 2, 5}, {0, 3, 4})) := by
    unfold eceg2Step
    have hnot : ¬ (v1 ({1, 2} : Set (Fin 7)) ≥ v1 ({0, 3, 4} : Set (Fin 7)) ∧
        v0 ({1, 2} : Set (Fin 7)) ≥ v0 ({0, 3, 4} : Set (Fin 7))) := fun hc ↦ by linarith [hc.1]
    have hset : ({1, 2} : Set (Fin 7)) ∪ {5} = {1, 2, 5} := by ext x; fin_cases x <;> simp
    simp [hnot, hset]
  have hstep6 : eceg2Step v0 v1 (({0, 3, 4}, {1, 2, 5}), ({1, 2, 5}, {0, 3, 4})) (6 : Fin 7) =
      (({0, 3, 4, 6}, {1, 2, 5}), ({1, 2, 5}, {0, 3, 4, 6})) := by
    unfold eceg2Step
    have hc : v1 ({1, 2, 5} : Set (Fin 7)) ≥ v1 ({0, 3, 4} : Set (Fin 7)) ∧
        v0 ({1, 2, 5} : Set (Fin 7)) ≥ v0 ({0, 3, 4} : Set (Fin 7)) := ⟨by linarith, by linarith⟩
    have hset : ({0, 3, 4} : Set (Fin 7)) ∪ {6} = {0, 3, 4, 6} := by ext x; fin_cases x <;> simp
    simp [hc, hset]
  simp only [List.foldl_cons, List.foldl_nil, hstep4, hstep5, hstep6]

/-- Lemma C.4 (`lem:eceg2-integer-upper-bound`):
On the 7-good instance `eceg2Weights0, eceg2Weights1`, agent 0's MMS is `42`, yet the second
allocation `B` produced by `ECEG2` assigns agent 0 bundle `{g2, g3, g6}` of value
`37 = (37/42) * MMS_0 < 0.89 * MMS_0`. -/
theorem lemma_eceg2_counterexample :
    let v0 : Set (Fin 7) → ℝ := finWeightVal eceg2Weights0
    let v1 : Set (Fin 7) → ℝ := finWeightVal eceg2Weights1
    let res := runECEG2 v0 v1 [0, 1, 2, 3, 4, 5, 6]
    GameTheory.IsAdditiveOn Set.univ v0 ∧
    GameTheory.IsNonnegOn Set.univ v0 ∧
    GameTheory.IsAdditiveOn Set.univ v1 ∧
    GameTheory.IsNonnegOn Set.univ v1 ∧
    mmsVal (Set.univ : Set (Fin 7)) 2 v0 = 42 ∧
    v0 res.2.1 = 37 ∧
    v0 res.2.1 = (37 / 42 : ℝ) * mmsVal (Set.univ : Set (Fin 7)) 2 v0 ∧
    v0 res.2.1 < (89 / 100 : ℝ) * mmsVal (Set.univ : Set (Fin 7)) 2 v0 := by
  intro v0 v1 res
  have hv0 := finWeightVal_isAdditive eceg2Weights0
  have hnn0 := finWeightVal_isNonneg (w := eceg2Weights0) fun g ↦ by
    fin_cases g <;> simp [eceg2Weights0]
  have hv1 := finWeightVal_isAdditive eceg2Weights1
  have hnn1 := finWeightVal_isNonneg (w := eceg2Weights1) fun g ↦ by
    fin_cases g <;> simp [eceg2Weights1]
  have hrun : res = (({0, 3, 4, 6}, {1, 2, 5}), ({1, 2, 5}, {0, 3, 4, 6})) := by
    have hsplit : ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)) = [0, 1, 2, 3] ++ [4, 5, 6] := rfl
    dsimp only [res, runECEG2]
    rw [hsplit, List.foldl_append, eceg2_step_eval_0123, eceg2_step_eval_456]
  have hval_eval : v0 res.2.1 = 37 := by
    rw [hrun]
    simp only [v0, finWeightVal_eq_sum, Fin.sum_univ_seven, eceg2Weights0, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact ⟨hv0, hnn0, hv1, hnn1, eceg2_mms0_eq, hval_eval,
    by rw [eceg2_mms0_eq, hval_eval]; norm_num, by rw [eceg2_mms0_eq, hval_eval]; norm_num⟩

/-- Agent 0 weights for Appendix E.1 (`subsec:ptas-fail`). -/
noncomputable def ccFailWeights0 : Fin 7 → ℝ := ![5, 3, 2, 4, 2, 1 / 2, 1 / 2]

/-- Agent 1 weights for Appendix E.1 (`subsec:ptas-fail`). -/
noncomputable def ccFailWeights1 : Fin 7 → ℝ := ![2, 1, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 2]

private lemma ccFail_mms0_eq :
    mmsVal (Set.univ : Set (Fin 7)) 2 (finWeightVal ccFailWeights0) = 17 / 2 := by
  let v0 := finWeightVal ccFailWeights0
  have hv0 := finWeightVal_isAdditive ccFailWeights0
  have hv0M : v0 Set.univ = 17 := by
    simp only [v0, finWeightVal_eq_sum, Set.mem_univ, ↓reduceIte, Fin.sum_univ_seven,
      ccFailWeights0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  apply le_antisymm
  · have hle : mmsVal (Set.univ : Set (Fin 7)) 2 v0 ≤ propShare (Set.univ : Set (Fin 7)) 2 v0 :=
      mmsVal_le_propShare Set.finite_univ 2 hv0
    rw [propShare_def, hv0M] at hle; linarith
  · have hopt : GameTheory.IsAllocationOn Set.univ
        (pairAlloc ({0, 1, 5} : Set (Fin 7)) {2, 3, 4, 6}) := by
      rw [isAllocationOn_pairAlloc_iff]
      exact ⟨by ext x; fin_cases x <;> simp,
        by rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all⟩
    have h1 : v0 ({0, 1, 5} : Set (Fin 7)) = 17 / 2 := by
      simp only [v0, finWeightVal_eq_sum, Fin.sum_univ_seven, ccFailWeights0, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have h2 : v0 ({2, 3, 4, 6} : Set (Fin 7)) = 17 / 2 := by
      simp only [v0, finWeightVal_eq_sum, Fin.sum_univ_seven, ccFailWeights0, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
        Matrix.cons_val]
      norm_num
    have hbm : (17 / 2 : ℝ) ≤ GameTheory.bundleMin
        (pairAlloc ({0, 1, 5} : Set (Fin 7)) {2, 3, 4, 6}) v0 := by
      rw [GameTheory.le_bundleMin_iff]; intro j; fin_cases j <;> simp [h1, h2]
    exact hbm.trans (bundleMin_le_mmsVal Set.finite_univ hopt)

private lemma ccFail_mms1_eq :
    mmsVal (Set.univ : Set (Fin 7)) 2 (finWeightVal ccFailWeights1) = 3 := by
  let v1 := finWeightVal ccFailWeights1
  have hv1 := finWeightVal_isAdditive ccFailWeights1
  have hv1M : v1 Set.univ = 6 := by
    simp only [v1, finWeightVal_eq_sum, Set.mem_univ, ↓reduceIte, Fin.sum_univ_seven,
      ccFailWeights1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  apply le_antisymm
  · have hle : mmsVal (Set.univ : Set (Fin 7)) 2 v1 ≤ propShare (Set.univ : Set (Fin 7)) 2 v1 :=
      mmsVal_le_propShare Set.finite_univ 2 hv1
    rw [propShare_def, hv1M] at hle; linarith
  · have hopt : GameTheory.IsAllocationOn Set.univ
        (pairAlloc ({0, 1} : Set (Fin 7)) {2, 3, 4, 5, 6}) := by
      rw [isAllocationOn_pairAlloc_iff]
      exact ⟨by ext x; fin_cases x <;> simp,
        by rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all⟩
    have h1 : v1 ({0, 1} : Set (Fin 7)) = 3 := by
      simp only [v1, finWeightVal_eq_sum, Fin.sum_univ_seven, ccFailWeights1, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h2 : v1 ({2, 3, 4, 5, 6} : Set (Fin 7)) = 3 := by
      simp only [v1, finWeightVal_eq_sum, Fin.sum_univ_seven, ccFailWeights1, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte,
        Matrix.cons_val]
      norm_num
    have hbm : (3 : ℝ) ≤ GameTheory.bundleMin
        (pairAlloc ({0, 1} : Set (Fin 7)) {2, 3, 4, 5, 6}) v1 := by
      rw [GameTheory.le_bundleMin_iff]; intro j; fin_cases j <;> simp [h1, h2]
    exact hbm.trans (bundleMin_le_mmsVal Set.finite_univ hopt)

/-- Appendix E.1 (`subsec:ptas-fail`):
Simulating 2-agent cut-and-choose with `(1 - ε)`-MMS partitions (`ε = 1/5`) fails both ex-ante
proportionality (`8 < 8.5 = PROP_0`) and ex-post EFX (even if agent 0 switches to agent 1's
partition `S2`, she is not EFX-satisfied on `S2_1`). -/
theorem theorem_cut_and_choose_approx_failure :
    let v : Fin 2 → Set (Fin 7) → ℝ :=
      fun i ↦ if i = 0 then finWeightVal ccFailWeights0 else finWeightVal ccFailWeights1
    let S1 : Set (Fin 7) × Set (Fin 7) := ({0, 1, 2}, {3, 4, 5, 6})
    let S2 : Set (Fin 7) × Set (Fin 7) := ({0, 1}, {2, 3, 4, 5, 6})
    (∀ i, GameTheory.IsAdditiveOn Set.univ (v i)) ∧
    (∀ i, GameTheory.IsNonnegOn Set.univ (v i)) ∧
    GameTheory.IsAllocationOn Set.univ (pairAlloc S1.1 S1.2) ∧
    GameTheory.IsAllocationOn Set.univ (pairAlloc S2.1 S2.2) ∧
    mmsVal (Set.univ : Set (Fin 7)) 2 (v 0) = 17 / 2 ∧
    mmsVal (Set.univ : Set (Fin 7)) 2 (v 1) = 3 ∧
    (4 / 5 : ℝ) * mmsVal (Set.univ : Set (Fin 7)) 2 (v 0) ≤ min (v 0 S1.1) (v 0 S1.2) ∧
    (4 / 5 : ℝ) * mmsVal (Set.univ : Set (Fin 7)) 2 (v 1) ≤ min (v 1 S2.1) (v 1 S2.2) ∧
    v 1 S1.2 < v 1 S1.1 ∧
    v 0 S2.1 < v 0 S2.2 ∧
    (v 0 S1.2 + v 0 S2.2) / 2 < propShare (Set.univ : Set (Fin 7)) 2 (v 0) ∧
    ¬ IsEFXSatisfied (v 0) (pairAlloc S1.1 S1.2) 1 ∧
    ¬ IsEFXSatisfied (v 0) (pairAlloc S2.1 S2.2) 0 := by
  intro v S1 S2
  have hv0_eq : v 0 = finWeightVal ccFailWeights0 := rfl
  have hv1_eq : v 1 = finWeightVal ccFailWeights1 := rfl
  have hv : ∀ i, GameTheory.IsAdditiveOn Set.univ (v i) := fun i ↦ by
    fin_cases i
    · exact finWeightVal_isAdditive ccFailWeights0
    · exact finWeightVal_isAdditive ccFailWeights1
  have hnn : ∀ i, GameTheory.IsNonnegOn Set.univ (v i) := fun i ↦ by
    fin_cases i
    · exact finWeightVal_isNonneg fun g ↦ by fin_cases g <;> simp [ccFailWeights0]
    · exact finWeightVal_isNonneg fun g ↦ by fin_cases g <;> simp [ccFailWeights1]
  have hS1 : GameTheory.IsAllocationOn Set.univ (pairAlloc S1.1 S1.2) := by
    rw [isAllocationOn_pairAlloc_iff]
    exact ⟨by ext x; fin_cases x <;> simp [S1],
      by rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all [S1]⟩
  have hS2 : GameTheory.IsAllocationOn Set.univ (pairAlloc S2.1 S2.2) := by
    rw [isAllocationOn_pairAlloc_iff]
    exact ⟨by ext x; fin_cases x <;> simp [S2],
      by rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all [S2]⟩
  have hv0M : v 0 Set.univ = 17 := by
    rw [hv0_eq]; simp only [finWeightVal_eq_sum, Set.mem_univ, ↓reduceIte, Fin.sum_univ_seven,
      ccFailWeights0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hv0S11 : v 0 S1.1 = 10 := by
    rw [hv0_eq]; simp only [finWeightVal_eq_sum, S1, Fin.sum_univ_seven, ccFailWeights0,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hv0S12 : v 0 S1.2 = 7 := by
    rw [hv0_eq]; simp only [finWeightVal_eq_sum, S1, Fin.sum_univ_seven, ccFailWeights0,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
      ↓reduceIte, Matrix.cons_val]; norm_num
  have hv0S21 : v 0 S2.1 = 8 := by
    rw [hv0_eq]; simp only [finWeightVal_eq_sum, S2, Fin.sum_univ_seven, ccFailWeights0,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hv0S22 : v 0 S2.2 = 9 := by
    rw [hv0_eq]; simp only [finWeightVal_eq_sum, S2, Fin.sum_univ_seven, ccFailWeights0,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
      ↓reduceIte, Matrix.cons_val]; norm_num
  have hv1S11 : v 1 S1.1 = 4 := by
    rw [hv1_eq]; simp only [finWeightVal_eq_sum, S1, Fin.sum_univ_seven, ccFailWeights1,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hv1S12 : v 1 S1.2 = 2 := by
    rw [hv1_eq]; simp only [finWeightVal_eq_sum, S1, Fin.sum_univ_seven, ccFailWeights1,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
      ↓reduceIte, Matrix.cons_val]; norm_num
  have hv1S21 : v 1 S2.1 = 3 := by
    rw [hv1_eq]; simp only [finWeightVal_eq_sum, S2, Fin.sum_univ_seven, ccFailWeights1,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hv1S22 : v 1 S2.2 = 3 := by
    rw [hv1_eq]; simp only [finWeightVal_eq_sum, S2, Fin.sum_univ_seven, ccFailWeights1,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false, or_true,
      ↓reduceIte, Matrix.cons_val]; norm_num
  have hmms0 : mmsVal (Set.univ : Set (Fin 7)) 2 (v 0) = 17 / 2 := hv0_eq ▸ ccFail_mms0_eq
  have hmms1 : mmsVal (Set.univ : Set (Fin 7)) 2 (v 1) = 3 := hv1_eq ▸ ccFail_mms1_eq
  refine ⟨hv, hnn, hS1, hS2, hmms0, hmms1, ?_, ?_, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hmms0, hv0S11, hv0S12]; norm_num
  · rw [hmms1, hv1S21, hv1S22]; norm_num
  · rw [propShare_def, hv0M, hv0S12, hv0S22]; norm_num
  · intro hefx
    have hdom :=
      (efxDominates_iff.mp ((isEFXSatisfied_iff.mp hefx) 0 (by decide))) 2 (by simp [S1])
    simp only [pairAlloc_zero, pairAlloc_one] at hdom
    have hrem : v 0 (S1.1 \ {2}) = 8 := by
      rw [hv0_eq]; simp only [finWeightVal_eq_sum, S1, Fin.sum_univ_seven, ccFailWeights0,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false,
        or_true, not_true_eq_false, not_false_eq_true, and_self, and_false, and_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    linarith
  · intro hefx
    have hdom :=
      (efxDominates_iff.mp ((isEFXSatisfied_iff.mp hefx) 1 (by decide))) 5 (by simp [S2])
    simp only [pairAlloc_zero, pairAlloc_one] at hdom
    have hrem : v 0 (S2.2 \ {5}) = 17 / 2 := by
      rw [hv0_eq]; simp only [finWeightVal_eq_sum, S2, Fin.sum_univ_seven, ccFailWeights0,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, or_self, or_false,
        or_true, not_true_eq_false, not_false_eq_true, and_self, and_false, and_true, ↓reduceIte,
        Matrix.cons_val]; norm_num
    linarith

end TwoAgentCounterexamples

end Papers.arxiv_2602_14668
