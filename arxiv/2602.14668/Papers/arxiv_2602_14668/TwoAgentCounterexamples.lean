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

/-- Helper: additive valuation on `Fin n` from an explicit weight function. -/
noncomputable def finVal {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n)) : ℝ :=
  open scoped Classical in
  ∑ g ∈ Finset.univ, if g ∈ S then w g else 0

private lemma finVal_isAdditive {n : ℕ} (w : Fin n → ℝ) :
    GameTheory.IsAdditiveOn (Set.univ : Set (Fin n)) (finVal w) := by
  rw [GameTheory.isAdditiveOn_iff]
  intro S _ hS
  have hsingle : ∀ g : Fin n, finVal w {g} = w g := fun g ↦ by
    unfold finVal
    simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hsingle]
  unfold finVal
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext g
  simp

private lemma finVal_isNonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ g, 0 ≤ w g) :
    GameTheory.IsNonnegOn (Set.univ : Set (Fin n)) (finVal w) := by
  rw [GameTheory.isNonnegOn_iff]
  intro g _
  have hsingle : finVal w {g} = w g := by
    unfold finVal
    simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsingle]
  exact hw g

private lemma finVal_eq_sum {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n)) :
    open scoped Classical in
    finVal w S = ∑ g : Fin n, if g ∈ S then w g else 0 := rfl

/-- Weights for Lemma C.3 (`lem:integer-approx`): `(16, 12, 8, 5)`. -/
def buWeights : Fin 4 → ℝ := ![16, 12, 8, 5]

/-- Lemma C.3 (`lem:integer-approx`):
With two identical agents over 4 goods of values `(16, 12, 8, 5)`, `MMS = 20`, yet executing
Algorithm 5 (`TwoAgents.localSearch Set.finite_univ v ∅ Set.univ`) follows the exact 2-step
trajectory `(∅, M) → ({g1}, {g2, g3, g4}) → ({g2, g4}, {g1, g3})` (moving `g1 = 0`, then moving
`g3 = 2` and swapping) and terminates at the EFX bipartition `({g2, g4}, {g1, g3})` with minimum
bundle value `17 = (17 / 20) * MMS = 0.85 * MMS`. -/
theorem lemma_bu_counterexample :
    let v : Set (Fin 4) → ℝ := finVal buWeights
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
  have hv : GameTheory.IsAdditiveOn Set.univ v := finVal_isAdditive buWeights
  have hnn : GameTheory.IsNonnegOn Set.univ v := finVal_isNonneg fun g ↦ by
    fin_cases g <;> simp [buWeights]
  have hM : (Set.univ : Set (Fin 4)).Finite := Set.finite_univ
  have hvA : v A = 17 := by
    simp [v, finVal, A, Fin.sum_univ_four, buWeights]; norm_num
  have hvB : v B = 24 := by
    simp [v, finVal, B, Fin.sum_univ_four, buWeights]; norm_num
  have hAB : GameTheory.IsAllocationOn Set.univ (pairAlloc A B) := by
    rw [isAllocationOn_pairAlloc_iff]
    refine ⟨?_, ?_⟩
    · ext x; fin_cases x <;> simp [A, B]
    · rw [Set.disjoint_left]; intro x hxA hxB; fin_cases x <;> simp_all [A, B]
  have hmms_ge : 20 ≤ mmsVal (Set.univ : Set (Fin 4)) 2 v := by
    have hopt : GameTheory.IsAllocationOn Set.univ (pairAlloc ({0, 3} : Set (Fin 4)) {1, 2}) := by
      rw [isAllocationOn_pairAlloc_iff]
      refine ⟨?_, ?_⟩
      · ext x; fin_cases x <;> simp
      · rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
    have hv1 : v ({0, 3} : Set (Fin 4)) = 21 := by
      simp [v, finVal, Fin.sum_univ_four, buWeights]; norm_num
    have hv2 : v ({1, 2} : Set (Fin 4)) = 20 := by
      simp [v, finVal, Fin.sum_univ_four, buWeights]; norm_num
    have hbm : 20 ≤ GameTheory.bundleMin (pairAlloc ({0, 3} : Set (Fin 4)) {1, 2}) v := by
      rw [GameTheory.le_bundleMin_iff]
      intro j
      fin_cases j
      · simp [hv1]; norm_num
      · simp [hv2]
    exact hbm.trans (bundleMin_le_mmsVal hM hopt)
  have hmms_le : mmsVal (Set.univ : Set (Fin 4)) 2 v ≤ 20 := by
    obtain ⟨P, hP, hEq⟩ := exists_mms_partition hM 2 v
    rw [hEq]
    have hsum : v (P 0) + v (P 1) = 41 := by
      have hs := ((hv.sum_of_isAllocationOn hP hM).symm)
      have hvM : v Set.univ = 41 := by
        simp [v, finVal, Fin.sum_univ_four, buWeights]; norm_num
      simpa [Fin.sum_univ_two, hvM] using hs
    have hint : ∀ S : Set (Fin 4), ∃ z : ℤ, v S = (z : ℝ) := fun S ↦ by
      classical
      dsimp only [v]
      rw [finVal_eq_sum]
      refine ⟨∑ g : Fin 4, if g ∈ S then (![16, 12, 8, 5] : Fin 4 → ℤ) g else 0, ?_⟩
      simp [Fin.sum_univ_four, buWeights]
    obtain ⟨z0, hz0⟩ := hint (P 0)
    obtain ⟨z1, hz1⟩ := hint (P 1)
    have hsum_z : z0 + z1 = 41 := by
      exact_mod_cast (by push_cast; linarith : ((z0 + z1 : ℤ) : ℝ) = ((41 : ℤ) : ℝ))
    have hle_z : min z0 z1 ≤ 20 := by omega
    have hbm_le : GameTheory.bundleMin P v ≤ min (v (P 0)) (v (P 1)) :=
      le_min (GameTheory.bundleMin_le P v 0) (GameTheory.bundleMin_le P v 1)
    have hmin_le : min (v (P 0)) (v (P 1)) ≤ 20 := by
      rw [hz0, hz1]
      exact_mod_cast hle_z
    linarith
  have hmms : mmsVal (Set.univ : Set (Fin 4)) 2 v = 20 := le_antisymm hmms_le hmms_ge
  have hfix : ∀ g ∈ B, ¬ v (A ∪ {g}) < v B := by
    intro g hgB
    have hcases : g = 0 ∨ g = 2 := by simpa [B] using hgB
    rcases hcases with rfl | rfl
    · have : v (A ∪ {0}) = 33 := by
        simp [v, finVal, A, Fin.sum_univ_four, buWeights]; norm_num
      linarith
    · have : v (A ∪ {2}) = 25 := by
        simp [v, finVal, A, Fin.sum_univ_four, buWeights]; norm_num
      linarith
  have hefx : ∀ k, IsEFXSatisfied v (pairAlloc A B) k := by
    intro k
    fin_cases k
    · rw [isEFXSatisfied_iff]
      intro j hj
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      rw [efxDominates_iff]
      intro g hg
      have hcases : g = 0 ∨ g = 2 := by simpa [B] using hg
      dsimp only [Fin.zero_eta, Fin.mk_one]
      simp only [pairAlloc_zero, pairAlloc_one]
      rcases hcases with rfl | rfl
      · have : v (B \ {0}) = 8 := by
          simp [v, finVal, B, buWeights]
        linarith
      · have : v (B \ {2}) = 16 := by
          simp [v, finVal, B, buWeights]
        linarith
    · exact top_isEFXSatisfied hM hv hnn hAB fun j ↦ by
        fin_cases j
        · simp [hvA, hvB]; norm_num
        · simp [hvB]
  have hv_empty : v ∅ = 0 := by simp [v, finVal]
  have hv_univ : v (Set.univ : Set (Fin 4)) = 41 := by
    simp [v, finVal, Fin.sum_univ_four, buWeights]; norm_num
  have hv_s : ∀ g : Fin 4, v {g} = buWeights g := fun g ↦ by
    fin_cases g <;> simp [v, finVal, buWeights]
  have hv_123 : v ({1, 2, 3} : Set (Fin 4)) = 25 := by
    simp [v, finVal, Fin.sum_univ_four, buWeights]; norm_num
  have hst0 : (localSearchLoop hM v ∅ Set.univ 0).A = ∅ ∧
      (localSearchLoop hM v ∅ Set.univ 0).B = Set.univ := by
    have h0 := localSearchLoop_zero hM v ∅ Set.univ
    have hor := orientPair_eq_of_le v (A := ∅) (B := Set.univ) (by linarith)
    simpa [hor] using h0
  have hst1 : (localSearchLoop hM v ∅ Set.univ 1).A = {0} ∧
      (localSearchLoop hM v ∅ Set.univ 1).B = {1, 2, 3} := by
    have h1 := localSearchStep_unique_max hM v (localSearchLoop hM v ∅ Set.univ 0) (g := 0)
      (Set.mem_univ 0) (by rw [hst0.2]; exact Set.mem_univ 0)
      (by rw [hst0.1, hst0.2, hv_empty, hv_univ, hv_s 0]; simp [buWeights]; norm_num)
      (fun x _ _ _ hx0 ↦ by
        rw [hv_s x, hv_s 0]
        fin_cases x <;> first | exact (hx0 rfl).elim | (simp [buWeights]; norm_num))
    rw [← localSearchLoop_succ] at h1
    rw [hst0.1, hst0.2] at h1
    have hins : insert (0 : Fin 4) ∅ = ({0} : Set (Fin 4)) := by ext x; simp
    have hsdiff : (Set.univ : Set (Fin 4)) \ {0} = {1, 2, 3} := by
      ext x; fin_cases x <;> simp
    rw [hins, hsdiff] at h1
    have hle : v ({0} : Set (Fin 4)) ≤ v ({1, 2, 3} : Set (Fin 4)) := by
      rw [hv_s 0, hv_123]; simp [buWeights]; norm_num
    simp only [hle, ↓reduceIte] at h1
    exact Prod.mk.inj h1
  have hst2 : (localSearchLoop hM v ∅ Set.univ 2).A = A ∧
      (localSearchLoop hM v ∅ Set.univ 2).B = B := by
    have h2 := localSearchStep_unique_max hM v (localSearchLoop hM v ∅ Set.univ 1) (g := 2)
      (Set.mem_univ 2) (by rw [hst1.2]; simp)
      (by rw [hst1.1, hst1.2, hv_s 0, hv_s 2, hv_123]; simp [buWeights]; norm_num)
      (fun x _ hxB hxlt hx2 ↦ by
        rw [hst1.1, hst1.2, hv_s 0, hv_s x, hv_123] at hxlt
        rw [hst1.2] at hxB
        rw [hv_s x, hv_s 2]
        fin_cases x
        · simp at hxB
        · simp [buWeights] at hxlt; linarith
        · exact (hx2 rfl).elim
        · simp [buWeights]; norm_num)
    rw [← localSearchLoop_succ] at h2
    rw [hst1.1, hst1.2] at h2
    have hins : insert (2 : Fin 4) ({0} : Set (Fin 4)) = B := by
      ext x; fin_cases x <;> simp [B]
    have hsdiff : ({1, 2, 3} : Set (Fin 4)) \ {2} = A := by
      ext x; fin_cases x <;> simp [A]
    rw [hins, hsdiff] at h2
    have hnotle : ¬ v B ≤ v A := by linarith
    simp only [hnotle, ↓reduceIte] at h2
    exact Prod.mk.inj h2
  have hfix_st : ∀ st : LocalSearchState (Fin 4), st.A = A → st.B = B →
      localSearchStep hM v st = st := fun st hA hB ↦
    localSearchStep_fixed hM v st fun x _ hxB hxlt ↦ by
      rw [hA, hB] at hxlt; rw [hB] at hxB
      rw [hvA, hvB, hv_s x] at hxlt
      fin_cases x <;> simp_all [B, buWeights] <;> linarith
  have hst3 : localSearchLoop hM v ∅ Set.univ 3 = localSearchLoop hM v ∅ Set.univ 2 := by
    rw [localSearchLoop_succ]; exact hfix_st _ hst2.1 hst2.2
  have hst4 : localSearchLoop hM v ∅ Set.univ 4 = localSearchLoop hM v ∅ Set.univ 2 := by
    rw [localSearchLoop_succ, hst3]; exact hfix_st _ hst2.1 hst2.2
  have hls : localSearch hM v ∅ Set.univ = (A, B) := by
    rw [localSearch_eq]
    have hcard : hM.toFinset.card = 4 := by
      have : hM.toFinset = (Finset.univ : Finset (Fin 4)) := by ext x; simp
      rw [this]; decide
    rw [hcard, hst4]
    exact Prod.ext hst2.1 hst2.2
  exact ⟨hv, hnn, hmms, hls, hAB, hefx, hfix, hvA, hvB, by rw [hmms, hvA]; norm_num⟩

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

/-- Lemma C.4 (`lem:eceg2-integer-upper-bound`):
On the 7-good instance `eceg2Weights0, eceg2Weights1`, agent 0's MMS is `42`, yet the second
allocation `B` produced by `ECEG2` assigns agent 0 bundle `{g2, g3, g6}` of value
`37 = (37/42) * MMS_0 < 0.89 * MMS_0`. -/
theorem lemma_eceg2_counterexample :
    let v0 : Set (Fin 7) → ℝ := finVal eceg2Weights0
    let v1 : Set (Fin 7) → ℝ := finVal eceg2Weights1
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
  have hv0 : GameTheory.IsAdditiveOn Set.univ v0 := finVal_isAdditive eceg2Weights0
  have hnn0 : GameTheory.IsNonnegOn Set.univ v0 := finVal_isNonneg fun g ↦ by
    fin_cases g <;> simp [eceg2Weights0]
  have hv1 : GameTheory.IsAdditiveOn Set.univ v1 := finVal_isAdditive eceg2Weights1
  have hnn1 : GameTheory.IsNonnegOn Set.univ v1 := finVal_isNonneg fun g ↦ by
    fin_cases g <;> simp [eceg2Weights1]
  have hM : (Set.univ : Set (Fin 7)).Finite := Set.finite_univ
  have hv0M : v0 Set.univ = 84 := by
    simp [v0, finVal, Fin.sum_univ_seven, eceg2Weights0]; norm_num
  have hmms_ge : 42 ≤ mmsVal (Set.univ : Set (Fin 7)) 2 v0 := by
    have hopt : GameTheory.IsAllocationOn Set.univ
        (pairAlloc ({0, 1, 2} : Set (Fin 7)) {3, 4, 5, 6}) := by
      rw [isAllocationOn_pairAlloc_iff]
      refine ⟨?_, ?_⟩
      · ext x; fin_cases x <;> simp
      · rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
    have h1 : v0 ({0, 1, 2} : Set (Fin 7)) = 42 := by
      simp [v0, finVal, Fin.sum_univ_seven, eceg2Weights0]; norm_num
    have h2 : v0 ({3, 4, 5, 6} : Set (Fin 7)) = 42 := by
      simp [v0, finVal, Fin.sum_univ_seven, eceg2Weights0]; norm_num
    have hbm : 42 ≤ GameTheory.bundleMin
        (pairAlloc ({0, 1, 2} : Set (Fin 7)) {3, 4, 5, 6}) v0 := by
      rw [GameTheory.le_bundleMin_iff]
      intro j; fin_cases j <;> simp [h1, h2]
    exact hbm.trans (bundleMin_le_mmsVal hM hopt)
  have hmms_le : mmsVal (Set.univ : Set (Fin 7)) 2 v0 ≤ 42 := by
    have hle := mmsVal_le_propShare hM 2 hv0
    rw [propShare_def, hv0M] at hle
    linarith
  have hmms : mmsVal (Set.univ : Set (Fin 7)) 2 v0 = 42 := le_antisymm hmms_le hmms_ge
  -- Evaluate the 7 rounds of `ECEG2` explicitly.
  have hval_eval : v0 res.2.1 = 37 := by
    have hstep0 : eceg2Step v0 v1 ((∅, ∅), (∅, ∅)) (0 : Fin 7) =
        (({0}, ∅), (∅, {0})) := by
      unfold eceg2Step
      simp
    have hstep1 : eceg2Step v0 v1 (({0}, ∅), (∅, {0})) (1 : Fin 7) =
        (({0}, {1}), ({1}, {0})) := by
      unfold eceg2Step
      have h10 : v1 ({0} : Set (Fin 7)) = 13 := by
        simp [v1, finVal, eceg2Weights1]
      have h1e : v1 (∅ : Set (Fin 7)) = 0 := hv1.empty
      have hnot : ¬ (v1 ∅ ≥ v1 ({0} : Set (Fin 7)) ∧ v0 ∅ ≥ v0 ({0} : Set (Fin 7))) := by
        intro hc; linarith [hc.1]
      simp [hnot]
    have hstep2 : eceg2Step v0 v1 (({0}, {1}), ({1}, {0})) (2 : Fin 7) =
        (({0}, {1, 2}), ({1, 2}, {0})) := by
      unfold eceg2Step
      have h10 : v1 ({0} : Set (Fin 7)) = 13 := by
        simp [v1, finVal, eceg2Weights1]
      have h11 : v1 ({1} : Set (Fin 7)) = 12 := by
        simp [v1, finVal, eceg2Weights1]
      have hnot : ¬ (v1 ({1} : Set (Fin 7)) ≥ v1 ({0} : Set (Fin 7)) ∧
          v0 ({1} : Set (Fin 7)) ≥ v0 ({0} : Set (Fin 7))) := by
        intro hc; linarith [hc.1]
      have hset : ({1} : Set (Fin 7)) ∪ {2} = {1, 2} := by ext x; fin_cases x <;> simp
      simp [hnot, hset]
    have hstep3 : eceg2Step v0 v1 (({0}, {1, 2}), ({1, 2}, {0})) (3 : Fin 7) =
        (({0, 3}, {1, 2}), ({1, 2}, {0, 3})) := by
      unfold eceg2Step
      have h10 : v1 ({0} : Set (Fin 7)) = 13 := by
        simp [v1, finVal, eceg2Weights1]
      have h112 : v1 ({1, 2} : Set (Fin 7)) = 21 := by
        simp [v1, finVal, Fin.sum_univ_seven, eceg2Weights1]; norm_num
      have h00 : v0 ({0} : Set (Fin 7)) = 15 := by
        simp [v0, finVal, eceg2Weights0]
      have h012 : v0 ({1, 2} : Set (Fin 7)) = 27 := by
        simp [v0, finVal, Fin.sum_univ_seven, eceg2Weights0]; norm_num
      have hc : v1 ({1, 2} : Set (Fin 7)) ≥ v1 ({0} : Set (Fin 7)) ∧
          v0 ({1, 2} : Set (Fin 7)) ≥ v0 ({0} : Set (Fin 7)) := ⟨by linarith, by linarith⟩
      have hset : ({0} : Set (Fin 7)) ∪ {3} = {0, 3} := by ext x; fin_cases x <;> simp
      simp [hc, hset]
    have hstep4 : eceg2Step v0 v1 (({0, 3}, {1, 2}), ({1, 2}, {0, 3})) (4 : Fin 7) =
        (({0, 3, 4}, {1, 2}), ({1, 2}, {0, 3, 4})) := by
      unfold eceg2Step
      have h103 : v1 ({0, 3} : Set (Fin 7)) = 19 := by
        simp [v1, finVal, Fin.sum_univ_seven, eceg2Weights1]; norm_num
      have h112 : v1 ({1, 2} : Set (Fin 7)) = 21 := by
        simp [v1, finVal, Fin.sum_univ_seven, eceg2Weights1]; norm_num
      have h003 : v0 ({0, 3} : Set (Fin 7)) = 27 := by
        simp [v0, finVal, Fin.sum_univ_seven, eceg2Weights0]; norm_num
      have h012 : v0 ({1, 2} : Set (Fin 7)) = 27 := by
        simp [v0, finVal, Fin.sum_univ_seven, eceg2Weights0]; norm_num
      have hc : v1 ({1, 2} : Set (Fin 7)) ≥ v1 ({0, 3} : Set (Fin 7)) ∧
          v0 ({1, 2} : Set (Fin 7)) ≥ v0 ({0, 3} : Set (Fin 7)) := ⟨by linarith, by linarith⟩
      have hset : ({0, 3} : Set (Fin 7)) ∪ {4} = {0, 3, 4} := by ext x; fin_cases x <;> simp
      simp [hc, hset]
    have hstep5 : eceg2Step v0 v1 (({0, 3, 4}, {1, 2}), ({1, 2}, {0, 3, 4})) (5 : Fin 7) =
        (({0, 3, 4}, {1, 2, 5}), ({1, 2, 5}, {0, 3, 4})) := by
      unfold eceg2Step
      have h1034 : v1 ({0, 3, 4} : Set (Fin 7)) = 24 := by
        simp [v1, finVal, Fin.sum_univ_seven, eceg2Weights1]; norm_num
      have h112 : v1 ({1, 2} : Set (Fin 7)) = 21 := by
        simp [v1, finVal, Fin.sum_univ_seven, eceg2Weights1]; norm_num
      have hnot : ¬ (v1 ({1, 2} : Set (Fin 7)) ≥ v1 ({0, 3, 4} : Set (Fin 7)) ∧
          v0 ({1, 2} : Set (Fin 7)) ≥ v0 ({0, 3, 4} : Set (Fin 7))) := by
        intro hc; linarith [hc.1]
      have hset : ({1, 2} : Set (Fin 7)) ∪ {5} = {1, 2, 5} := by ext x; fin_cases x <;> simp
      simp [hnot, hset]
    have hstep6 : eceg2Step v0 v1 (({0, 3, 4}, {1, 2, 5}), ({1, 2, 5}, {0, 3, 4})) (6 : Fin 7) =
        (({0, 3, 4, 6}, {1, 2, 5}), ({1, 2, 5}, {0, 3, 4, 6})) := by
      unfold eceg2Step
      have h1034 : v1 ({0, 3, 4} : Set (Fin 7)) = 24 := by
        simp [v1, finVal, Fin.sum_univ_seven, eceg2Weights1]; norm_num
      have h1125 : v1 ({1, 2, 5} : Set (Fin 7)) = 24 := by
        simp [v1, finVal, Fin.sum_univ_seven, eceg2Weights1]; norm_num
      have h0034 : v0 ({0, 3, 4} : Set (Fin 7)) = 37 := by
        simp [v0, finVal, Fin.sum_univ_seven, eceg2Weights0]; norm_num
      have h0125 : v0 ({1, 2, 5} : Set (Fin 7)) = 37 := by
        simp [v0, finVal, Fin.sum_univ_seven, eceg2Weights0]; norm_num
      have hc : v1 ({1, 2, 5} : Set (Fin 7)) ≥ v1 ({0, 3, 4} : Set (Fin 7)) ∧
          v0 ({1, 2, 5} : Set (Fin 7)) ≥ v0 ({0, 3, 4} : Set (Fin 7)) := ⟨by linarith, by linarith⟩
      have hset : ({0, 3, 4} : Set (Fin 7)) ∪ {6} = {0, 3, 4, 6} := by ext x; fin_cases x <;> simp
      simp [hc, hset]
    have hrun : res = (({0, 3, 4, 6}, {1, 2, 5}), ({1, 2, 5}, {0, 3, 4, 6})) := by
      change List.foldl (eceg2Step v0 v1) ((∅, ∅), (∅, ∅)) [0, 1, 2, 3, 4, 5, 6] = _
      simp only [List.foldl_cons, List.foldl_nil, hstep0, hstep1, hstep2, hstep3, hstep4,
        hstep5, hstep6]
    rw [hrun]
    simp [v0, finVal, Fin.sum_univ_seven, eceg2Weights0]; norm_num
  exact ⟨hv0, hnn0, hv1, hnn1, hmms, hval_eval,
    by rw [hmms, hval_eval]; norm_num, by rw [hmms, hval_eval]; norm_num⟩

/-- Agent 0 weights for Appendix E.1 (`subsec:ptas-fail`). -/
noncomputable def ccFailWeights0 : Fin 7 → ℝ := ![5, 3, 2, 4, 2, 1 / 2, 1 / 2]

/-- Agent 1 weights for Appendix E.1 (`subsec:ptas-fail`). -/
noncomputable def ccFailWeights1 : Fin 7 → ℝ := ![2, 1, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 2]

/-- Appendix E.1 (`subsec:ptas-fail`):
Simulating 2-agent cut-and-choose with `(1 - ε)`-MMS partitions (`ε = 1/5`) fails both ex-ante
proportionality (`8 < 8.5 = PROP_0`) and ex-post EFX (even if agent 0 switches to agent 1's
partition `S2`, she is not EFX-satisfied on `S2_1`). -/
theorem theorem_cut_and_choose_approx_failure :
    let v : Fin 2 → Set (Fin 7) → ℝ :=
      fun i ↦ if i = 0 then finVal ccFailWeights0 else finVal ccFailWeights1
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
  have hv : ∀ i, GameTheory.IsAdditiveOn Set.univ (v i) := fun i ↦ by
    fin_cases i
    · exact finVal_isAdditive ccFailWeights0
    · exact finVal_isAdditive ccFailWeights1
  have hnn : ∀ i, GameTheory.IsNonnegOn Set.univ (v i) := fun i ↦ by
    fin_cases i
    · exact finVal_isNonneg fun g ↦ by fin_cases g <;> simp [ccFailWeights0]
    · exact finVal_isNonneg fun g ↦ by fin_cases g <;> simp [ccFailWeights1]
  have hM : (Set.univ : Set (Fin 7)).Finite := Set.finite_univ
  have hv0M : v 0 Set.univ = 17 := by
    change finVal ccFailWeights0 Set.univ = 17
    rw [finVal_eq_sum]; simp [Fin.sum_univ_seven, ccFailWeights0]; norm_num
  have hv1M : v 1 Set.univ = 6 := by
    change finVal ccFailWeights1 Set.univ = 6
    rw [finVal_eq_sum]; simp [Fin.sum_univ_seven, ccFailWeights1]; norm_num
  have hmms0 : mmsVal (Set.univ : Set (Fin 7)) 2 (v 0) = 17 / 2 := by
    apply le_antisymm
    · have hle := mmsVal_le_propShare hM 2 (hv 0)
      rw [propShare_def, hv0M] at hle; linarith
    · have hopt : GameTheory.IsAllocationOn Set.univ
          (pairAlloc ({0, 1, 5} : Set (Fin 7)) {2, 3, 4, 6}) := by
        rw [isAllocationOn_pairAlloc_iff]
        refine ⟨?_, ?_⟩
        · ext x; fin_cases x <;> simp
        · rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
      have h1 : v 0 ({0, 1, 5} : Set (Fin 7)) = 17 / 2 := by
        change finVal ccFailWeights0 _ = _
        rw [finVal_eq_sum]; simp [Fin.sum_univ_seven, ccFailWeights0]; norm_num
      have h2 : v 0 ({2, 3, 4, 6} : Set (Fin 7)) = 17 / 2 := by
        change finVal ccFailWeights0 _ = _
        rw [finVal_eq_sum]; simp [Fin.sum_univ_seven, ccFailWeights0]; norm_num
      have hbm : (17 / 2 : ℝ) ≤ GameTheory.bundleMin
          (pairAlloc ({0, 1, 5} : Set (Fin 7)) {2, 3, 4, 6}) (v 0) := by
        rw [GameTheory.le_bundleMin_iff]; intro j; fin_cases j <;> simp [h1, h2]
      exact hbm.trans (bundleMin_le_mmsVal hM hopt)
  have hmms1 : mmsVal (Set.univ : Set (Fin 7)) 2 (v 1) = 3 := by
    apply le_antisymm
    · have hle := mmsVal_le_propShare hM 2 (hv 1)
      rw [propShare_def, hv1M] at hle; linarith
    · have hopt : GameTheory.IsAllocationOn Set.univ (pairAlloc S2.1 S2.2) := by
        rw [isAllocationOn_pairAlloc_iff]
        refine ⟨?_, ?_⟩
        · ext x; fin_cases x <;> simp [S2]
        · rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all [S2]
      have h1 : v 1 S2.1 = 3 := by
        change finVal ccFailWeights1 _ = _
        rw [finVal_eq_sum]; simp [S2, Fin.sum_univ_seven, ccFailWeights1]; norm_num
      have h2 : v 1 S2.2 = 3 := by
        change finVal ccFailWeights1 _ = _
        rw [finVal_eq_sum]; simp [S2, Fin.sum_univ_seven, ccFailWeights1]; norm_num
      have hbm : (3 : ℝ) ≤ GameTheory.bundleMin (pairAlloc S2.1 S2.2) (v 1) := by
        rw [GameTheory.le_bundleMin_iff]; intro j; fin_cases j <;> simp [h1, h2]
      exact hbm.trans (bundleMin_le_mmsVal hM hopt)
  have hv0S11 : v 0 S1.1 = 10 := by
    change finVal ccFailWeights0 _ = _
    rw [finVal_eq_sum]; simp [S1, Fin.sum_univ_seven, ccFailWeights0]; norm_num
  have hv0S12 : v 0 S1.2 = 7 := by
    change finVal ccFailWeights0 _ = _
    rw [finVal_eq_sum]; simp [S1, Fin.sum_univ_seven, ccFailWeights0]; norm_num
  have hv0S21 : v 0 S2.1 = 8 := by
    change finVal ccFailWeights0 _ = _
    rw [finVal_eq_sum]; simp [S2, Fin.sum_univ_seven, ccFailWeights0]; norm_num
  have hv0S22 : v 0 S2.2 = 9 := by
    change finVal ccFailWeights0 _ = _
    rw [finVal_eq_sum]; simp [S2, Fin.sum_univ_seven, ccFailWeights0]; norm_num
  have hv1S21 : v 1 S2.1 = 3 := by
    change finVal ccFailWeights1 _ = _
    rw [finVal_eq_sum]; simp [S2, Fin.sum_univ_seven, ccFailWeights1]; norm_num
  have hv1S22 : v 1 S2.2 = 3 := by
    change finVal ccFailWeights1 _ = _
    rw [finVal_eq_sum]; simp [S2, Fin.sum_univ_seven, ccFailWeights1]; norm_num
  have hS1 : GameTheory.IsAllocationOn Set.univ (pairAlloc S1.1 S1.2) := by
    rw [isAllocationOn_pairAlloc_iff]
    refine ⟨by ext x; fin_cases x <;> simp [S1], ?_⟩
    rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all [S1]
  have hS2 : GameTheory.IsAllocationOn Set.univ (pairAlloc S2.1 S2.2) := by
    rw [isAllocationOn_pairAlloc_iff]
    refine ⟨by ext x; fin_cases x <;> simp [S2], ?_⟩
    rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all [S2]
  have hv1S11 : v 1 S1.1 = 4 := by
    change finVal ccFailWeights1 _ = _
    rw [finVal_eq_sum]; simp [S1, Fin.sum_univ_seven, ccFailWeights1]; norm_num
  have hv1S12 : v 1 S1.2 = 2 := by
    change finVal ccFailWeights1 _ = _
    rw [finVal_eq_sum]; simp [S1, Fin.sum_univ_seven, ccFailWeights1]; norm_num
  refine ⟨hv, hnn, hS1, hS2, hmms0, hmms1, ?_, ?_, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hmms0, hv0S11, hv0S12]; norm_num
  · rw [hmms1, hv1S21, hv1S22]; norm_num
  · rw [propShare_def, hv0M, hv0S12, hv0S22]; norm_num
  · intro hefx
    have hdom :=
      (efxDominates_iff.mp ((isEFXSatisfied_iff.mp hefx) 0 (by decide))) 2 (by simp [S1])
    simp only [pairAlloc_zero, pairAlloc_one] at hdom
    have hrem : v 0 (S1.1 \ {2}) = 8 := by
      change finVal ccFailWeights0 _ = _
      rw [finVal_eq_sum]; simp [S1, Fin.sum_univ_seven, ccFailWeights0]; norm_num
    linarith
  · intro hefx
    have hdom :=
      (efxDominates_iff.mp ((isEFXSatisfied_iff.mp hefx) 1 (by decide))) 5 (by simp [S2])
    simp only [pairAlloc_zero, pairAlloc_one] at hdom
    have hrem : v 0 (S2.2 \ {5}) = 17 / 2 := by
      change finVal ccFailWeights0 _ = _
      rw [finVal_eq_sum]; simp [S2, Fin.sum_univ_seven, ccFailWeights0]; norm_num
    linarith

end TwoAgentCounterexamples

end Papers.arxiv_2602_14668
