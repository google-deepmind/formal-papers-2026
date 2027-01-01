module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.EscapeReduction
import Mathlib.Tactic.Linarith

/-!
# Initial mass from the root-flow lower tail

In the proof of Lemma 7.9 only roots passing the local tree test on the
retained formula are used in the flow comparison. Deleting occurrences
preserves that test and each lost root costs at most one unit of flow.
-/

namespace Papers.arxiv_2611_05981.Escape

open Finset Augmentation ConnectEvents

variable {n m k D : ℕ} {η ρ : ℝ}

/-- Deactivating clauses in an indexed formula preserves every passing root. -/
public theorem local_tree_of_subset {F : Formula n m} {I J : Finset (Fin m)}
    {r : ℕ} {v : Fin n} (hij : I ⊆ J) (h : LocallyTreeStructured F J r D v) :
    LocallyTreeStructured F I r D v := by
  have hi : (factorBall F I r v).2 ⊆ J := factorBall_clauses_subset.trans hij
  have hv : (factorBall F I r v).1 ⊆ (factorBall F J r v).1 :=
    fun _ hu ↦ mem_factorBall_variables.mpr (factorBall_variable_walk (subset_univ _) hi hu)
  have hc : (factorBall F I r v).2 ⊆ (factorBall F J r v).2 :=
    fun _ hu ↦ mem_factorBall_clauses.mpr (factorBall_clause_walk (subset_univ _) hi hu)
  refine ⟨SimpleGraph.IsAcyclic.anti ?_ h.1, ?_⟩
  · rintro (u | i) (w | j) ha
    · simp at ha
    · obtain ⟨hj, huj, hu⟩ := restrictedFactorGraph_adj.mp ha
      exact restrictedFactorGraph_adj.mpr ⟨hc hj, huj, hv hu⟩
    · obtain ⟨hi, hwi, hw⟩ := restrictedFactorGraph_adj.mp ha.symm
      exact (restrictedFactorGraph_adj.mpr ⟨hc hi, hwi, hv hw⟩).symm
    · simp at ha
  · intro u hu
    refine le_trans (card_le_card ?_) (h.2 u (hv hu))
    exact fun j hj ↦ mem_filter.mpr ⟨hij (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩

open scoped Classical in
/-- Restricting the sum of flows to passing roots loses at most `η n`. -/
public theorem passing_root_flow {F : Formula n m} (I : Finset (Fin m))
    (ht : LocalTreeStructure F k D η) {f : Fin n → ℝ} (hf : ∀ i, f i ≤ 1)
    (hs : 3 * η * n ≤ ∑ i, f i) :
    2 * η * n ≤ ∑ i ∈ univ.filter (LocallyTreeStructured F I (2 * k + 4) D), f i := by
  let T := univ.filter (LocallyTreeStructured F I (2 * k + 4) D)
  have hT : (1 - η) * n ≤ (T.card : ℝ) := by
    refine le_trans ht (Nat.cast_le.mpr (card_le_card ?_))
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, local_tree_of_subset (subset_univ I) (mem_filter.mp hi).2⟩
  have hcard : (Tᶜ.card : ℝ) + T.card = n := by
    have h := card_compl_add_card T
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hl : (∑ i ∈ Tᶜ, f i) ≤ (Tᶜ.card : ℝ) := by
    simpa using sum_le_sum (s := Tᶜ) fun i _ ↦ hf i
  rw [← sum_add_sum_compl T] at hs
  change 2 * η * n ≤ ∑ i ∈ T, f i
  linarith only [hT, hcard, hl, hs]

open scoped Classical in
/-- The static root-flow tail at each fixed starting assignment implies
the initial bad-state bound in the reduction of Lemma 7.9. -/
public theorem initialMass_of_root_tail (hkn : k ≤ n)
    {G : Multiset (RandomClause n k) → Finset (Assignment n)}
    (g : Multiset (RandomClause n k) → Assignment n → Fin n → ℝ)
    (hg : ∀ S x i, g S x i ≤ 1)
    (hgood : ∀ S z, 2 * η * n ≤
      (∑ i ∈ univ.filter (LocallyTreeStructured (drawFormula (indexed S))
        (kept S z) (2 * k + 4) D), g (alive S z) z i) → z ∈ G (alive S z))
    (htail : ∀ z, poissonMass (clauseWeight hkn)
      (fun S ↦ if (∑ i, g (alive S z) z i) < 3 * η * n then 1 else 0) m ≤
        Real.exp (-10 * ρ ^ 8 * n)) :
    InitialMass hkn m D η ρ G := by
  let bad (z : Assignment n) (S : Multiset (RandomClause n k)) : ℝ :=
    if (∑ i, g (alive S z) z i) < 3 * η * n then 1 else 0
  have hb (z : Assignment n) (S : Multiset (RandomClause n k)) :
      bad z S ∈ Set.Icc (0 : ℝ) 1 := by unfold bad; split <;> simp
  have hmiss (z : Assignment n) (S : Multiset (RandomClause n k)) :
      missRate D η G z 0 S ≤ bad z S := by
    unfold bad
    split
    · exact (scheduleRate_mem _).2
    next h =>
      have hno : ¬ (LocalTreeStructure (drawFormula (indexed S)) k D η ∧ z ∉ G (alive S z)) :=
        fun hbad ↦ hbad.2 (hgood S z (passing_root_flow (kept S z) hbad.1
          (hg (alive S z) z) (le_of_not_gt h)))
      simp [missRate, scheduleRate, endpoint, hno]
  unfold InitialMass
  calc
    _ ≤ ∑ z : Assignment n, Real.exp (-10 * ρ ^ 8 * n) := by
      refine sum_le_sum fun z _ ↦ le_trans ?_ (htail z)
      simpa only [zero_add, sum_range_one, add_zero] using
        poisson_union_add hkn m 0 (F := missRate D η G z 0) (G := fun _ ↦ bad z)
          (b := 0) (fun _ ↦ scheduleRate_mem _) (fun _ ↦ hb z)
          (fun S ↦ by simpa using hmiss z S)
    _ = _ := by simp [Assignment]

end Papers.arxiv_2611_05981.Escape
