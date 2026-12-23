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

public import Papers.arxiv_2611_05981.ExploreEvent

/-!
# A finite partition of the Poisson experiment
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

noncomputable section

open Finset Augmentation ForwardForcing

variable {n k : ℕ}

theorem risk_partition (hkn : k ≤ n) (m : ℕ) {ι : Type} (I : Finset ι)
    (A : ι → RowEvent n k) (ha : ∀ S i, i ∈ I → ∀ j, j ∈ I → A i S → A j S → i = j) :
    (∑ i ∈ I, risk hkn m (A i)) = risk hkn m (fun S ↦ ∃ i ∈ I, A i S) := by
  classical
  let f (i : ι) (S) : ℝ := if A i S then 1 else 0
  have he (S) : (if ∃ i ∈ I, A i S then (1 : ℝ) else 0) = ∑ i ∈ I, f i S := by
    split
    · next h =>
      obtain ⟨i, hi, hA⟩ := h
      rw [sum_eq_single_of_mem i hi]
      · exact (ite_eq_left hA).symm
      · exact fun j hj hn ↦ ite_eq_right fun h ↦ hn (ha S j hj i hi h hA)
    · next h =>
      exact (sum_eq_zero fun i hi ↦ ite_eq_right fun hi' ↦ h ⟨i, hi, hi'⟩).symm
  have hs (i : ι) (_ : i ∈ I) := poissonMass_summable
    (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
    (f := f i) (fun _ ↦ by unfold f; split <;> simp) m
  have he' (j : ℕ) : fixedMass (clauseWeight hkn) (fun S ↦ ∑ i ∈ I, f i S) j =
      ∑ i ∈ I, fixedMass (clauseWeight hkn) (f i) j := by
    simp only [fixedMass, mul_sum]
    rw [sum_comm]
  rw [risk_eq hkn m (fun S ↦ ∃ i ∈ I, A i S)]
  simp only [risk, he, poissonMass, he', mul_sum]
  exact (hasSum_sum (fun i hi ↦ (hs i hi).hasSum)).tsum_eq.symm

theorem row_risk_univ (hkn : k ≤ n) (m : ℕ) : risk hkn m (fun _ ↦ True) = 1 := by
  have he (j : ℕ) : fixedMass (clauseWeight hkn) (fun _ ↦ 1) j = 1 := by
    simp only [fixedMass, mul_one]
    rw [← Fintype.prod_sum (fun _ : Fin j ↦ clauseWeight hkn)]
    simp [sum_clauseWeight]
  simp only [risk, ↓reduceIte, poissonMass, he, mul_one,
    ProbabilityTheory.poissonMeasure_real_singleton]
  exact (ProbabilityTheory.hasSum_one_poissonMeasure m).tsum_eq

end

end

end Papers.arxiv_2611_05981.LocalRepair
