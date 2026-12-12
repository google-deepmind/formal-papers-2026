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

public import Papers.arxiv_2611_05981.ConnectivityReduction
public import Papers.arxiv_2611_05981.ConnectProbability

/-!
# Transferring the asymptotic reduction to the return value of Connect

The probability here counts every verified path returned by the executable
procedure, with independent uniform auxiliary clauses and update proposals.
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Filter Finset

variable {n k m b T D : ℕ}

/-- Every successful return meets the linear budget, for any repair procedure. -/
theorem run_correct {R : RepairRule n k} {d a : FormulaDraw n k m} {σ τ : Assignment n}
    {us : Schedule n (T * n)} {w : List (Fin n)} (h : connect R b d a σ τ us = some w) :
    SatisfyingPath (drawFormula d) univ σ τ w ∧ w.length ≤ budget n m T b := by
  simpa only [budget, add_mul, mul_assoc] using connect_correct h

/-- Conditional probability of a certificate versus a verified return. -/
theorem certified_le_run (hk : 2 ≤ k) (hkn : k ≤ n) (hb : 0 < b) (T D : ℕ)
    (R : RepairRule n k) {d : FormulaDraw n k m} {σ τ : Assignment n}
    (hσ : σ ∈ drawSolutions d) (hτ : τ ∈ drawSolutions d) :
    certified hkn b T D R d σ τ ≤ runProbability hkn R b (T * n) d σ τ := by
  by_cases hm : m = 0
  · subst m
    rw [runProbability_empty (by omega)]
    rfl
  obtain ⟨hρ, _, hρ'⟩ := repairScale_bounds hk
  rw [certified, ite_eq_right hm]
  exact good_prob_le_run_prob (Nat.one_le_iff_ne_zero.mpr hm) hkn hb hρ hρ' _ R hσ hτ

open scoped Classical in
/-- Conditional reduction for Theorem 1.1 with Algorithm 2's actual probability
of success. The input estimates for positive clause counts remain explicit. -/
theorem eventual_connectivity_run {γ : ℝ} (hγ : γ ≤ 1) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ T : ℕ, ∃ b : ℕ, 0 < b ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ connectivityDensity k γ →
        ∀ R : RepairRule n k, (1 ≤ m → Inputs hkn m T D R) →
          1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
            Typical (drawFormula d) (runProbability hkn R b (T * n) d) (budget n m T b),
            drawMass hkn d := by
  filter_upwards [eventual_connectivity_reduction hγ, eventually_ge_atTop 2] with k h hk
  filter_upwards [h] with D hD
  intro T
  obtain ⟨b, hb, hlarge⟩ := hD T
  refine ⟨b, hb, ?_⟩
  filter_upwards [hlarge] with n hn
  obtain ⟨hkn, hprob⟩ := hn
  refine ⟨hkn, ?_⟩
  intro m hα R hi
  refine (hprob m hα R hi).trans (sum_le_sum_of_subset_of_nonneg ?_
    (fun d _ _ ↦ (drawMass_pos hkn d).le))
  intro d hd
  obtain ⟨hd, hg⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hd, hg.mono (fun _ hσ _ hτ ↦ certified_le_run hk hkn hb T D R hσ hτ)⟩

end

end Papers.arxiv_2611_05981.Connectivity
