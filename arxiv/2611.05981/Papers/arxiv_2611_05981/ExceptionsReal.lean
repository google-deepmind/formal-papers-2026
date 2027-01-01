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


public import Papers.arxiv_2611_05981.ExceptionReduction
public import Papers.arxiv_2611_05981.EscapeReal

/-!
# The exceptional-clause bound at a real Poisson mean

The deletion estimate uses the actual mean of the Poisson experiment.
This preserves the tail for all positive real thresholds, with no rounding loss.
-/

namespace Papers.arxiv_2611_05981.ConnectEvents

public section

open Finset Augmentation Spread Neighborhood PoissonSupport
open scoped NNReal

variable {n k t D : ℕ} {ρ η s : ℝ} {a : ℝ≥0}

/-- Lemma 7.7(ii) at a fixed time and starting point, from the corresponding
escape bound in Lemma 7.9. The Poisson mean may be zero. -/
theorem exceptions_of_escape_real (hk : 4 ≤ k) (hkn : k ≤ n) (ha : (a : ℝ) ≤ 2 ^ k * n)
    (hρ : 0 < ρ) (hρk : ρ ≤ 1 / (k : ℝ)) (hs : 0 < s) (z : Assignment n)
    (hesc : avg (atom a) (fixedMass (clauseWeight hkn) (shortRate t k D ρ η z)) ≤
      Real.exp (-4 * ρ ^ 10 * n)) :
    avg (atom a) (fixedMass (clauseWeight hkn) (manyRate t k D ρ η s z)) ≤
      Real.exp (-4 * ρ ^ 10 * n) + (Real.exp 1 * (ρ ^ 5 * n) / s) ^ s := by
  have hn : 0 < n := by omega
  obtain ⟨r, hr, hb⟩ := factorial_cutoff (by positivity : 0 < ρ ^ 5 * n) hs
  have hf : avg (atom a) (fixedMass (clauseWeight hkn) (farRate t ρ z r)) ≤
      (ρ ^ 5 * n) ^ r / r.factorial := poisson_far_many_real hk hkn ha hρ hρk t z r
  refine le_trans ?_ (add_le_add hesc (hf.trans hb))
  have hw := fun c ↦ (clauseWeight_pos hkn c).le
  have hsum (f : Multiset (RandomClause n k) → ℝ) (h : Pay f) :=
    ((atom_prob a).summable (fixedMass_mem hw (sum_clauseWeight hkn) h)).hasSum
  refine hasSum_le ?_ (hsum _ (fun _ ↦ scheduleRate_mem _))
    ((hsum _ (fun _ ↦ scheduleRate_mem _)).add (hsum _ (fun _ ↦ scheduleRate_mem _)))
  intro j
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ((atom_prob a).pos j)
  simp only [fixedMass, ← sum_add_distrib]
  refine sum_le_sum fun d _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (rates_cover hr z (bag d)) (prod_nonneg fun _ _ ↦ hw _)

open Filter Connectivity

/-- Lemma 7.7(ii). A uniform time multiplier works for every nonnegative
admissible Poisson mean, every starting point and every positive real threshold. -/
theorem real_exceptions :
    ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, ∀ᶠ T : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ (hkn : k ≤ n) (a : ℝ≥0), (a : ℝ) / n ≤ Connectivity.endpoint k →
        ∀ t : ℕ, T * n ≤ t → ∀ (z : Assignment n) (s : ℝ), 0 < s →
          avg (atom a) (fixedMass (clauseWeight hkn)
            (manyRate t k D (repairScale k) (treeTolerance k) s z)) ≤
              Real.exp (-4 * repairScale k ^ 10 * n) +
                (Real.exp 1 * (repairScale k ^ 5 * n) / s) ^ s := by
  filter_upwards [Escape.real_escape, eventual_density SoftField.gammaStar_bounds.2,
    eventually_ge_atTop 4] with k he hd hk D
  obtain ⟨hρ, hρk, _⟩ := repairScale_bounds (k := k) (by omega)
  filter_upwards [he D] with T hT
  filter_upwards [hT] with n hn hkn a ha t ht z s hs
  have hpos : 0 < n := by omega
  have hu : (a : ℝ) / n ≤ 2 ^ k :=
    (ha.trans hd.1).trans (div_le_self (by positivity) (by norm_num))
  exact exceptions_of_escape_real hk hkn ((div_le_iff₀ (by positivity : 0 < (n : ℝ))).mp hu)
    hρ hρk hs z (hn hkn a ha t ht z)

end

end Papers.arxiv_2611_05981.ConnectEvents
