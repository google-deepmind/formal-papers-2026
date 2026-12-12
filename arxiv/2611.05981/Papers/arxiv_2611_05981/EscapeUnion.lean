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

public import Papers.arxiv_2611_05981.PoissonComparison

/-!
# Averaging an escape estimate over the Poisson law

The bound in Lemma 7.9 includes one bad-state probability per time and an
additive constant for hitting a small set. The constant need not lie in
the unit interval, so we integrate it separately using normalization.
-/

namespace Papers.arxiv_2611_05981.Escape

open Finset Augmentation ProbabilityTheory

/-- A union bound with an additive error of arbitrary size, for random
multisets with a Poisson number of independent clauses. -/
public theorem poisson_union_add {n k : ℕ} (hkn : k ≤ n) (m N : ℕ)
    {F : Multiset (RandomClause n k) → ℝ} {G : ℕ → Multiset (RandomClause n k) → ℝ}
    {b : ℝ} (hF : ∀ S, F S ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ j S, G j S ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ S, F S ≤ (∑ j ∈ range (N + 1), G j S) + b) :
    poissonMass (clauseWeight hkn) F m ≤
      (∑ j ∈ range (N + 1), poissonMass (clauseWeight hkn) (G j) m) + b := by
  have hw := fun c ↦ (clauseWeight_pos hkn c).le
  have hw' := sum_clauseWeight hkn
  have hb : HasSum (fun l ↦ (poissonMeasure m).real {l} * b) b := by
    simpa only [poissonMeasure_real_singleton, one_mul] using
      (hasSum_one_poissonMeasure m).mul_right b
  have hs := hasSum_sum (s := range (N + 1)) fun j _ ↦
    (poissonMass_summable hw hw' (hG j) m).hasSum
  refine hasSum_le ?_ (poissonMass_summable hw hw' hF m).hasSum (hs.add hb)
  intro l
  rw [← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [fixedMass_draw]
  have he : b = ∑ d : FormulaDraw n k l, drawMass hkn d * b := by
    rw [← sum_mul, sum_drawMass, one_mul]
  rw [sum_comm (s := range (N + 1)), he, ← sum_add_distrib]
  refine sum_le_sum fun d _ ↦ ?_
  rw [← mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h _) (drawMass_pos hkn d).le

end Papers.arxiv_2611_05981.Escape
