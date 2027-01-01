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

public import Papers.arxiv_2611_05981.ExceptionMarks
public import Papers.arxiv_2611_05981.ExceptionScope
public import Papers.arxiv_2611_05981.PoissonDeletion

/-!
# Exceptional clauses after escape from the Hamming ball

For Lemma 7.7(ii), distinguish an exceptional clause and delete that copy.
The walk only sees clauses satisfied by the starting assignment, so its entire
trajectory stays fixed. When the endpoint is far away, the total intensity for
putting an exceptional clause back is at most `ρ ^ 5 * n`. This proves a tail
bound directly in the Poisson experiment without conditioning on a null event.
-/

namespace Papers.arxiv_2611_05981.ConnectEvents

public section

open Finset Augmentation ProbabilityTheory
open scoped NNReal

noncomputable section

variable {n k m t : ℕ} {ρ : ℝ}

/-- The distance event together with at least `r` exceptional clauses. -/
@[expose] def farMany (ρ : ℝ) (z : Assignment n) (r : ℕ)
    (S : Multiset (RandomClause n k)) (us : Schedule n t) : Prop :=
  8 * Real.log (1 / ρ) * n / k ≤ hammingDist z (endpoint z us S) ∧
    r ≤ (exceptionalClauses S z (endpoint z us S)).card

/-- Schedule probability of reaching a far endpoint with many exceptional clauses. -/
@[expose] def farRate (t : ℕ) (ρ : ℝ) (z : Assignment n) (r : ℕ)
    (S : Multiset (RandomClause n k)) : ℝ :=
  scheduleRate (farMany (t := t) ρ z r S)

private def markRate (t : ℕ) (ρ : ℝ) (z : Assignment n) (r : ℕ)
    (S : Multiset (RandomClause n k)) (c : RandomClause n k) : ℝ :=
  scheduleRate (fun us : Schedule n t ↦ farMany ρ z (r + 1) S us ∧ marked z (endpoint z us S) c)

private theorem mark_sum (t : ℕ) (ρ : ℝ) (z : Assignment n) (r : ℕ)
    (d : FormulaDraw n k m) :
    (r + 1 : ℝ) * farRate t ρ z (r + 1) (bag d) ≤
      ∑ i, markRate t ρ z r (bag d) (d i) := by
  classical
  simp only [farRate, markRate, scheduleRate, ← sum_div, ← mul_div_assoc]
  rw [mul_sum, sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun us _ ↦ ?_) (by positivity)
  by_cases hu : farMany ρ z (r + 1) (bag d) us
  · simp only [hu, true_and, ↓reduceIte, mul_one, marked_bag]
    exact_mod_cast hu.2
  · simp [hu]

private theorem marked_previous {z : Assignment n} {r : ℕ} {S : Multiset (RandomClause n k)}
    {us : Schedule n t} {c : RandomClause n k}
    (h : farMany ρ z (r + 1) ({c} + S) us ∧ marked z (endpoint z us ({c} + S)) c) :
    farMany ρ z r S us ∧ marked z (endpoint z us S) c := by
  obtain ⟨he, hc⟩ := marked_insert h.2
  rw [farMany, he, hc] at h
  exact ⟨⟨h.1.1, Nat.le_of_succ_le_succ h.1.2⟩, h.2⟩

private theorem mark_weight (hk : 4 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n)
    (hρ : 0 < ρ) (hρk : ρ ≤ 1 / (k : ℝ)) (z : Assignment n) (r : ℕ)
    (S : Multiset (RandomClause n k)) (t : ℕ) :
    m * (∑ c, clauseWeight hkn c * markRate t ρ z r ({c} + S) c) ≤
      ρ ^ 5 * n * farRate t ρ z r S := by
  classical
  simp only [markRate, farRate, scheduleRate, ← mul_div_assoc, ← sum_div]
  simp only [mul_sum]
  rw [sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun us _ ↦ ?_) (by positivity)
  simp only [← mul_sum]
  refine le_trans (b := m * ∑ c : RandomClause n k,
    if farMany ρ z r S us ∧ marked z (endpoint z us S) c then clauseWeight hkn c else 0) ?_ ?_
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ ?_) (by positivity)
    split
    · next h => simp [ite_eq_left (marked_previous h)]
    · simp only [mul_zero]
      split
      · exact (clauseWeight_pos hkn c).le
      · exact le_rfl
  by_cases hu : farMany ρ z r S us
  · simp only [hu, true_and, ↓reduceIte, mul_one, marked]
    exact exceptionalClause_weight_mean hk hkn hm hρ
      ((le_div_iff₀' (by positivity : (0 : ℝ) < k)).mp hρk) hu.1
  · simp [hu]

/-- The joint probability of escaping the ball and having at least `r`
exceptional occurrences, uniform in the walk duration and the starting point. -/
theorem poisson_far_many_real (hk : 4 ≤ k) (hkn : k ≤ n) {a : ℝ≥0}
    (ha : (a : ℝ) ≤ 2 ^ k * n) (hρ : 0 < ρ) (hρk : ρ ≤ 1 / (k : ℝ))
    (t : ℕ) (z : Assignment n) (r : ℕ) :
    (∑' j, (poissonMeasure a).real {j} * fixedMass (clauseWeight hkn) (farRate t ρ z r) j) ≤
      (ρ ^ 5 * n) ^ r / r.factorial := by
  refine poisson_deletion_tail_real a (fun c ↦ (clauseWeight_pos hkn c).le)
    (sum_clauseWeight hkn) (by positivity) _ (fun _ _ ↦ scheduleRate_mem _) (markRate t ρ z)
    (fun i _ d ↦ mark_sum t ρ z i d) ?_ r
  intro i S
  refine le_trans ?_ (mark_weight hk hkn le_rfl hρ hρk z i S t)
  refine mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] using ha) (sum_nonneg fun c _ ↦ ?_)
  exact mul_nonneg (clauseWeight_pos hkn c).le (scheduleRate_mem _).1

/-- Specialization to integer means for the augmentation argument. -/
theorem poisson_far_many (hk : 4 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n)
    (hρ : 0 < ρ) (hρk : ρ ≤ 1 / (k : ℝ)) (t : ℕ) (z : Assignment n) (r : ℕ) :
    poissonMass (clauseWeight hkn) (farRate t ρ z r) m ≤ (ρ ^ 5 * n) ^ r / r.factorial := by
  refine poisson_far_many_real hk hkn (a := m) ?_ hρ hρk t z r
  exact_mod_cast hm

end

end

end Papers.arxiv_2611_05981.ConnectEvents
