module

/-
Formalization of Lemma 4.28 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.IndepSingle
public import Papers.arxiv_2610_40510.IndepPairs
import TauCeti.Probability.Distributions.Uniform.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite configuration-model moment bounds

Apply the two-sided profile Stirling estimates to the single-set and pair
counts. The number of pair profiles grows only polynomially in the order.
We keep both logarithmic errors explicit.
-/

public section
namespace Papers.arxiv_2610_40510.IndepMoment

open MeasureTheory Real Finset
open scoped Finset Papers.arxiv_2610_40510

variable {d n k : ℕ}

/-- First moment of the number of independent sets of size `k`. -/
@[expose] noncomputable def first (d n k : ℕ) : ℝ :=
  ∫ g, (#(marked g k) : ℝ) ∂cmMeasure d n

/-- Second moment of the same count. -/
@[expose] noncomputable def second (d n k : ℕ) : ℝ :=
  ∫ g, (#(marked g k) : ℝ) ^ 2 ∂cmMeasure d n

/-- Uniform error in the log first moment. -/
@[expose] noncomputable def firstError (d n : ℕ) : ℝ :=
  9 * (log (((d * n : ℕ) : ℝ) + 1) + 2)

/-- Uniform error in the log second moment, including the number of profiles. -/
@[expose] noncomputable def secondError (d n : ℕ) : ℝ :=
  16 * log d + (45 + 8 * log d) * log ((n : ℝ) + 1)

lemma first_lower (h : AdmissibleN d n) (hk : 2 * k ≤ n) :
    0 < first d n k ∧
      n * rate d ((k : ℝ) / n) - firstError d n ≤ log (first d n k) := by
  have := isProbabilityMeasure_cmMeasure h
  have hd : 1 ≤ d := by have := h.1; omega
  have hn : 1 ≤ n := by have := h.2.1; omega
  have hp := expected_profile_assignments_pos hd hn h.2.2 (feasible_single h.2.2 hk)
  have he : (∫ g, (#(fiber g (counts n k, edges d n k)) : ℝ) ∂cmMeasure d n) ≤ first d n k :=
    integral_mono Integrable.of_finite Integrable.of_finite
      (fun g => Nat.cast_le.mpr (single_le_marked g k))
  refine ⟨hp.trans_le he, le_trans ?_ (log_le_log hp he)⟩
  have h1 := stirling_expected_profile_assignments_ge hd hn h.2.2 (feasible_single h.2.2 hk)
  dsimp only at h1
  rw [single_rate hd hn hk] at h1
  norm_num [firstError] at h1 ⊢
  exact h1

lemma first_sq_le (h : AdmissibleN d n) (k : ℕ) : first d n k ^ 2 ≤ second d n k := by
  have := isProbabilityMeasure_cmMeasure h
  let f (g : RegPairing d n) := (#(marked g k) : ℝ)
  let m := ∫ g, f g ∂cmMeasure d n
  have he : (∫ g, 2 * m * f g - m ^ 2 ∂cmMeasure d n) ≤
      (∫ g, f g ^ 2 ∂cmMeasure d n) := by
    exact integral_mono Integrable.of_finite Integrable.of_finite fun g => by
      linarith [sq_nonneg (f g - m)]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const, probReal_univ, one_smul] at he
  change 2 * m * m - m ^ 2 ≤ second d n k at he
  change m ^ 2 ≤ second d n k
  linarith

private lemma sum_second (h : AdmissibleN d n) (hx : Suitable d ((k : ℝ) / n)) :
    second d n k ≤ ∑ p ∈ capped d n (2 * rate d ((k : ℝ) / n)),
      ∫ g, (#(fiber g p) : ℝ) ∂cmMeasure d n := by
  have hd : 1 ≤ d := by have := h.1; omega
  have hn : 1 ≤ n := by have := h.2.1; omega
  unfold second
  simp only [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    smul_eq_mul, ← mul_sum]
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun g hg =>
    square_le_fibers hd hn (SimpleGraph.mem_pairingFinset.mp hg) hx) (by positivity)

private lemma sum_cap_bound (h : AdmissibleN d n) (R : ℝ) :
    (∑ p ∈ capped d n R, ∫ g, (#(fiber g p) : ℝ) ∂cmMeasure d n) ≤
      exp (n * R + secondError d n) := by
  have hd : 1 ≤ d := by have := h.1; omega
  have hn : 1 ≤ n := by have := h.2.1; omega
  have hd0 : (0 : ℝ) < d := by positivity
  let c := 25 + 8 * log d
  have hb (p) (hp : p ∈ capped d n R) : (∫ g, (#(fiber g p) : ℝ) ∂cmMeasure d n) ≤
      exp (n * R + c * log ((n : ℝ) + 1)) := by
    have ⟨hm, hr⟩ := mem_filter.mp hp
    refine (stirling_expected_profile_assignments_le hd hn h.2.2
      (mem_feasibleProfilesFinset.mp hm)).trans (exp_le_exp.mpr ?_)
    norm_num [c]
    linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc : (#(capped d n R) : ℝ) ≤ (d : ℝ) ^ 16 * ((n : ℝ) + 1) ^ 20 := by
    exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
      (card_feasibleProfilesFinset_le n d 4 hd)
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq ?_
  rw [← exp_log hd0, ← exp_nat_mul]
  have hpow : ((n : ℝ) + 1) ^ 20 = exp ((20 : ℝ) * log ((n : ℝ) + 1)) := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, exp_log (by positivity)]
  rw [hpow, ← exp_add, ← exp_add]
  congr 1
  unfold c secondError
  push_cast
  ring

lemma second_upper (h : AdmissibleN d n) (hx : Suitable d ((k : ℝ) / n)) :
    second d n k ≤ exp (n * (2 * rate d ((k : ℝ) / n)) + secondError d n) :=
  (sum_second h hx).trans (sum_cap_bound h _)

end Papers.arxiv_2610_40510.IndepMoment
