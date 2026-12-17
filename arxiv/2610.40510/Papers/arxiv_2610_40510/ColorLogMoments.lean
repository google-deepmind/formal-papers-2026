module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorObservable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First and second logarithmic moments

The likelihood can vanish at boundary messages. Expressing the second
logarithmic moment via the entropy of the square root proves continuity
there and provides a uniform estimate of the one-step variance.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open MeasureTheory ProbabilityTheory Finset BetheVariation
open scoped Finset Papers.arxiv_2610_40510

variable {q : ℕ}

lemma ent_cts : Continuous ent := Real.continuous_mul_log

private lemma abs_ent (x : ℝ) : |ent x| ≤ 1 + x ^ 2 := by
  have e : |ent x| = |ent (|x|)| := by
    simp [ent, abs_mul]
  rw [e, ent, abs_le]
  have h := abs_nonneg x
  constructor
  · linarith [Real.self_sub_one_le_mul_log h, sq_nonneg x]
  · rcases h.eq_or_lt with hx | hx
    · rw [← hx, zero_mul]
      positivity
    · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) h, sq_abs x]

/-- The entropy of a test function. -/
@[expose] noncomputable def entropy (F : Test q) : Test q :=
  ⟨fun k x => ent (ev k x F), test_of_le _ (fun k => ent_cts.comp (ev_cts F k))
    (1 + F ^ 2) (fun k x => by simp only [map_add, map_one, map_pow]; exact abs_ent _)⟩

lemma ev_entropy (F : Test q) (k : ℕ) (x : Fin k → Msg q) :
    ev k x (entropy F) = ent (ev k x F) := rfl

/-- A continuous extension of the second logarithmic moment on the nonnegative axis. -/
@[expose] noncomputable def logSq (x : ℝ) : ℝ := 4 * ent (√x) ^ 2

lemma logSq_cts : Continuous logSq :=
  continuous_const.mul ((ent_cts.comp Real.continuous_sqrt).pow 2)

lemma logSq_eq {x : ℝ} (hx : 0 ≤ x) : logSq x = x * Real.log x ^ 2 := by
  rw [logSq, ent, mul_pow, Real.sq_sqrt hx, Real.log_sqrt hx]
  ring

lemma logSq_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    logSq (x * y) = x * logSq y + logSq x * y + 2 * ent x * ent y := by
  rw [logSq_eq (mul_nonneg hx hy), logSq_eq hx, logSq_eq hy, ent, ent]
  rcases hx.eq_or_lt with hx | hx
  · simp [← hx]
  rcases hy.eq_or_lt with hy | hy
  · simp [← hy]
  rw [Real.log_mul hx.ne' hy.ne']
  ring

lemma logSq_le {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    logSq x ≤ 4 * |1 - x| := by
  rcases le_total x 1 with h | h
  · have h1 : √x ≤ 1 := Real.sqrt_le_one.mpr h
    have h2 : ent (√x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (Real.log_nonpos (Real.sqrt_nonneg _) h1)
    have h3 : √x - 1 ≤ ent (√x) := Real.self_sub_one_le_mul_log (Real.sqrt_nonneg _)
    rw [logSq, abs_of_nonneg (sub_nonneg.mpr h)]
    have hs : ent (√x) ^ 2 ≤ (√x - 1) ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h1),
        mul_nonpos_of_nonpos_of_nonneg h2 (sub_nonneg.mpr h3)]
    nlinarith [Real.sq_sqrt hx, mul_le_of_le_one_right (Real.sqrt_nonneg x) h1]
  · rw [logSq_eq hx, abs_of_nonpos (sub_nonpos.mpr h)]
    have hl : Real.log x ^ 2 ≤ (x - 1) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg h) (Real.log_le_sub_one_of_pos (by linarith)) 2
    have : (x - 1) ^ 2 ≤ x - 1 := by nlinarith
    nlinarith [mul_le_mul hx2 (hl.trans this) (sq_nonneg _) (by norm_num)]

/-- The second logarithmic moment of a test. -/
@[expose] noncomputable def logSquare (F : Test q) : Test q :=
  ⟨fun k x => logSq (ev k x F), test_of_le _ (fun k => logSq_cts.comp (ev_cts F k))
    ((8 : ℝ) • (1 + F ^ 2) ^ 2) (fun k x => by
      simp only [map_smul, map_add, map_one, map_pow, smul_eq_mul, logSq]
      generalize ev k x F = u
      rw [abs_of_nonneg (by positivity)]
      rcases le_total u 0 with hu | hu
      · rw [Real.sqrt_eq_zero_of_nonpos hu, ent_zero, zero_pow (by decide), mul_zero]
        positivity
      · have h := pow_le_pow_left₀ (abs_nonneg _) (abs_ent (√u)) 2
        rw [sq_abs, Real.sq_sqrt hu] at h
        have h1 : (1 + u) ^ 2 ≤ 2 * (1 + u ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (1 - u), sq_nonneg (u ^ 2)]
        linarith)⟩

lemma ev_logSquare (F : Test q) (k : ℕ) (x : Fin k → Msg q) :
    ev k x (logSquare F) = logSq (ev k x F) := rfl

end Papers.arxiv_2610_40510.ColorEntropy
