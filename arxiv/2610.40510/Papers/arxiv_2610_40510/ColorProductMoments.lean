module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy and variance of a color likelihood

After tilting by one color's likelihood, the logarithm is a sum of independent
increments. We verify the two moment identities by conditioning on one neighbor
and then applying the Poisson factorial moments. No logarithm is divided out.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open MeasureTheory ProbabilityTheory Finset BetheVariation
open scoped Finset Papers.arxiv_2610_40510

variable {q : ℕ} {ν : Law q} {t : ℝ}

/-- Mean log likelihood under the tilt by `W a`. -/
@[expose] noncomputable def center (ν : Law q) (t : ℝ) (a : Fin q) : ℝ := 2 * t * theta ν a

/-- One-neighbor second logarithmic moment. -/
@[expose] noncomputable def stepSq (ν : Law q) (a : Fin q) : ℝ :=
  ∫ x, logSq (v a x) ∂(ν : Measure (Msg q))

private lemma integrate_step {k : ℕ} {F G : Test q}
    (h : ∀ y : Fin k → Msg q, (∫ x, ev (k + 1) (Fin.cons x y) F ∂(ν : Measure (Msg q))) =
      ev k y G) : atDegree ν (k + 1) F = atDegree ν k G := by
  rw [atDegree_def, iid_succ _ (ev_cts F _), atDegree_def]
  exact integral_congr_ae (ae_of_all _ h)

private lemma W_step (a : Fin q) {k : ℕ} (x : Msg q) (y : Fin k → Msg q) :
    ev (k + 1) (Fin.cons x y) (W a) = v a x * ev k y (W a) := by
  simp [ev_W, Fin.prod_univ_succ]

private lemma ent_step (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) (k : ℕ) :
    atDegree ν (k + 1) (entropy (W a)) =
      atDegree ν k (entropy (W a) + (theta ν a / ((q : ℝ) - 1)) • W a) := by
  apply integrate_step
  intro y
  have hc : Continuous fun x => ent (v a x) := ent_cts.comp (v_cts a)
  simp only [ev_entropy, W_step, ent_mul, map_add, map_smul, smul_eq_mul]
  rw [integral_add ((int_cts (v_cts a)).mul_const _) ((int_cts hc).mul_const _),
    integral_mul_const, integral_mul_const, v_mean hq hν, v_entropy hq hν, one_mul]

private lemma square_step (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) (k : ℕ) :
    atDegree ν (k + 1) (logSquare (W a)) =
      atDegree ν k (logSquare (W a) + stepSq ν a • W a +
        (2 * (theta ν a / ((q : ℝ) - 1))) • entropy (W a)) := by
  apply integrate_step
  intro y
  have hc : Continuous fun x => ent (v a x) := ent_cts.comp (v_cts a)
  have hd : Continuous fun x => logSq (v a x) := logSq_cts.comp (v_cts a)
  simp only [ev_logSquare, W_step, logSq_mul (v_nonneg hq a _) (W_nonneg hq a k y),
    map_add, map_smul, smul_eq_mul, ev_entropy]
  have h1 := (int_cts (μ := (ν : Measure (Msg q))) (v_cts a)).mul_const
    (logSq (ev k y (W a)))
  have h2 := (int_cts (μ := (ν : Measure (Msg q))) hd).mul_const (ev k y (W a))
  rw [integral_add (h1.fun_add h2) (((int_cts hc).const_mul 2).mul_const _),
    integral_add h1 h2, integral_mul_const, integral_mul_const, integral_mul_const,
    integral_const_mul, v_mean hq hν, v_entropy hq hν, one_mul]
  rfl

lemma entropy_degree (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) (k : ℕ) :
    atDegree ν k (entropy (W a)) = (k : ℝ) * (theta ν a / ((q : ℝ) - 1)) := by
  induction k with
  | zero =>
    rw [atDegree_def, iid_zero]
    simp [ev_entropy, ev_W, ent]
  | succ k ih =>
    rw [ent_step hq hν, map_add, map_smul, smul_eq_mul, W_mean_degree hq hν, ih, Nat.cast_succ]
    ring

lemma logSquare_degree (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) (k : ℕ) :
    atDegree ν k (logSquare (W a)) = (k : ℝ) * stepSq ν a +
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (theta ν a / ((q : ℝ) - 1)) ^ 2 := by
  induction k with
  | zero =>
    rw [atDegree_def, iid_zero]
    simp [ev_logSquare, ev_W, logSq, ent]
  | succ k ih =>
    rw [square_step hq hν, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      W_mean_degree hq hν, entropy_degree hq hν, ih, Nat.add_sub_cancel, Nat.cast_succ]
    cases k with
    | zero => norm_num
    | succ k =>
      rw [Nat.add_sub_cancel, Nat.cast_succ]
      ring

private lemma scale_center (hq : 2 ≤ q) (ν : Law q) (t : ℝ) (a : Fin q) :
    rate q t * (theta ν a / ((q : ℝ) - 1)) = center ν t a := by
  have h := q_sub_pos hq
  rw [rate, center]
  field_simp

lemma W_entropy (hq : 2 ≤ q) (ht : 0 < t) (hν : Balanced ν) (a : Fin q) :
    avg ν (rate q t) (entropy (W a)) = center ν t a := by
  simp only [avg_def, entropy_degree hq hν]
  rw [integral_mul_const, (poisson_nat _).2, Real.coe_toNNReal _ (rate_pos hq ht).le,
    scale_center hq]

lemma W_logSquare (hq : 2 ≤ q) (ht : 0 < t) (hν : Balanced ν) (a : Fin q) :
    avg ν (rate q t) (logSquare (W a)) = rate q t * stepSq ν a + center ν t a ^ 2 := by
  simp only [avg_def, logSquare_degree hq hν]
  rw [integral_add ((poisson_nat _).1.mul_const _) ((poisson_second _).1.mul_const _),
    integral_mul_const, integral_mul_const, (poisson_nat _).2, (poisson_second _).2,
    Real.coe_toNNReal _ (rate_pos hq ht).le, ← mul_pow, scale_center hq]

lemma stepSq_le (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) :
    stepSq ν a ≤ 8 / ((q : ℝ) - 1) := by
  have hc : Continuous fun x => logSq (v a x) := logSq_cts.comp (v_cts a)
  have hi := (integrable_const (μ := (ν : Measure (Msg q))) (c q - 1)).add
    ((int_cts (coord_cts a)).const_mul (c q))
  calc
    _ ≤ ∫ x : Msg q, 4 * (c q - 1 + c q * x.1 a) ∂(ν : Measure (Msg q)) := by
      refine integral_mono (int_cts hc) (hi.const_mul _) fun x =>
        (logSq_le (v_nonneg hq a x) (v_le hq a x)).trans
          (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have h1 := (c_bounds hq).1
      have h2 := mul_nonneg (c_pos hq).le (x.2.1 a)
      rw [v, abs_le]
      constructor <;> linarith
    _ = _ := by
      rw [integral_const_mul, integral_add (integrable_const _)
        ((int_cts (coord_cts a)).const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul, mean_coord hν, c]
      have hd := q_sub_pos hq
      have hq0 : (0 : ℝ) < q := by positivity
      field_simp
      ring

/-- Unnormalized centered square under the likelihood tilt. -/
@[expose] noncomputable def centered (ν : Law q) (t : ℝ) (a : Fin q) : Test q :=
  logSquare (W a) - (2 * center ν t a) • entropy (W a) + center ν t a ^ 2 • W a

lemma ev_centered (hq : 2 ≤ q) (ν : Law q) (t : ℝ) (a : Fin q) (k : ℕ)
    (x : Fin k → Msg q) :
    ev k x (centered ν t a) = ev k x (W a) * (Real.log (ev k x (W a)) - center ν t a) ^ 2 := by
  simp only [centered, map_add, map_sub, map_smul, smul_eq_mul, ev_entropy,
    ev_logSquare, logSq_eq (W_nonneg hq a k x), ent]
  ring

lemma W_variance (hq : 2 ≤ q) (ht : 0 < t) (hν : Balanced ν) (a : Fin q) :
    avg ν (rate q t) (centered ν t a) ≤ 16 * t := by
  simp only [centered, map_add, map_sub, map_smul, smul_eq_mul, W_entropy hq ht hν,
    W_logSquare hq ht hν, W_mean hq hν]
  have h : rate q t * (8 / ((q : ℝ) - 1)) = 16 * t := by
    have hd := q_sub_pos hq
    rw [rate]
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left (stepSq_le hq hν a) (rate_pos hq ht).le]

end Papers.arxiv_2610_40510.ColorEntropy
