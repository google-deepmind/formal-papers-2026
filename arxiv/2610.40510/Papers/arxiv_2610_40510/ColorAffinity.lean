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
# Square-root moments of one incoming message

If a message almost determines whether a color occurs, then replacing its
complement by the square root incurs a small error. Keep the leading term
exact in the estimate involving two different colors.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open MeasureTheory Finset BetheVariation
open scoped Finset Papers.arxiv_2610_40510

variable {q : ℕ} {ν : Law q} {a b : Fin q}

private noncomputable def u (a : Fin q) (x : Msg q) : ℝ := 1 - x.1 a

private lemma u_cts (a : Fin q) : Continuous (u a) := continuous_const.sub (coord_cts a)

private lemma u_nn (a : Fin q) (x : Msg q) : 0 ≤ u a x := sub_nonneg.mpr (coord_le x a)

private lemma u_le (a : Fin q) (x : Msg q) : u a x ≤ 1 := sub_le_self _ (x.2.1 a)

private lemma u_mean (hν : Balanced ν) (a : Fin q) :
    ∫ x, u a x ∂(ν : Measure (Msg q)) = 1 - 1 / (q : ℝ) := by
  unfold u
  rw [integral_sub (integrable_const _) (int_cts (coord_cts a)), integral_const,
    probReal_univ, one_smul, mean_coord hν]

private lemma pair_mean (hq : 2 ≤ q) (hν : Balanced ν) (hab : a ≠ b) :
    (∫ x, u a x * u b x ∂(ν : Measure (Msg q))) ≤
      1 - 2 / (q : ℝ) + z ν a / q := by
  have hq0 : (0 : ℝ) < q := by positivity
  have h (x : Msg q) : u a x * u b x = u a x - x.1 b + x.1 a * x.1 b := by
    unfold u; ring
  have hb := int_cts (μ := (ν : Measure (Msg q))) (coord_cts b)
  have ha := int_cts (μ := (ν : Measure (Msg q))) (u_cts a)
  simp_rw [h]
  rw [integral_add (ha.sub' hb) (int_cts (coord_mul_cts a b)), integral_sub ha hb,
    u_mean hν, mean_coord hν]
  have hr : (∫ x : Msg q, x.1 a * x.1 b ∂(ν : Measure (Msg q))) ≤ z ν a / q := by
    rw [le_div_iff₀ hq0, mul_comm]
    apply (row_off hν hab).trans
    rw [← z_sq hν]
    exact sq_le (z_nonneg _ _) (z_le hν a)
  exact (add_le_add_right hr _).trans_eq (by ring)

private lemma sqrt_error (a : Fin q) (x : Msg q) :
    √(u a x) ≤ u a x + x.1 a * √(u a x) := by
  have h := mul_le_of_le_one_right (u_nn a x) (Real.sqrt_le_one.mpr (u_le a x))
  unfold u at *
  linarith

private lemma sqrt_weighted (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q)
    {w : Msg q → ℝ} (hw : Continuous w) (hn : ∀ x, 0 ≤ w x) (hl : ∀ x, w x ≤ 1) :
    (∫ x, √(u a x) * w x ∂(ν : Measure (Msg q))) ≤
      (∫ x, u a x * w x ∂(ν : Measure (Msg q))) + z ν a / q := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hc : Continuous fun x => √(u a x) * w x := (u_cts a).sqrt.mul hw
  have hd : Continuous fun x => u a x * w x := (u_cts a).mul hw
  have he : Continuous fun x : Msg q => x.1 a * √(u a x) :=
    (coord_cts a).mul (u_cts a).sqrt
  have hi := int_cts (μ := (ν : Measure (Msg q))) hd
  have hj := int_cts (μ := (ν : Measure (Msg q))) he
  refine (integral_mono (int_cts hc) (hi.fun_add hj) (fun x => ?_)).trans ?_
  · refine (mul_le_mul_of_nonneg_right (sqrt_error a x) (hn x)).trans ?_
    rw [add_mul]
    exact add_le_add_right (mul_le_of_le_one_right
      (mul_nonneg (x.2.1 a) (Real.sqrt_nonneg _)) (hl x)) _
  rw [integral_add hi hj]
  apply add_le_add_right
  rw [le_div_iff₀ hq0, mul_comm]
  exact coord_sqrt_deficit hν a

private lemma sqrt_both (hq : 2 ≤ q) (hν : Balanced ν) (hab : a ≠ b) :
    (∫ x, √(u a x) * √(u b x) ∂(ν : Measure (Msg q))) ≤
      1 - 2 / (q : ℝ) + 2 * (z ν a + z ν b) / q := by
  have h1 := sqrt_weighted hq hν a (w := fun x => √(u b x)) (u_cts b).sqrt
    (fun _ => Real.sqrt_nonneg _)
    (fun x => Real.sqrt_le_one.mpr (u_le b x))
  have h2 := sqrt_weighted hq hν b (u_cts a) (u_nn a) (u_le a)
  simp_rw [mul_comm (√(u b _)) (u a _), mul_comm (u b _) (u a _)] at h2
  have h3 := pair_mean hq hν hab
  have h4 := div_nonneg (z_nonneg ν b) (Nat.cast_nonneg q)
  simp only [div_eq_mul_inv] at *
  linarith

private lemma sqrt_one (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) :
    (∫ x, √(u a x) ∂(ν : Measure (Msg q))) ≤
      1 - 1 / (q : ℝ) + z ν a / q := by
  simpa only [mul_one, u_mean hν] using
    sqrt_weighted hq hν a (w := fun _ => 1) continuous_const (fun _ => zero_le_one)
      (fun _ => le_rfl)

private lemma sqrt_mixed (hq : 2 ≤ q) (hν : Balanced ν) (hab : a ≠ b) :
    (∫ x, √(u a x) * u b x ∂(ν : Measure (Msg q))) ≤
      1 - 2 / (q : ℝ) + 2 * z ν a / q := by
  exact (sqrt_weighted hq hν a (u_cts b) (u_nn b) (u_le b)).trans
    ((add_le_add_left (pair_mean hq hν hab) _).trans_eq (by ring))

private lemma sqrt_v (hq : 2 ≤ q) (a : Fin q) (x : Msg q) :
    √(v a x) = √(c q) * √(u a x) := Real.sqrt_mul (c_pos hq).le _

private lemma sqrt_c_bounds (hq : 2 ≤ q) :
    1 ≤ √(c q) ∧ √(c q) ≤ 2 ∧ √(c q) * ((q : ℝ) - 1) ≤ q - 1 / 2 := by
  have h := Real.sq_sqrt (c_pos hq).le
  have hc := (c_bounds hq).1
  have hq2 := q_ge_two hq
  have he : c q * ((q : ℝ) - 1) = q := div_mul_cancel₀ _ (q_sub_pos hq).ne'
  refine ⟨Real.one_le_sqrt.mpr hc, by nlinarith [(c_bounds hq).2], ?_⟩
  have h1 : 2 * √(c q) ≤ c q + 1 := by nlinarith [sq_nonneg (√(c q) - 1)]
  linarith [mul_le_mul_of_nonneg_right h1 (q_sub_pos hq).le]

lemma sqrt_pair_bound (hq : 2 ≤ q) (hν : Balanced ν) (hab : a ≠ b) :
    (∫ x, √(v a x) * √(v b x) ∂(ν : Measure (Msg q))) ≤
      c q * (1 - 2 / (q : ℝ) + 2 * (z ν a + z ν b) / q) := by
  have h (x : Msg q) : √(v a x) * √(v b x) = c q * (√(u a x) * √(u b x)) := by
    rw [sqrt_v hq, sqrt_v hq, mul_mul_mul_comm, Real.mul_self_sqrt (c_pos hq).le]
  simp_rw [h, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (sqrt_both hq hν hab) (c_pos hq).le

lemma sqrt_v_bound (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) :
    (∫ x, √(v a x) ∂(ν : Measure (Msg q))) ≤
      (q - 1 / 2 + 2 * z ν a) / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by positivity
  simp_rw [sqrt_v hq, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (sqrt_one hq hν a) (Real.sqrt_nonneg _)).trans ?_
  rw [le_div_iff₀ hq0, mul_assoc, add_mul, sub_mul, one_mul, div_mul_cancel₀ _ hq0.ne',
    div_mul_cancel₀ _ hq0.ne', mul_add]
  exact add_le_add (sqrt_c_bounds hq).2.2
    (mul_le_mul_of_nonneg_right (sqrt_c_bounds hq).2.1 (z_nonneg _ _))

lemma sqrt_mixed_bound (hq : 2 ≤ q) (hν : Balanced ν) (hab : a ≠ b) :
    (∫ x, √(v a x) * v b x ∂(ν : Measure (Msg q))) ≤
      c q * ((q - 3 / 2 + 4 * z ν a) / (q : ℝ)) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have h (x : Msg q) : √(v a x) * v b x = c q * (√(c q) * (√(u a x) * u b x)) := by
    rw [sqrt_v hq, show v b x = c q * u b x by rfl]; ring
  simp_rw [h, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (c_pos hq).le
  refine (mul_le_mul_of_nonneg_left (sqrt_mixed hq hν hab) (Real.sqrt_nonneg _)).trans ?_
  rw [le_div_iff₀ hq0, mul_assoc, add_mul, sub_mul, one_mul, div_mul_cancel₀ _ hq0.ne',
    div_mul_cancel₀ _ hq0.ne', mul_add]
  have ⟨h1, h2, h3⟩ := sqrt_c_bounds hq
  linarith [mul_le_mul_of_nonneg_right h2 (z_nonneg ν a)]

end Papers.arxiv_2610_40510.ColorEntropy
