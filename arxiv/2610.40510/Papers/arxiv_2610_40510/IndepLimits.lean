module

/-
Formalization of Lemma 4.28 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.IndepMomentBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limiting first and second moments

The lower bound for the first moment and upper bound for the second have
matching exponential rates. Nonnegative variance gives the reverse bounds.
Both logarithmic errors vanish upon division by the graph order.
-/

public section
namespace Papers.arxiv_2610_40510.IndepMoment

open Filter Real ColorEntropy
open scoped Topology

variable {d n k : ℕ} {α : ℝ}

lemma floor_fraction (d : ℕ) (hα : 0 < α) :
    Tendsto (fun n : ℕ => (Nat.floor (α * (n : ℝ)) : ℝ) / n) (admissibleFilter d) (𝓝 α) := by
  have h0 : Tendsto (fun n : ℕ => α - 1 / (n : ℝ)) atTop (𝓝 α) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := α)).sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h0.mono_left inf_le_left)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.mem_inf_of_left (eventually_ge_atTop 1)] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hlt := Nat.lt_floor_add_one (α * (n : ℝ))
    rw [show α - 1 / (n : ℝ) = (α * n - 1) / n by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · filter_upwards [Filter.mem_inf_of_left (eventually_ge_atTop 1)] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    rw [div_le_iff₀ hn0]
    exact Nat.floor_le (mul_nonneg hα.le hn0.le)

private lemma error_log (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => log (((m * n : ℕ) : ℝ) + 1) / n) (admissibleFilter d) (𝓝 0) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hx : Tendsto (fun n : ℕ => ((m * n : ℕ) : ℝ) + 1) (admissibleFilter d) atTop := by
    refine (tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_
      tendsto_natCast_atTop_atTop).mono_left inf_le_left
    exact fun n => le_trans (Nat.cast_le.mpr (show n ≤ m * n by nlinarith))
      (le_add_of_nonneg_right zero_le_one)
  have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 / m) (-(1 / m)) 1
    (by positivity)).comp hx
  have he (n : ℕ) : 1 / (m : ℝ) * (((m * n : ℕ) : ℝ) + 1) + -(1 / m) = (n : ℝ) := by
    rw [Nat.cast_mul]; field_simp; ring
  simpa only [Function.comp_def, he, pow_one] using h

private lemma first_error_limit (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => firstError d n / n) (admissibleFilter d) (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) (admissibleFilter d) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  simpa only [firstError, mul_div_assoc, add_div, add_zero, mul_zero] using
    ((error_log d hd).add h0).const_mul 9

private lemma second_error_limit (d : ℕ) :
    Tendsto (fun n : ℕ => secondError d n / n) (admissibleFilter d) (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => 16 * log d / n) (admissibleFilter d) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  have h1 := error_log d (m := 1) le_rfl
  simpa only [secondError, one_mul, add_div, mul_div_assoc, mul_zero, zero_add] using
    h0.add (h1.const_mul (45 + 8 * log d))

private lemma normalized (h : AdmissibleN d n) (hx : Suitable d ((k : ℝ) / n)) :
    let R := rate d ((k : ℝ) / n)
    let z := first d n k
    let w := second d n k
    0 < z ∧ R - firstError d n / n ≤ log z / n ∧
      log z / n ≤ R + secondError d n / n / 2 ∧
      0 ≤ log (w / z ^ 2) / n ∧ log (w / z ^ 2) / n ≤
        secondError d n / n + 2 * (firstError d n / n) := by
  intro R z w
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := h.2.1; omega)
  have hk : 2 * k ≤ n := by
    have hh := hx.half
    rw [div_lt_iff₀ hn] at hh
    exact_mod_cast (show 2 * (k : ℝ) ≤ n by linarith)
  have hp : 0 < z ∧ n * R - firstError d n ≤ log z := first_lower h hk
  have hs : z ^ 2 ≤ w := first_sq_le h k
  have hz := hp.1
  have hw := (pow_pos hz 2).trans_le hs
  have h2 : log w ≤ n * (2 * R) + secondError d n :=
    (log_le_iff_le_exp hw).mpr (second_upper h hx)
  have h3 := log_le_log (pow_pos hz 2) hs
  rw [log_pow, Nat.cast_ofNat] at h3
  rw [log_div hw.ne' (pow_pos hz 2).ne', log_pow, Nat.cast_ofNat]
  refine ⟨hz, ?_, ?_, div_nonneg (sub_nonneg.mpr h3) hn.le, ?_⟩
  · field_simp
    linarith [hp.2]
  · field_simp
    linarith
  field_simp
  linarith [hp.2]

lemma rate_cts (d : ℕ) : Continuous (rate d) := by
  have hc : Continuous ent := Real.continuous_mul_log
  unfold rate
  fun_prop

lemma moment_limits (hd : 1 ≤ d) (hα : 0 < α)
    (hs : ∀ x : ℝ, 0 < x → x ≤ α → Suitable d x) :
    let K (n : ℕ) := Nat.floor (α * (n : ℝ))
    (∀ᶠ n in admissibleFilter d, 0 < first d n (K n)) ∧
      Tendsto (fun n => log (first d n (K n)) / n) (admissibleFilter d) (𝓝 (rate d α)) ∧
      Tendsto (fun n => log (second d n (K n) / first d n (K n) ^ 2) / n)
        (admissibleFilter d) (𝓝 0) := by
  intro K
  have hf := floor_fraction d hα
  have hev : ∀ᶠ n in admissibleFilter d, AdmissibleN d n ∧
      Suitable d ((K n : ℝ) / n) := by
    have ha : ∀ᶠ n in admissibleFilter d, AdmissibleN d n := mem_inf_of_right (by simp)
    filter_upwards [ha, hf.eventually (lt_mem_nhds hα)] with n hn hn'
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := hn.2.1; omega)
    exact ⟨hn, hs _ hn' ((div_le_iff₀ hn0).mpr (Nat.floor_le (mul_nonneg hα.le hn0.le)))⟩
  have hr := ((rate_cts d).tendsto α).comp hf
  have ha := first_error_limit hd
  have hb := second_error_limit d
  refine ⟨hev.mono fun n hn => (normalized hn.1 hn.2).1, ?_, ?_⟩
  · have h1 := hr.sub ha
    have h2 := hr.add (hb.div_const 2)
    rw [sub_zero] at h1
    rw [zero_div, add_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
      (hev.mono fun n hn => (normalized hn.1 hn.2).2.1)
      (hev.mono fun n hn => (normalized hn.1 hn.2).2.2.1)
  · have h2 := hb.add (ha.const_mul 2)
    rw [mul_zero, add_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (hev.mono fun n hn => (normalized hn.1 hn.2).2.2.2.1)
      (hev.mono fun n hn => (normalized hn.1 hn.2).2.2.2.2)

end Papers.arxiv_2610_40510.IndepMoment
