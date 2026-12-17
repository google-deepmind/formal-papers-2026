module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorPoisson
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A comparison of Poisson averages

For a convex function vanishing at zero, the positive integer values form
a terminal segment. Decreasing the Poisson mean decreases the ratio of the
new weights to the old ones along this segment. In particular a nonpositive
Poisson average stays nonpositive.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open MeasureTheory ProbabilityTheory Real Set

private lemma positive_tail {f : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) f) (h0 : f 0 = 0)
    {k n : ℕ} (hk : 0 < f k) (hkn : k ≤ n) : 0 ≤ f n := by
  have hn : 0 < (n : ℝ) := by
    have hk0 : k ≠ 0 := fun h => by subst k; simp [h0] at hk
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) hkn)
  have h1 : 0 ≤ (k : ℝ) / n := by positivity
  have h2 : 0 ≤ 1 - (k : ℝ) / n := sub_nonneg.mpr ((div_le_one hn).mpr (Nat.cast_le.mpr hkn))
  have h := hc.2 (mem_Ici.mpr hn.le) (mem_Ici.mpr le_rfl) h1 h2 (by ring)
  rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hn.ne',
    smul_eq_mul, smul_eq_mul, h0, mul_zero, add_zero] at h
  exact nonneg_of_mul_nonneg_right (hk.le.trans h)
    (div_pos (Nat.cast_pos.mpr (by by_contra! hk0; simp [Nat.eq_zero_of_le_zero hk0, h0] at hk)) hn)

private lemma poisson_reweight {r s : ℝ} (hs : 0 < s) (n : ℕ) :
    (exp (-r) * r ^ n / n.factorial) =
      (exp (s - r) * (r / s) ^ n) * (exp (-s) * s ^ n / n.factorial) := by
  rw [div_pow, show exp (-r) = exp (s - r) * exp (-s) by rw [← exp_add]; ring_nf]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

lemma poisson_compare {f : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) f) (h0 : f 0 = 0)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hi : ∀ u : ℝ, Integrable (fun k : ℕ => f k) (poissonMeasure u.toNNReal))
    (h : (∫ k : ℕ, f k ∂poissonMeasure s.toNNReal) ≤ 0) :
    (∫ k : ℕ, f k ∂poissonMeasure r.toNNReal) ≤ 0 := by
  classical
  by_cases hp : ∃ k : ℕ, 0 < f k
  · let k := Nat.find hp
    have hk : 0 < f k := Nat.find_spec hp
    have hs : 0 < s := hr.trans_lt hrs
    let w (n : ℕ) := exp (s - r) * (r / s) ^ n
    have hw : Antitone w := fun m n hmn => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (div_nonneg hr hs.le) ((div_le_one hs).mpr hrs.le) hmn)
      (exp_pos _).le
    have h1 : w k * (∫ n : ℕ, f n ∂poissonMeasure s.toNNReal) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by unfold w; positivity) h
    refine le_trans (hasSum_le (fun n => ?_) (hasSum_integral_poissonMeasure (hi r))
      ((hasSum_integral_poissonMeasure (hi s)).mul_left (w k))) h1
    simp only [smul_eq_mul, Real.coe_toNNReal r hr, Real.coe_toNNReal s hs.le]
    rw [poisson_reweight hs, mul_assoc]
    have hn : 0 ≤ exp (-s) * s ^ n / n.factorial := by positivity
    rcases le_total k n with hkn | hnk
    · exact mul_le_mul_of_nonneg_right (hw hkn) (mul_nonneg hn (positive_tail hc h0 hk hkn))
    rcases hnk.eq_or_lt with hnk | hnk
    · subst n; exact le_rfl
    have hf : f n ≤ 0 := le_of_not_gt (fun h => hnk.not_ge (Nat.find_min' hp h))
    exact mul_le_mul_of_nonpos_right (hw hnk.le) (mul_nonpos_of_nonneg_of_nonpos hn hf)
  push Not at hp
  exact integral_nonpos hp

end Papers.arxiv_2610_40510.ColorEntropy
