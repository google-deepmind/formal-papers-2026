module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.EntropySeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The edge entropy per unit overlap

The coloring edge cost splits over coordinates by writing `g(x) = x f(x)`.
The series for `f` is valid on the entire closed unit interval. Its first term
gives both a lower bound on the slope of a supporting line and a quantitative
remainder in the product inequality.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Filter Topology Set Finset

/-- The entropy after removal of its linear term. -/
@[expose] noncomputable def g (x : ℝ) : ℝ := (1 - x) * Real.log (1 - x) + x

/-- Entropy cost per unit overlap, continuously extended at zero. -/
@[expose] noncomputable def f (x : ℝ) : ℝ := g x / x

lemma mul_f (x : ℝ) : x * f x = g x := by
  by_cases h : x = 0
  · simp [h, g]
  exact mul_div_cancel₀ _ h

private noncomputable def term (x : ℝ) (n : ℕ) : ℝ :=
  x ^ (n + 1) / (((n : ℝ) + 1) * (n + 2))

private lemma term_one : HasSum (term 1) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by unfold term; positivity)]
  have h (n : ℕ) : term 1 n = 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
    rw [term, one_pow, Nat.cast_add, Nat.cast_one]; field_simp; ring
  simp_rw [h, sum_range_sub' (fun n => 1 / ((n : ℝ) + 1))]
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht

private lemma f_sum {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : HasSum (term x) (f x) := by
  rcases hx with ⟨hx0, hx1⟩
  rcases hx0.eq_or_lt with h | h
  · subst x
    rw [show term 0 = fun _ => 0 from funext fun n => by simp [term], show f 0 = 0 by simp [f]]
    exact hasSum_zero
  rcases hx1.eq_or_lt with h1 | h1
  · subst x; simpa [g, f] using term_one
  have hs := shiftedEntropy_hasSum (show |x| < 1 by rwa [abs_of_pos h])
  refine (hs.div_const x).congr_fun fun n => ?_
  rw [term, pow_succ x (n + 1)]
  field_simp

lemma f_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ f x ∧ f x ≤ x := by
  have hx0 := hx.1
  refine ⟨(f_sum hx).nonneg (fun n => by unfold term; positivity), ?_⟩
  have h := term_one.mul_left x
  rw [mul_one] at h
  refine hasSum_le (fun n => ?_) (f_sum hx) h
  rw [term, term, one_pow, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (pow_le_of_le_one hx.1 hx.2 (by omega)) (by positivity)

lemma cont_f : ContinuousOn f (Icc 0 1) := by
  intro x hx
  by_cases h : x = 0
  · subst x
    have hf : f 0 = 0 := by simp [f]
    rw [ContinuousWithinAt, hf]
    refine squeeze_zero' ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with y hy using (f_bounds hy).1
    · filter_upwards [self_mem_nhdsWithin] with y hy using (f_bounds hy).2
  have hg : Continuous g :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).add continuous_id
  exact (hg.continuousAt.div continuousAt_id h).continuousWithinAt

lemma f_mono {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (h : x ≤ y) :
    f x ≤ f y := by
  refine hasSum_le (fun n => ?_) (f_sum hx) (f_sum hy)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 h _) (by positivity)

lemma f_prod {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    f x + f y - 1 + (1 - x) * (1 - y) / 2 ≤ f (x * y) := by
  have hxy : x * y ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
  have h := (((f_sum hxy).sub (f_sum hx)).sub (f_sum hy)).add term_one
  have hnn (n) : 0 ≤ term (x * y) n - term x n - term y n + term 1 n := by
    rw [term, term, term, term, one_pow, mul_pow, ← sub_div, ← sub_div, ← add_div]
    apply div_nonneg _ (by positivity)
    have h1 := pow_le_one₀ hx.1 hx.2 (n := n + 1)
    have h2 := pow_le_one₀ hy.1 hy.2 (n := n + 1)
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have h0 := h.summable.le_tsum 0 (fun n _ => hnn n)
  rw [h.tsum_eq] at h0
  norm_num [term] at h0
  linarith

private lemma pow_support {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (n : ℕ) :
    b ^ (n + 1) + ((n : ℝ) + 1) * b ^ n * (x - b) ≤ x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ (x - b) * (x ^ (n + 1) - b ^ (n + 1)) := by
      rcases le_total b x with h | h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hb h _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
    rw [Nat.cast_succ, pow_succ b (n + 1), pow_succ x (n + 1)]
    simp only [pow_succ] at ih h ⊢
    linarith only [mul_le_mul_of_nonneg_left ih hb, h]

/-- A supporting slope at `b` can be taken at least `1/2`, uniformly down to zero. -/
lemma f_support {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) :
    ∃ s : ℝ, 1 / 2 ≤ s ∧ ∀ x ∈ Icc (0 : ℝ) 1, f b + s * (x - b) ≤ f x := by
  have hb0 := hb.1
  let u (n : ℕ) := b ^ n / ((n : ℝ) + 2)
  have hnn (n) : 0 ≤ u n := by unfold u; positivity
  have hu : Summable u := Summable.of_nonneg_of_le hnn
    (fun n => div_le_self (pow_nonneg hb0 _) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (summable_geometric_of_lt_one hb0 hb.2)
  refine ⟨∑' n, u n, by simpa [u] using hu.le_tsum 0 (fun n _ => hnn n), fun x hx => ?_⟩
  refine hasSum_le (fun n => ?_) ((f_sum (Ico_subset_Icc_self hb)).add
    (hu.hasSum.mul_right (x - b))) (f_sum hx)
  unfold term u
  field_simp
  linarith only [pow_support hx.1 hb0 n]

end Papers.arxiv_2610_40510.ColorEntropy
