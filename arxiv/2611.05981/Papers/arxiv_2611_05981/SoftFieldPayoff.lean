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

public import Papers.arxiv_2611_05981.SoftFieldOverhead
import Mathlib.Tactic.Linarith

/-!
# Root flip probability normalized by the number of free variables
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {P : Params} {X : MarkedLaw} {b δ θ : ℝ} {n r : ℕ}

/-- Multiply the flip probability in planted coordinates by the inverse
field tilt, and divide by the number of free variables. -/
@[expose] def payoff (z : ℝ) (s : ℕ) := 1 / (2 * cosh z * s)

theorem payoff_eq (z : ℝ) (s : ℕ) : payoff z s = exp z * (q (-z) / s) := by
  rw [payoff, q_neg, one_sub_q, cosh_eq, two_mul z, exp_add, exp_neg]
  by_cases hs : s = 0
  · simp [hs]
  field_simp
  ring

theorem payoff_unit (z : ℝ) (s : ℕ) (hs : 0 < s) : payoff z s ∈ Set.Icc (0 : ℝ) 1 := by
  have hh := cosh_pos z
  have hz : 1 ≤ cosh z := by nlinarith only [cosh_sq z, sq_nonneg (sinh z), hh]
  have hn : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [payoff]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact one_le_mul_of_one_le_of_one_le (by linarith only [hz]) hn

/-- A pointwise tangent bound replaces the weighted Cauchy-Schwarz step. -/
theorem payoff_tangent {z T : ℝ} (hz : |z| ≤ T) (s : ℕ) (hs : 0 < s) (A : ℝ) :
    2 * A - s ≤ 2 * exp T * A ^ 2 * payoff z s := by
  have hc : cosh z ≤ exp T := by
    rw [cosh_eq]
    obtain ⟨h₁, h₂⟩ := abs_le.mp hz
    linarith only [exp_monotone h₂, exp_monotone (neg_le.mp h₁)]
  have hp := cosh_pos z
  have hv := (payoff_unit z s hs).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num)) (sq_nonneg A)) hv)
  rw [payoff]
  field_simp
  linarith only [sq_nonneg (A - s)]

/-- Expected normalized root flip in the marked recursion. -/
@[expose] def MarkedLaw.pay (X : MarkedLaw) :=
  ∑' i, X.law.mass i * payoff (X.law.value i) (X.size i)

theorem Measured.pay_sum (h : Measured P X) :
    Summable fun i ↦ X.law.mass i * payoff (X.law.value i) (X.size i) :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (h.valid.reg.nonneg i)
    (payoff_unit _ _ (h.pos i)).1) (fun i ↦ mul_le_of_le_one_right (h.valid.reg.nonneg i)
      (payoff_unit _ _ (h.pos i)).2) h.valid.reg.finite

theorem Measured.pay_lower (h : Measured P X) {A : ℝ} (ha : 0 < A)
    (hv : X.volume ≤ X.law.total * A) :
    X.law.total ≤ 2 * exp P.T * A * X.pay := by
  have hi (i : X.law.Sample) :
      2 * A * X.law.mass i - X.law.mass i * (X.size i : ℝ) ≤
      2 * exp P.T * A ^ 2 * (X.law.mass i * payoff (X.law.value i) (X.size i)) := by
    by_cases he : X.law.mass i = 0
    · simp [he]
    have hl := payoff_tangent (h.valid.window i he) _ (h.pos i) A
    linarith only [mul_le_mul_of_nonneg_left hl (h.valid.reg.nonneg i)]
  have he := ((h.valid.reg.finite.mul_left (2 * A)).sub h.finite).tsum_le_tsum hi
    (h.pay_sum.mul_left _)
  rw [(h.valid.reg.finite.mul_left _).tsum_sub h.finite, tsum_mul_left, tsum_mul_left] at he
  apply le_of_mul_le_mul_right _ ha
  unfold MarkedLaw.volume Law.total at hv
  unfold Law.total MarkedLaw.pay
  linarith only [he, hv]

/-- Value predicted by the finite-width recursion, with the scale removed. -/
@[expose] def Params.predicted (P : Params) (r : ℕ) (θ : ℝ) :=
  (P.output r θ).pay / P.S

theorem Ready.predicted_lower (h : Ready P δ b n) (ht : Tuned P b r θ) :
    exp (b - 2) / (20 * (1 + b) * exp P.T * P.factor b ^ (r + 1) * P.S) ≤
      P.predicted r θ := by
  have hb := h.positive
  have hp := P.S_pos
  have hk := zero_lt_one.trans_le (P.factor_ge hb.le)
  have hv := ht.output_measured.pay_lower (pow_pos hk _) (ht.output_volume h.width)
  have hm : exp (b - 2) / (10 * (1 + b)) ≤ (P.output r θ).law.total := by
    change _ ≤ (P.step ((P.marked r).law.scale θ)).total
    rw [P.marked_law]
    exact h.root_lower ht
  have he := (div_le_iff₀ (by positivity)).mp (hm.trans hv)
  rw [Params.predicted, div_le_div_iff₀ (by positivity) hp]
  exact (mul_le_mul_of_nonneg_right he hp.le).trans_eq (by ring)

/-- The finite-width analytic conclusion, before identifying the
distribution of the actual reveal transcript on a planted tree. -/
theorem Ready.prediction (h : Ready P δ b n) :
    ∃ (r : ℕ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 ∧
      (r : ℝ) ≤ (depthConstant + 1) / δ + n ∧
      exp (b - 2) / (20 * (1 + b) * exp P.T * P.factor b ^ (r + 1) * P.S) ≤
        P.predicted r θ := by
  obtain ⟨r, θ, ht, hr⟩ := h.tune
  exact ⟨r, θ, ht.coin, hr, h.predicted_lower ht⟩

end

end

end Papers.arxiv_2611_05981.SoftField
