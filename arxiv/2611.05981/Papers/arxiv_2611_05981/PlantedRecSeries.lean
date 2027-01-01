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

public import Papers.arxiv_2611_05981.PlantedRecRestricted
public import Papers.arxiv_2611_05981.SoftFieldCompensator

/-!
# Variation of the unnormalized Poisson power series
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

/-- Total variation bound in the dual convention, using bounded Borel tests. -/
@[expose] def Close (ν ρ : Measure BitProb) (δ : ℝ) :=
  ∀ (φ : BitProb → ℝ), Measurable φ → ∀ C : ℝ, 0 ≤ C → (∀ q, |φ q| ≤ C) →
    |(∫ q, φ q ∂ν) - ∫ q, φ q ∂ρ| ≤ δ * C

variable {ν ρ : Measure BitProb} {δ U C : ℝ} {f : Score} {w : ℝ × ℝ}

theorem Close.mass (h : Close ν ρ δ) : |ν.real Set.univ - ρ.real Set.univ| ≤ δ := by
  simpa only [integral_const, smul_eq_mul, mul_one] using
    h (fun _ ↦ 1) measurable_const 1 zero_le_one (fun _ ↦ by simp)

theorem Close.loss (h : Close ν ρ δ) :
    |PlantedRec.loss ν - PlantedRec.loss ρ| ≤ 4 * δ := by
  rw [PlantedRec.loss, PlantedRec.loss, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa only [mul_one] using h (fun q ↦ 1 - (q : ℝ))
    (measurable_const.sub measurable_subtype_coe)
    1 zero_le_one (fun q ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr q.property.2)]
      exact sub_le_self _ q.property.1)

variable [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

theorem Close.power (h : Close ν ρ δ) (hd : 0 ≤ δ) (hν : ν.real Set.univ ≤ U)
    (hρ : ρ.real Set.univ ≤ U) (hf : Good f 1) (n : ℕ) (hw : Box w) :
    |(refOp ν)^[n] f w - (refOp ρ)^[n] f w| ≤ 4 * δ * (1 + 4 * U) ^ n := by
  have hu := measureReal_nonneg.trans hν
  induction n generalizing w with
  | zero => simp only [Function.iterate_zero_apply, sub_self, abs_zero]; positivity
  | succ n ih =>
    have ha := hf.ref_power ν n
    have hb := hf.ref_power ρ n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (abs_sub_le _ (refOp ν ((refOp ρ)^[n] f) w) _).trans ?_
    rw [ref_sub ha hb hw]
    have h₁ := ref_bound (ν := ν) (fun _ hx ↦ ih hx) hw
    have h₂ := h _ (move_at hb.meas w) _ (by positivity) (move_bound hb.bound hw)
    have hl : |refOp ν ((refOp ρ)^[n] f) w - refOp ρ ((refOp ρ)^[n] f) w| ≤
        4 * (δ * ((4 * ρ.real Set.univ) ^ n * 1)) := by
      rw [refOp, refOp, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul_of_nonneg_left h₂ (by norm_num)
    refine (add_le_add h₁ hl).trans ?_
    calc
      _ ≤ 4 * U * (4 * δ * (1 + 4 * U) ^ n) + 4 * (δ * ((1 + 4 * U) ^ n * 1)) := by
        have he : 4 * ρ.real Set.univ ≤ 1 + 4 * U := by linarith
        gcongr
      _ = _ := by ring

theorem exp_series (r : ℝ) : HasSum (fun n : ℕ ↦ r ^ n / n.factorial) (exp r) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp r

theorem exp_dom {a : ℕ → ℝ} {r c : ℝ} (h : ∀ n, |a n| ≤ r ^ n * c) :
    Summable (fun n ↦ a n / n.factorial) ∧
      |∑' n, a n / n.factorial| ≤ exp r * c := by
  have ht := (exp_series r).mul_right c
  have he (n : ℕ) : ‖a n / (n.factorial : ℝ)‖ ≤ r ^ n / n.factorial * c := by
    rw [norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n.factorial),
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h n) (by positivity)
  have hs := Summable.of_norm_bounded ht.summable he
  refine ⟨hs, ?_⟩
  rw [← norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum he ht.summable).trans_eq
    ht.tsum_eq)

theorem ref_summable (ν : Measure BitProb) [IsFiniteMeasure ν] (hf : Good f C) (hw : Box w) :
    Summable fun n : ℕ ↦ (refOp ν)^[n] f w / n.factorial :=
  (exp_dom (fun n ↦ (hf.ref_power ν n).bound w hw)).1

theorem ref_series_bound (hν : ν.real Set.univ ≤ U) (hf : Good f 1) (hw : Box w) :
    |series (refOp ν) f w| ≤ exp (4 * U) := by
  refine (exp_dom (fun n ↦ (hf.ref_power ν n).bound w hw)).2.trans ?_
  rw [mul_one]
  gcongr

theorem Close.series_bound (h : Close ν ρ δ) (hd : 0 ≤ δ)
    (hν : ν.real Set.univ ≤ U) (hρ : ρ.real Set.univ ≤ U) (hf : Good f 1) (hw : Box w) :
    |series (refOp ν) f w - series (refOp ρ) f w| ≤ exp (1 + 4 * U) * (4 * δ) := by
  rw [series, series, ← (ref_summable ν hf hw).tsum_sub (ref_summable ρ hf hw)]
  simp only [← sub_div]
  exact (exp_dom (fun n ↦ (h.power hd hν hρ hf n hw).trans_eq (mul_comm _ _))).2

end

end

end Papers.arxiv_2611_05981.PlantedRec
