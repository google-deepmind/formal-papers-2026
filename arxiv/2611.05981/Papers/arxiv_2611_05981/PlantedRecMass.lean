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

public import Papers.arxiv_2611_05981.PlantedRecEigen
public import Papers.arxiv_2611_05981.PlantedRecSymmetry
public import Papers.arxiv_2611_05981.SquareProduct
public import Papers.arxiv_2611_05981.SymmetricField

/-!
# The scalar envelope for the weighted mass
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open _root_.Papers.arxiv_2611_05981.Symmetric

/-- One-clause contribution to the weighted mass exponent. -/
@[expose] def gain (p : BitProb) := sqrt (1 - (p : ℝ)) - (1 - (p : ℝ))

theorem gain_cont : Continuous gain := by unfold gain; fun_prop

theorem gain_abs (p : BitProb) : |gain p| ≤ 1 := by
  have hc := comp_abs p
  have h₀ := sub_nonneg.mpr p.property.2
  have h₁ := sub_le_self (1 : ℝ) p.property.1
  have hs := sqrt_le_sqrt h₁
  rw [sqrt_one] at hs
  exact abs_le.mpr ⟨by unfold gain; linarith [sqrt_nonneg (1 - (p : ℝ))],
    by unfold gain; linarith⟩

theorem gain_product (p q : BitProb) :
    gain (times p q) ≤ (p : ℝ) * gain q + gain p * (q : ℝ) := by
  let R : Square.Form := ⟨1, 0, 1, 1, zero_le_one, le_rfl, zero_le_one, zero_le_one⟩
  have hr : R.Decreasing := ⟨zero_le_one, le_rfl⟩
  have ht (x : BitProb) : R.test x = gain x := by
    simp [R, Square.Form.test, Square.Form.value, Square.Form.line, Square.Form.geom, gain]
  rw [← ht, ← ht, ← ht, add_comm, mul_comm _ (q : ℝ)]
  exact hr.product p.property q.property

theorem probe_bias {w : ℝ × ℝ} (hw : Box w) :
    probe bias w = sqrt w.1 * sqrt w.2 := by
  by_cases he : w.1 + w.2 = 0
  · have h₀ : w.1 = 0 := by linarith only [hw.1.1, hw.2.1, he]
    rw [probe, he, h₀, sqrt_zero, zero_mul, zero_div, zero_mul]
  have hp := lt_of_le_of_ne (add_nonneg hw.1.1 hw.2.1) (Ne.symm he)
  have hq : 1 - w.2 / (w.1 + w.2) = w.1 / (w.1 + w.2) := by field_simp; ring
  rw [probe, bias, clamp_mem (hw.right hp), hq, sqrt_div hw.2.1, sqrt_div hw.1.1]
  have hs := sqrt_pos.mpr hp
  field_simp
  rw [sq_sqrt hp.le]
  ring

theorem gain_eigen : Eigen bias gain := by
  intro w hw q
  have hl := probe_bias (hw.drop_mem false q)
  have hr := probe_bias (hw.drop_mem true q)
  change (probe bias (drop false w q) + probe bias (drop true w q)) / 2 = _
  rw [hl, hr, probe_bias hw, gain]
  simp only [drop, Bool.false_eq_true, ↓reduceIte]
  rw [sqrt_mul (sub_nonneg.mpr q.property.2), sqrt_mul (sub_nonneg.mpr q.property.2)]
  ring

theorem gain_input (μ : ProbabilityMeasure BitProb) :
    4 * mean (sym μ) gain =
      mean (sym μ) (fun p ↦ 2 * (sqrt p + sqrt (1 - p) - 1)) := by
  let g (p : BitProb) := 2 * (sqrt p + sqrt (1 - p) - 1)
  have he (p : BitProb) : gain (literal true p) + gain (literal false p) = 1 / 2 * g p := by
    simp only [gain, literal, TreeUpdate.signed, ↓reduceIte, Bool.false_eq_true,
      sub_sub_cancel, g]
    ring
  have hf (p : BitProb) : g (literal true p) + g (literal false p) = 2 * g p := by
    simp only [g, literal, TreeUpdate.signed, ↓reduceIte, Bool.false_eq_true, sub_sub_cancel]
    ring
  have hg : Continuous g := by unfold g; fun_prop
  have hb (q : BitProb) : |g q| ≤ 4 := by
    have h := abs_add_le (gain (literal true q)) (gain (literal false q))
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
    linarith only [h, gain_abs (literal true q), gain_abs (literal false q)]
  change _ = mean (sym μ) g
  rw [sym_identity μ gain_cont.measurable gain_abs he,
    sym_identity μ hg.measurable hb hf, mean_scale μ (1 / 2) g, mean_scale μ 2 g]
  ring

theorem bias_abs (p : BitProb) : |bias p| ≤ 1 :=
  (abs_of_nonneg (bias_nonneg p)).le.trans (bias_bound p)

theorem weighted_bound (μ : ProbabilityMeasure BitProb) (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    d * L * direct μ d L bias ≤ beta d L * exp (h (field (d * L) (sym μ))) := by
  rw [field_h (by positivity), ← gain_input]
  exact gain_eigen.bound μ d hL gain_cont.measurable gain_abs
    (by simp [gain]) gain_product bias_cont.measurable bias_abs (by rw [probe_bias unit_box]; simp)

end

end

end Papers.arxiv_2611_05981.PlantedRec
