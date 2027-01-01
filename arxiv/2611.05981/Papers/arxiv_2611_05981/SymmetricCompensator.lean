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

public import Papers.arxiv_2611_05981.SymmetricUpdate

/-!
# Adding arbitrary positive intensity at zero displacement
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {μ : Measure ℝ} {c d : ℝ}

/-- A null jump with intensity `c`. -/
@[expose] def pad (c : ℝ) := scale c (Measure.dirac (0 : ℝ))

instance finite_pad (c : ℝ) : IsFiniteMeasure (pad c) := by
  unfold pad
  infer_instance

theorem pad_integral (hc : 0 ≤ c) (f : ℝ → ℝ) : (∫ x, f x ∂pad c) = c * f 0 := by
  rw [pad, integral_scale hc, integral_dirac]

theorem pad_add (hc : 0 ≤ c) (hd : 0 ≤ d) : pad c + pad d = pad (c + d) := by
  simp only [pad, scale, ENNReal.ofReal_add hc hd, add_smul]

theorem power_null (c : ℝ) (n : ℕ) :
    (power (pad c) n).map (fun _ ↦ (0 : ℝ)) = power (pad c) n := by
  induction n with
  | zero => rw [power, Measure.map_dirac]
  | succ n ih =>
    have he : (pad c).map (fun _ ↦ (0 : ℝ)) = pad c := by
      rw [pad, scale, Measure.map_smul _ measurable_const.aemeasurable, Measure.map_dirac]
    rw [power]
    refine (Measure.map_conv_addMonoidHom (μ := pad c) (ν := power (pad c) n)
      (0 : ℝ →+ ℝ) measurable_const).trans ?_
    exact congrArg₂ Measure.conv he ih

theorem series_null (hc : 0 ≤ c) : series (pad c) = pad (exp c) := by
  have he : (series (pad c)).map (fun _ ↦ (0 : ℝ)) = series (pad c) := by
    rw [series, Measure.map_sum measurable_const.aemeasurable]
    congr 1
    funext i
    rw [coeff, Measure.map_smul _ measurable_const.aemeasurable, power_null]
  have hs : mass (series (pad c)) = exp c := by
    rw [mass_series, mass, pad_integral hc, mul_one]
  have ht : series (pad c) Set.univ = ENNReal.ofReal (exp c) := by
    rw [← hs, mass, integral_const, smul_eq_mul, mul_one, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [Measure.map_const, ht] at he
  exact he.symm

theorem series_pad (μ : Measure ℝ) [IsFiniteMeasure μ] (hc : 0 ≤ c) :
    series (μ + pad c) = scale (exp c) (series μ) := by
  rw [series_add, series_null hc, Measure.conv_comm, pad, scale, Measure.conv_smul_left,
    Measure.dirac_zero_conv]
  rfl

end

end

end Papers.arxiv_2611_05981.Symmetric
