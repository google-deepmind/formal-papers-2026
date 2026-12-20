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

public import Papers.arxiv_2611_05981.SymmetricAtoms

/-!
# The convolution exponential agrees with ordered Poisson histories
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {L : Law} {f : ℝ → ℝ}

theorem atoms_coeff (hl : Regular L) (hf : Measurable f) (hp : Probe f)
    (n : ℕ) (t : ℝ) :
    (∫ z, f (t + z) ∂coeff (intensity (atoms L)) n) =
      SoftField.coeff L.intensity L.jump f n t := by
  have := (atoms_admissible hl).finite_intensity
  induction n generalizing t with
  | zero => rw [coeff_zero, integral_dirac, add_zero, SoftField.coeff_zero]
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)
    rw [SoftField.coeff_succ hp hl.p_nonneg hl.p_finite, applyShifts]
    have hs : (n : ℝ) + 1 = (↑(n + 1) : ℝ≥0∞).toReal := by
      rw [ENNReal.toReal_natCast, Nat.cast_succ]
    conv_lhs =>
      rw [hs, ← smul_eq_mul, ← integral_smul_measure, coeff_succ,
        integral_conv (shift_integrable hf hp t)]
    have hg := integral_conv_shift (μ := intensity (atoms L))
      (ν := coeff (intensity (atoms L)) n) hf hp t
    rw [atoms_jump hl hg.1 hg.2]
    simp only [← add_assoc, ih]

theorem atoms_compound (hl : Regular L) (hf : Measurable f) (hp : Probe f) (t : ℝ) :
    (∫ z, f (t + z) ∂compound (intensity (atoms L))) =
      applyShifts (weight L.intensity) (shift L.jump) f t := by
  have := (atoms_admissible hl).finite_intensity
  rw [compound, integral_scale (exp_pos _).le, series,
    integral_sum_measure (shift_integrable (μ := series (intensity (atoms L))) hf hp t),
    atoms_rate hl]
  simp only [atoms_coeff hl hf hp]
  rw [(coeff_series hp hl.p_nonneg hl.p_finite L.jump t).tsum_eq, ← mul_assoc, ← exp_add,
    neg_add_cancel, exp_zero, one_mul]

theorem history_integral (hl : Regular L) (hf : Measurable f) (hp : Probe f) :
    (∫ z, f z ∂compound (intensity (atoms L))) =
      ∑' i, weight L.intensity i * f (shift L.jump i) := by
  simpa only [applyShifts, zero_add] using atoms_compound hl hf hp 0

theorem kernel_integral (hl : Regular L) (hf : Measurable f) (hp : Probe f) :
    (∫ z, f z ∂kernel (atoms L)) =
      ∑' i, weight L.intensity i * ∑' j, weight L.intensity j *
        f (shift L.jump i - shift L.jump j) := by
  have := (atoms_admissible hl).finite_intensity
  let m := compound (intensity (atoms L))
  let g (x : ℝ) := ∫ y, f (x + y) ∂mirror m
  have hg : Measurable g :=
    (hf.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hg' : Probe g := by
    obtain ⟨C, hC⟩ := hp.bound
    refine ⟨fun _ ↦ integral_nonneg fun _ ↦ hp.nonneg _, ⟨mass (mirror m) * C, fun x ↦ ?_⟩⟩
    have he : mass (mirror m) * C = ∫ _y, C ∂mirror m := by simp [mass]
    rw [he]
    exact integral_mono (shift_integrable hf hp x) (integrable_const _) fun _ ↦ hC _
  rw [kernel, integral_conv (bounded_integrable hf hp)]
  refine (history_integral hl hg hg').trans ?_
  refine tsum_congr fun i ↦ congrArg (weight L.intensity i * ·) ?_
  unfold g
  rw [mirror_integral _ (f := fun y ↦ f (shift L.jump i + y))
    (hf.comp (measurable_const.add measurable_id))]
  obtain ⟨C, hC⟩ := hp.bound
  exact history_integral hl (f := fun y ↦ f (shift L.jump i - y))
    (hf.comp (measurable_const.sub measurable_id)) ⟨fun _ ↦ hp.nonneg _, ⟨C, fun _ ↦ hC _⟩⟩

end

end

end Papers.arxiv_2611_05981.Symmetric
