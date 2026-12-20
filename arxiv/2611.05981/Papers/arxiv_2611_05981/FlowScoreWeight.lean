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

public import Papers.arxiv_2611_05981.TreeFlowSample

/-!
# The weighted symmetrized joint law of the field and free size
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Finset TreeFlow SoftField

variable {P : Params} {X : MarkedLaw} {A : Type} {p : A → ℝ} {v : A → Message}
  {f : Mark → ℝ}

/-- The score averaged over the sign of the planted variable, multiplied by
the marginal weight f(q) = 1 / cosh(z). The free size is unchanged by reflection. -/
@[expose] def symScore (f : Mark → ℝ) (z : Mark) :=
  (f z + f (flip z)) / (2 * cosh z.1)

theorem symScore_eq (f : Mark → ℝ) (z : Mark) :
    symScore f z =
      (2 * √(q z.1) * √(1 - q z.1)) * ((f z + f (flip z)) / 2) := by
  have hh := cosh_weight z.1
  rw [symScore, div_eq_iff (by have := cosh_pos z.1; positivity)]
  linear_combination -(f z + f (flip z)) * hh

theorem symScore_nonneg (hf : ∀ z, 0 ≤ f z) (z : Mark) : 0 ≤ symScore f z :=
  div_nonneg (add_nonneg (hf z) (hf _)) (mul_nonneg (by norm_num) (cosh_pos _).le)

theorem symScore_probe (hf : Probe f) : Probe (symScore f) := by
  obtain ⟨C, hc⟩ := hf.bound
  refine ⟨symScore_nonneg hf.nonneg, C, fun z ↦ ?_⟩
  have hC := (hf.nonneg z).trans (hc z)
  have hh := cosh_pos z.1
  have hh1 : 1 ≤ cosh z.1 := by nlinarith only [cosh_sq z.1, sq_nonneg (sinh z.1), hh]
  rw [symScore, div_le_iff₀ (by positivity)]
  linarith only [hc z, hc (flip z), mul_le_mul_of_nonneg_left hh1 hC]

/-- Pairing opposite marks removes the oriented likelihood factor. -/
theorem symScore_pair (f : Mark → ℝ) (z : Mark) :
    exp z.1 * symScore f z + exp (-z.1) * symScore f (flip z) = f z + f (flip z) := by
  have he : flip (flip z) = z := by simp [TreeFlow.flip]
  have hs : symScore f (flip z) = symScore f z := by
    rw [symScore, he, show (flip z).1 = -z.1 from rfl, cosh_neg, add_comm, symScore]
  rw [hs, ← add_mul, symScore, cosh_eq]
  have hn := exp_pos z.1
  have hp := exp_pos (-z.1)
  field_simp

theorem bias_probe (hf : Probe f) :
    Probe (fun z : Mark ↦ exp z.1 * symScore f z) := by
  obtain ⟨C, hc⟩ := hf.bound
  have hp (z : Mark) := symScore_nonneg hf.nonneg z
  refine ⟨fun z ↦ mul_nonneg (exp_pos _).le (hp _), 2 * C, fun z ↦ ?_⟩
  linarith only [symScore_pair f z, hc z, hc (flip z),
    mul_nonneg (exp_pos (-z.1)).le (hp (flip z))]

/-- Reflection preserves both the size mark and the weight of its history. -/
@[expose] def symmetricMarks (X : MarkedLaw) : Prop :=
  ∃ e : X.law.Sample ≃ X.law.Sample, (∀ i, X.law.mass (e i) = X.law.mass i) ∧
    ∀ i, point X (e i) = flip (point X i)

theorem symmetric_of_measured (h : Measured P X) : symmetricMarks X := by
  obtain ⟨e, hm, hv, hs⟩ := h.mirror
  exact ⟨e, hm, fun i ↦ Prod.ext (hv i) (hs i)⟩

theorem remove_bias (h : Regular X.law) (hs : symmetricMarks X) (hf : Probe f) :
    freeValue X (symScore f) = ∑' i, X.law.mass i * f (point X i) := by
  obtain ⟨e, hm, hv⟩ := hs
  let g (z : Mark) := exp z.1 * symScore f z
  have double (u : Mark → ℝ) (hu : Probe u) :
      2 * (∑' i, X.law.mass i * u (point X i)) =
        ∑' i, X.law.mass i * (u (point X i) + u (flip (point X i))) := by
    have hi := hu.weighted_sum h.nonneg h.finite (point X)
    rw [two_mul]
    conv_lhs =>
      rhs
      rw [← e.tsum_eq (fun i ↦ X.law.mass i * u (point X i))]
    have hj : Summable fun i ↦ X.law.mass (e i) * u (point X (e i)) := e.summable_iff.mpr hi
    rw [← hi.tsum_add hj]
    simp only [hm, hv, mul_add]
  have hd := (double g (bias_probe hf)).trans (Eq.trans
    (tsum_congr fun i ↦ congrArg (X.law.mass i * ·) (symScore_pair f (point X i)))
    (double f hf).symm)
  have he := (mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp hd
  simpa only [g, point, mul_assoc, freeValue] using he

/-- All bounded nonnegative statistics of the symmetrized free marks. -/
@[expose] def Weighted (P : Params) (p : A → ℝ) (v : A → Message) (X : MarkedLaw) : Prop :=
  ∀ f : Mark → ℝ, Probe f →
    HasSum (fun i ↦ P.S * p i * eval (symScore f) (v i))
      (∑' j, X.law.mass j * f (point X j))

theorem of_represents (h : Represents P p v X) : Weighted P p v X := by
  intro u hu
  have he := (h.statistic (symScore_probe hu)).mul_left P.S
  rw [mul_div_cancel₀ _ P.S_pos.ne', remove_bias h.measured.valid.reg
    (symmetric_of_measured h.measured) hu] at he
  simpa only [mul_assoc] using he

end

end

end Papers.arxiv_2611_05981.FlowScore
