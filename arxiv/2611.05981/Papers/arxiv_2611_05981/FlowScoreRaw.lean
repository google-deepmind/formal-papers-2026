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

public import Papers.arxiv_2611_05981.FlowScoreWeight

/-!
# Parent law before the reveal window test
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Finset TreeFlow SoftField

variable {P : Params} {X : MarkedLaw} {A : Type} {p : A → ℝ} {v : A → Message}
  {f : Mark → ℝ}

/-- Raw parent field and size. Only clauses pinning the parent can block a mark. -/
@[expose] def before (v : A → Message) (x : Cloud A) : Message :=
  let z := shift (data ∘ v) x
  if ∀ i, v (x.2 i) ≠ none then some (z.1, 1 + z.2) else none

/-- Joint Poisson difference law, retaining the untruncated size mark. -/
@[expose] def raw (P : Params) (X : MarkedLaw) : MarkedLaw :=
  ⟨P.raw X.law, X.family⟩

theorem raw_symmetric (P : Params) (X : MarkedLaw) : symmetricMarks (raw P X) := by
  refine ⟨Equiv.prodComm _ _, ?_, ?_⟩
  · rintro ⟨i, j⟩
    change (P.raw X.law).mass (j, i) = (P.raw X.law).mass (i, j)
    simp only [Params.raw, update, difference, mul_comm]
  · exact fun _ ↦ Prod.ext (neg_sub _ _).symm (congrArg (1 + ·) (add_comm _ _))

theorem before_window (T : ℝ) (v : A → Message) (x : Cloud A) :
    combine T v x = (before v x).bind fun z ↦ if |z.1| ≤ T then some z else none := by
  by_cases h : ∀ i, v (x.2 i) ≠ none <;> simp [combine, before, h]

/-- Undo the likelihood tilt while counting the parent. -/
@[expose] def adjust (f : Mark → ℝ) (z : Mark) :=
  exp z.1 * f (z.1, 1 + z.2)

theorem tilt_before (p : A → ℝ) (v : A → Message) (f : Mark → ℝ) (x : Cloud A) :
    weight p x * eval f (before v x) =
      exp ((∑' i, tilt p v i) - ∑' i, p i) *
        (weight (tilt p v) x * adjust f (shift (data ∘ v) x)) := by
  by_cases h : ∀ i, v (x.2 i) ≠ none
  · simp only [before, ite_eq_left h, adjust]
    rw [eval, weight, weight, tilt_factor p v x h, exp_sub, exp_neg, exp_neg, exp_neg]
    field_simp
  · have he := h
    push Not at he
    obtain ⟨i, hi⟩ := he
    have hz : weight (tilt p v) x = 0 := by
      rw [weight, prod_eq_zero (mem_univ i) (by simp [tilt, hi, eval]), mul_zero]
    simp [before, h, hz, eval]

theorem raw_value (P : Params) (X : MarkedLaw) (f : Mark → ℝ) :
    freeValue (raw P X) f / P.S =
    exp (-P.rate + (singles P X).h) *
      ∑' x : Cloud X.law.Sample × Cloud X.law.Sample,
        weight (singles P X).intensity x.1 * weight (singles P X).intensity x.2 *
          adjust f (shift (up ∘ point X) x.1 + shift (down ∘ point X) x.2) := by
  have hp := P.S_pos
  rw [freeValue, ← tsum_div_const, ← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  rw [shifts_pair]
  let t := shift X.law.jump x.1 - shift X.law.jump x.2
  let K := weight (singles P X).intensity x.1 * weight (singles P X).intensity x.2
  change P.S * exp (-P.rate) * exp (singles P X).h * K * exp t * f (t, X.family x) / P.S =
    exp (-P.rate + (singles P X).h) * (K * (exp t * f (t, X.family x)))
  rw [exp_add]
  field_simp

/-- Lemma 4.9 before the marginal test, for all bounded joint statistics. -/
theorem before_weighted (h : ClauseLaw P p v X) :
    Weighted P (weight p) (before v) (raw P X) := by
  intro g hg
  have hi := (probe_eval (symScore_probe hg)).weighted_sum (weight_nonneg h.nonneg)
    (weight_total h.nonneg h.finite).summable (before v)
  have ha : Probe (adjust (symScore g)) :=
    (bias_probe hg).comp (fun z : Mark ↦ (z.1, 1 + z.2))
  have hc := split_clouds (u := data ∘ v) (y := up ∘ point X) (z := down ∘ point X)
    (tilt_nonneg h.nonneg v) h.tiltSum h.reg.p_nonneg h.reg.p_finite
    h.reg.p_nonneg h.reg.p_finite h.neutral h.split ha
  simp only [mul_assoc]
  apply (hi.mul_left P.S).hasSum_iff.mpr
  rw [tsum_mul_left, ← remove_bias h.measured.valid.raw (raw_symmetric P X) hg,
    mul_comm P.S, ← eq_div_iff P.S_pos.ne', raw_value]
  refine Eq.trans ?_ (congrArg (exp (-P.rate + (singles P X).h) * ·) hc)
  rw [← h.compensation, ← tsum_mul_left]
  exact tsum_congr (tilt_before p v (symScore g))

end

end

end Papers.arxiv_2611_05981.FlowScore
