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

public import Papers.arxiv_2611_05981.WeakSymmetry
public import Papers.arxiv_2611_05981.WeakPlantApprox

/-!
# Symmetry at every depth and the boundary law
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

variable {d : ℕ} {D : ℝ} {P : ProbabilityMeasure BitProb}
  {ν : ℕ → ProbabilityMeasure Observation}

namespace OrdinaryTreeLaw

theorem prior_symmetric (h : OrdinaryTreeLaw d D P ν)
    (hd : 0 < d) (hD : 0 ≤ D) (hs : firstLaw (ν 1) = P) :
    P.map complement = P := by
  have hr : (ν 1).map reflect = ν 1 := by
    rw [h.step hd hD 0]
    exact PriorPair.symmetric _ _ _
  refine measure_eq fun f _ hf ↦ ?_
  rw [← hs, mean_map _ complement_continuous.measurable hf.continuous.measurable]
  change mean _ (f ∘ complement) = _
  rw [mean_first _ (hf.continuous.measurable.comp complement_continuous.measurable),
    mean_first _ hf.continuous.measurable]
  exact (mean_map (ν 1) reflect_continuous.measurable
    (hf.continuous.measurable.comp measurable_fst)).symm.trans
      (congrArg (fun μ ↦ mean μ (f ∘ Prod.fst)) hr)

theorem symmetric (h : OrdinaryTreeLaw d D P ν)
    (hd : 0 < d) (hD : 0 ≤ D) (hs : firstLaw (ν 1) = P) (r : ℕ) :
    (ν r).map reflect = ν r := by
  cases r with
  | succ r =>
    rw [h.step hd hD r]
    exact PriorPair.symmetric _ _ _
  | zero =>
    refine measure_eq fun f _ hf ↦ ?_
    rw [mean_map _ reflect_continuous.measurable hf.continuous.measurable]
    change mean _ (f ∘ reflect) = _
    rw [h.boundary _ (hf.continuous.comp reflect_continuous), h.boundary _ hf.continuous]
    have he := mean_map P complement_continuous.measurable
      (continuous_bernoulli hf.continuous).measurable
    rw [h.prior_symmetric hd hD hs] at he
    rw [he]
    have h₁ : complement 1 = 0 := Subtype.ext (sub_self (1 : ℝ))
    have h₀ : complement 0 = 1 := Subtype.ext (sub_zero (1 : ℝ))
    refine congrArg _ (funext fun p ↦ ?_)
    simp only [bernoulli, reflect, h₁, h₀, Function.comp_apply]
    simp only [complement, sub_sub_cancel, add_comm]

theorem fair_boundary (h : OrdinaryTreeLaw d D P ν)
    (hd : 0 < d) (hD : 0 ≤ D) (hs : firstLaw (ν 1) = P)
    {f : BitProb → ℝ} (hf : Continuous f) :
    mean (lastLaw (ν 0)) f = (f 1 + f 0) / 2 := by
  rw [mean_last _ hf.measurable]
  change mean (ν 0) (f ∘ Prod.snd) = _
  rw [h.boundary _ (hf.comp continuous_snd)]
  let g := bernoulli (f ∘ Prod.snd)
  have hg : Continuous g := continuous_bernoulli (hf.comp continuous_snd)
  have he := mean_map P complement_continuous.measurable hg.measurable
  rw [h.prior_symmetric hd hD hs] at he
  have ha : (fun p ↦ g p + g (complement p)) = fun _ ↦ f 1 + f 0 := by
    funext p
    simp only [g, bernoulli, complement, Function.comp_apply]
    ring
  have hm := mean_add P hg (show Continuous (fun p ↦ g (complement p)) from
    hg.comp complement_continuous)
  rw [ha, mean_const, ← he] at hm
  change mean P g = _
  linarith

end OrdinaryTreeLaw

end

end

end Papers.arxiv_2611_05981.Weak
