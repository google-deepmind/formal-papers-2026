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

public import Papers.arxiv_2611_05981.SymmetricTilt

/-!
# Exact identity with the reference-clause average for arbitrary Borel tests
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

open Weak PlantedRec
variable {μ : Measure ℝ} {β r C : ℝ} {ψ : BitProb → ℝ}

theorem Admissible.power_integral (hm : Admissible μ) (hψ : Measurable ψ)
    (hc : ∀ x, |ψ x| ≤ C) (n : ℕ) (hr : 0 < r) (t : ℝ) :
    (refOp (posterior μ))^[n] (probe ψ) (weights r t) =
      r * ∫ z, lifted ψ (t + z) ∂power (both μ) n := by
  have := hm.both_finite
  have := hm.posterior_finite
  induction n generalizing r t with
  | zero =>
    rw [Function.iterate_zero_apply, power, integral_dirac, add_zero]
    exact weights_probe hr _ _
  | succ n ih =>
    have hi := hm.shifted hψ hc t (n + 1)
    rw [power] at hi
    let g (x : ℝ × ℝ) := lifted ψ (t + (x.1 + x.2))
    have hg : Measurable g := (lifted_measurable hψ).comp
      (measurable_const.add (measurable_fst.add measurable_snd))
    have hg' : Integrable g ((both μ).prod (power (both μ) n)) :=
      (integrable_map_measure hi.1 (measurable_fst.add measurable_snd).aemeasurable).mp hi
    rw [Function.iterate_succ_apply', power, integral_conv hi]
    refine hm.reference_step (((probe_good hψ hc).ref_power _ n).meas) hr t
      (hg.stronglyMeasurable.integral_prod_right'.measurable) hg'.integral_prod_left ?_
    intro x y hx
    simp only [← add_assoc]
    exact ih hx _

theorem Admissible.reference_integral (hm : Admissible μ) (hb : 0 ≤ β)
    (hψ : Measurable ψ) (hc : ∀ x, |ψ x| ≤ C) :
    PlantedRec.reference β (posterior μ) ψ = ∫ z, cosh z * ψ (marginal z) ∂update β μ := by
  have hi := lifted_integrable _ hm.series_moment hψ hc
  change _ = ∫ z, lifted ψ z ∂update β μ
  rw [hm.reference hb, integral_scale (by positivity), series, integral_sum_measure hi,
    PlantedRec.reference, posterior_mass]
  refine congrArg (_ * ·) (tsum_congr fun n ↦ ?_)
  rw [integral_coeff]
  simpa only [weights, neg_zero, exp_zero, one_mul, zero_add] using
    congrArg (· / (n.factorial : ℝ)) (hm.power_integral hψ hc n zero_lt_one 0)

end

end

end Papers.arxiv_2611_05981.Symmetric
