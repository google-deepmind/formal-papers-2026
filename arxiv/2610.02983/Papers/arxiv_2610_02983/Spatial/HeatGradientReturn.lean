module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.DirectionalYoung
public import Papers.arxiv_2610_02983.Spatial.PointwiseHeatConjugation

/-! Returning from the conjugated gradient to the original state's actual gradient. -/
public noncomputable section

open scoped ContDiff BigOperators
namespace Papers.arxiv_2610_02983
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

theorem heat_gradient_return (e : ι → E) {L u : E → ℝ}
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) (x : E) :
    let z := fun y => Real.exp (L y)*u y
    (Real.exp (L x))^2*directionalEnergy e u x ≤
      2*directionalEnergy e z x+2*directionalEnergy e L x*(z x)^2 := by
  dsimp only
  let z := fun y => Real.exp (L y)*u y
  have he i : Real.exp (L x)*smoothD (e i) u x=smoothD (e i) z x-smoothD (e i) L x*z x := by
    dsimp only [z]
    rw [smoothD_mul hL.exp hu,smoothD_exp hL]
    ring
  have hi i : (Real.exp (L x))^2*(smoothD (e i) u x)^2 ≤
      2*(smoothD (e i) z x)^2+2*(smoothD (e i) L x)^2*(z x)^2 := by
    rw [← mul_pow,he]
    nlinarith [sq_nonneg (smoothD (e i) z x+smoothD (e i) L x*z x)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,directionalEnergy,z] using hh

end Papers.arxiv_2610_02983
