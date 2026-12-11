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

public import Papers.arxiv_2610_02983.Continuous.BochnerNorm

/-! Representative invariance and elementary algebra for actual Bochner norms. -/
public noncomputable section

open MeasureTheory
namespace Papers.arxiv_2610_02983
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]

theorem bochnerL2Norm_congr_ae {f g : X → E} (h : f =ᵐ[μ] g) :
    bochnerL2Norm μ f = bochnerL2Norm μ g :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

theorem bochnerL2Norm_neg (f : X → E) :
    bochnerL2Norm μ (-f) = bochnerL2Norm μ f := by
  exact congrArg ENNReal.toReal (eLpNorm_neg f 2 μ)

theorem bochnerL2Norm_sub {f g : X → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    bochnerL2Norm μ (fun x => f x - g x) ≤ bochnerL2Norm μ f + bochnerL2Norm μ g := by
  simpa only [sub_eq_add_neg, Pi.neg_apply, bochnerL2Norm_neg] using bochnerL2Norm_add hf hg.neg

theorem bochnerL2Norm_const_smul [NormedSpace ℝ E] (c : ℝ) (f : X → E) :
    bochnerL2Norm μ (c • f) = |c| *bochnerL2Norm μ f := by
  simp only [bochnerL2Norm, eLpNorm_const_smul, ENNReal.toReal_mul,
    toReal_eNorm, Real.norm_eq_abs]

end Papers.arxiv_2610_02983
