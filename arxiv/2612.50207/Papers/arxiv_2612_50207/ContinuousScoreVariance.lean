/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExplicitScoreVariance

/-! # Continuity of the limiting variances of the two fitted scores -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set
open scoped Topology

/-- The two variance limits of Proposition A.2 are continuous in the positive penalties,
including where the informative root meets the edge. -/
theorem explicitScoreVariance_continuousAt (j : Bool) {g k ρ : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    ContinuousAt (explicitScoreVariance j g k ρ) p := by
  let f := fun z ↦ Real.log (fullRootLimit g k ρ z)
  let v : ℝ × ℝ := if j then (0,1) else (1,0)
  have hf (z : ℝ × ℝ) (h₁ : 0 < z.1) (h₂ : 0 < z.2) : ContDiffAt ℝ 1 f z :=
    (fullRootLimit_contDiffAt_one hg hk h₁ h₂).2
  have hD : ContinuousAt (fun z ↦ -(fderiv ℝ f z v)) p :=
    (((hf p hx hy).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).neg
  apply hD.congr_of_eventuallyEq
  have hpos : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 p :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hx,hy⟩
  filter_upwards [hpos] with z hz
  rw [explicitScoreVariance_eq_neg_penaltyPartial j hg hk hz.1 hz.2]
  apply congrArg Neg.neg
  have hd := ((hf z hz.1 hz.2).differentiableAt one_ne_zero).hasFDerivAt
  cases j
  · exact (hd.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const _ z.2))).deriv
  · exact (hd.comp_hasDerivAt z.2 ((hasDerivAt_const _ z.1).prodMk (hasDerivAt_id z.2))).deriv

end Papers.arxiv_2612_50207.SphericalDesign
