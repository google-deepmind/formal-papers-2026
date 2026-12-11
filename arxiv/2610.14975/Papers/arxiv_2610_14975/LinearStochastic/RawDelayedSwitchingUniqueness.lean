module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/-
Copyright 2026 Yu Wang and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Papers.arxiv_2610_14975.LinearStochastic.HilbertDelayedSwitchingUniqueness
public import Papers.arxiv_2610_14975.LinearStochastic.ProgressiveControlSection

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! Ordinary progressive raw S² solutions of the literal delayed singular feedback
have a unique state path and control class. No equality of controls is presumed. -/
noncomputable section
namespace LinearStochastic.RawDelayedSwitchingUniqueness
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.InnerProductSpace
open CommonItoMultichannel ProgressiveControlSection
variable {Ω E U κ τ ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [Fintype κ] [Fintype τ] [Fintype ι] (b : OrthonormalBasis κ ℝ E)
  (c : OrthonormalBasis τ ℝ U)
  {W : ι → ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete μ]
  [∀ i, CommonItoIsometry.ForwardIndependent (W i) 𝓕 μ]
  (hW : ∀ i, IsBrownianReal (W i) μ) (hWm : ∀ i t, Measurable (W i t))
  (i₀ : ι) (T : ℝ≥0) (A : E →L[ℝ] E) (B : U →L[ℝ] E)
  (C : ι → E →L[ℝ] E) (D : ι → U →L[ℝ] E)
  (ξ : Ω → E) (hξ : StronglyMeasurable[𝓕 0] ξ) (hξ2 : MemLp ξ 2 μ)

omit [CompleteSpace U] in
include c i₀ hξ hξ2 in
/-- True uniqueness of the closed-loop equation with a possibly singular
piecewise gain after any waiting interval: two arbitrary raw progressive S² solutions have the same
path
on a single full-probability event and the same actual predictable control. -/
theorem unique (a δ : ℝ≥0) (h : a + δ = T) (hδ : 0 < δ) (K : ℕ → E →L[ℝ] U) (R S : ℝ≥0 → Ω → E)
    (u v : Lp U 2 (spacetimeMeasure 𝓕 μ T)) (X Y : Lp E 2 (spacetimeMeasure 𝓕 μ T))
    (q : RawSolution b (fun i => (hW i).toIsPreBrownianReal) hWm T ξ A B C D
      (fun t ω => ShiftedSwitchingGain.gain a δ K t (R t ω)) R u X)
    (r : RawSolution b (fun i => (hW i).toIsPreBrownianReal) hWm T ξ A B C D
      (fun t ω => ShiftedSwitchingGain.gain a δ K t (S t ω)) S v Y) :
    X = Y ∧ u = v ∧ ∀ᵐ ω ∂μ, ∀ t, t ≤ T → R t ω = S t ω :=
  HilbertDelayedSwitchingUniqueness.unique b c hW hWm i₀ T A B C D ξ hξ hξ2 u v X Y (R T) (S T)
    (q.to_section b (fun i => (hW i).toIsPreBrownianReal) hWm T ξ A B C D _ R u X)
    (r.to_section b (fun i => (hW i).toIsPreBrownianReal) hWm T ξ A B C D _ S v Y)
    a δ h hδ K R S q.state_rep r.state_rep q.continuous r.continuous q.control_rep r.control_rep

end LinearStochastic.RawDelayedSwitchingUniqueness

end
end
end Papers.arxiv_2610_14975
