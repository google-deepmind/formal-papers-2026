/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.GaussianDecayInstanceCount
public import Papers.arxiv_2612_42617.InstanceEnvelopeKernel

/-! # Gaussian-decay bounds on a single summand of the instance measurement loss -/

@[expose] public section

namespace Papers.arxiv_2612_42617

/-- Estimates before multiplying by the common measurement variance squared.
On the head the bounds share the same geometrically weighted harmonic term.
The second upper estimate is geometrically summable on the tail. -/
theorem gaussianDecay_instance_kernel_bounds {η ν L U : ℝ} (hη : 0 < η) (hν : 1 < ν)
    (hL : 0 < L) (hLU : L ≤ U) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ ∀ {p : ℕ} (d : Fin p → ℝ),
      HasGaussianDecaySpectrum d η L U → ∀ i (c : ℝ), 0 < c →
      let j := ((i.val+1:ℕ):ℝ)
      let w := (d i)^(ν+1) / ((d i+c)^3 * eigenvalueCountAt d (d i))
      (c ≤ Real.exp (-η*j^2) → A*(Real.exp ((η*(2-ν))*j^2)/j) ≤ w) ∧
        w ≤ B*(Real.exp ((η*(2-ν))*j^2)/j) ∧
        w ≤ (C/c^3)*(Real.exp ((-(η*(ν+1)))*j^2)/j) := by
  obtain ⟨l,u,hl,hu,hcount⟩ := gaussianDecay_count_at_eigenvalue_bounds hη hL hLU
  have hU := hL.trans_le hLU
  have hv : 0 ≤ ν+1 := by linarith
  refine ⟨L^(ν+1)/((U+1)^3*u), U^(ν+1)/(L^3*l), U^(ν+1)/l,
    by positivity, by positivity, by positivity, ?_⟩
  intro p d hs i c hc j w
  have hj : 0 < j := by dsimp [j]; positivity
  have hD : L*Real.exp (-(η*j^2)) ≤ d i ∧ d i ≤ U*Real.exp (-(η*j^2)) := by
    simpa only [neg_mul] using hs i
  have hk := instance_envelope_kernel_bounds hL hU hl hu hj hc hv hD (hcount d hs i)
  change (_ → _ ≤ _) ∧ _ ≤ _ ∧ _ ≤ _ at hk
  simpa only [neg_mul,show (2-ν)*(η*j^2) = (η*(2-ν))*j^2 by ring,
    show (ν+1)*(η*j^2) = (η*(ν+1))*j^2 by ring] using hk

end Papers.arxiv_2612_42617
