/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedSchurDerivativeOrder
public import Papers.arxiv_2612_50207.StrongSignalSeparation
public import Papers.arxiv_2612_50207.GaussianSampleCovariance
import Mathlib.Tactic

/-! # Uniform bounds on the signed Schur derivative (Proposition C.2) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

/-- The Gaussian Gram event bounds the derivative of the actual Schur complement
at every level at least half the fixed threshold. Both choices of centering use
divisor n. The event works for every second view Y, since its ridge hat matrix
is a contraction for every data matrix. -/
theorem gaussian_signedSampleSchur_deriv_uniform {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n))) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 1) (P n))
    {γ t₀ x₀ y₀ : ℝ} (hγ : 0 < γ) (ht₀ : 0 < t₀)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 γ))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hy₀ : 0 < y₀) :
    let a := t₀/2
    let M := (gaussianDesignBound (γ+1) 1)^2
    let C := x₀+1 + (1+(a^2)⁻¹)*M
    let good := fun n ↦ {ω : Ω n | ∀ (c : Bool) (Y : Matrix (Fin n) (Fin (q n)) ℝ)
      (t : ℝ), a ≤ t →
        let X := ccaAnalysisRows (R n) 0 c ω
        let H' := deriv (signedSampleSchur n X Y (x n) (y n)) t
        x n • 1 ≤ H' ∧ H' ≤ C • 1}
    (∀ᶠ n in atTop, (P n).real (good n)ᶜ ≤ Real.exp (-(n:ℝ))) ∧
      Tendsto (fun n ↦ (P n).real (good n)) atTop (𝓝 1) := by
  intro a M C good
  have ha : 0 < a := half_pos ht₀
  have bad : ∀ᶠ n in atTop, (P n).real (good n)ᶜ ≤ Real.exp (-(n:ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hp.eventually_lt_const (lt_add_one γ),
      hx.eventually_lt_const (lt_add_one x₀), hy.eventually_const_lt hy₀] with n hn hp' hx' hy'
    have hd : (Fintype.card (Fin (p n)) : ℝ) ≤ (γ+1)*n := by
      simpa only [Fintype.card_fin] using
        (div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))).mp hp'.le
    have hI : ‖(1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)‖ ≤ 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      simp
    have tail := gaussian_sampleCovariance_tail (S := (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ))
      PosSemidef.one hn (R n) (hi n) (hl n) (by positivity : 0 ≤ γ+1) hd hI
    apply (measureReal_mono ?_ (measure_ne_top (P n) _)).trans tail
    intro ω hbad
    by_contra hlarge
    apply hbad
    intro c Y t hat
    let X := ccaAnalysisRows (R n) 0 c ω
    have hnorm : ‖empiricalGram X‖ ≤ M := by
      cases c with
      | false =>
        simpa only [X, ccaAnalysisRows, Bool.false_eq_true, ite_false, sub_zero] using
          (le_of_not_gt fun h ↦ hlarge (Or.inl h))
      | true => exact le_of_not_gt fun h ↦ hlarge (Or.inr h)
    have hgram : empiricalGram X ≤ M • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one]
      apply le_algebraMap_of_spectrum_le (ha := (empiricalGram_posSemidef X).isHermitian)
      intro z hz
      exact (Real.le_norm_self z).trans ((spectrum.norm_le_norm_of_mem hz).trans
        hnorm)
    have bounds := signedSampleSchurDerivative_order n X Y (x n) hn hy' ha hat hgram
    have hscalar : (x n + (1+(a^2)⁻¹)*M) • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ) ≤ C • 1 := by
      rw [Matrix.le_iff, ← sub_smul]
      exact PosSemidef.one.smul (sub_nonneg.mpr (add_le_add hx'.le le_rfl))
    change x n • 1 ≤ deriv (signedSampleSchur n X Y (x n) (y n)) t ∧
      deriv (signedSampleSchur n X Y (x n) (y n)) t ≤ C • 1
    rw [deriv_signedSampleSchur n X Y (x n) (y n) (ha.trans_le hat).ne']
    exact ⟨bounds.1,bounds.2.trans hscalar⟩
  refine ⟨bad, ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [bad] with n hbad
  have hcover := measureReal_union_le (μ := P n) (good n) (good n)ᶜ
  rw [union_compl_self, probReal_univ] at hcover
  linarith only [hcover,hbad]

end Papers.arxiv_2612_50207
