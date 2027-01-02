/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianNet
public import Papers.arxiv_2612_50207.GaussianLinearForm
public import Papers.arxiv_2612_50207.SampleCentering
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gaussian sample covariance bounds (Appendix B.1, eq:opbounds)

The observations below are residuals after subtraction of their common population
mean. Sample centering subtracts the observed column means and retains the divisor n.
The finite-dimensional tail bound controls both conventions on the same event.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory Real Set Filter
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

private theorem net_card_le_exp {E : Type*} (s : Finset E) {d : ℕ} (hs : s.card ≤ 5 ^ d) :
    (s.card : ℝ) ≤ exp (5 * d) := by
  calc
    _ ≤ (5 : ℝ) ^ d := by exact_mod_cast hs
    _ ≤ (exp 5) ^ d := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 5]) _
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- A common threshold for the design matrix divided by the square root of n. -/
def gaussianDesignBound (D M : ℝ) : ℝ := 1 + 8*M + 5*(1+D)

/-- Rectangular operator norm tail for independent centered Gaussian rows. -/
theorem gaussian_design_opNorm_tail {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (R : Fin n → Ω → EuclideanSpace ℝ ι) (hi : iIndepFun R P)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    {D M : ℝ} (hD : 0 ≤ D) (hd : (Fintype.card ι : ℝ) ≤ D * n) (hM : ‖S‖ ≤ M) :
    P.real {ω | gaussianDesignBound D M * √n < ‖rowData R ω‖} ≤ exp (-(n : ℝ)) := by
  classical
  obtain ⟨a, hac, har, hacover⟩ := exists_ball_net (EuclideanSpace ℝ ι)
  obtain ⟨b, hbc, hbr, hbcover⟩ := exists_ball_net (EuclideanSpace ℝ (Fin n))
  let t := gaussianDesignBound D M * √n
  let ev (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin n)) :=
    {ω | t ≤ ⟪z.2, rectOp (rowData R ω) z.1⟫}
  have hM0 := (norm_nonneg S).trans hM
  have ht : 0 ≤ t := by dsimp [t, gaussianDesignBound]; positivity
  have hsub : {ω | t < ‖rowData R ω‖} ⊆ ⋃ z ∈ a ×ˢ b, ev z := by
    intro ω hω
    change t < ‖rowData R ω‖ at hω
    by_contra h
    apply (not_le_of_gt hω)
    apply opNorm_le_of_ball_nets (rectOp (rowData R ω)) hacover hbcover ht
    intro u hu v hv
    exact (lt_of_not_ge fun hh ↦ h (mem_iUnion.mpr ⟨(u,v), mem_iUnion.mpr
      ⟨Finset.mem_product.mpr ⟨hu,hv⟩, hh⟩⟩)).le
  let e := -√n*t + 8*‖S‖*(√n)^2
  have hp := (measureReal_mono (μ := P) hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)
  have hc₁ := net_card_le_exp a (d := Fintype.card ι) (by simpa using hac)
  have hc₂ := net_card_le_exp b (d := n) (by simpa using hbc)
  calc
    _ ≤ ∑ z ∈ a ×ˢ b, P.real (ev z) := hp
    _ ≤ ∑ _z ∈ a ×ˢ b, exp e := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hz₁,hz₂⟩ := Finset.mem_product.mp hz
      exact gaussian_bilinear_tail hS R hi hlaw z.1 z.2 (har _ hz₁) (hbr _ hz₂) t
        (Real.sqrt_nonneg _)
    _ = ((a.card : ℝ) * b.card) * exp e := by simp
    _ ≤ (exp (5 * Fintype.card ι) * exp (5 * n)) * exp e := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [e, t]
      rw [show -√(n : ℝ) * (gaussianDesignBound D M * √n) =
        -(gaussianDesignBound D M) * (√n)^2 by ring, Real.sq_sqrt (Nat.cast_nonneg n)]
      unfold gaussianDesignBound
      have hh := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg n)
      linarith only [hd, hh]

/-- Probability that either covariance norm exceeds the common fixed bound. -/
theorem gaussian_sampleCovariance_tail {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hn : 0 < n)
    (R : Fin n → Ω → EuclideanSpace ℝ ι) (hi : iIndepFun R P)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    {D M : ℝ} (hD : 0 ≤ D) (hd : (Fintype.card ι : ℝ) ≤ D * n) (hM : ‖S‖ ≤ M) :
    P.real {ω | (gaussianDesignBound D M)^2 < ‖empiricalGram (rowData R ω)‖ ∨
      (gaussianDesignBound D M)^2 < ‖empiricalGram (sampleCenter n * rowData R ω)‖}
      ≤ exp (-(n : ℝ)) := by
  apply le_trans (measureReal_mono ?_) (gaussian_design_opNorm_tail hS R hi hlaw hD hd hM)
  intro ω hω
  change gaussianDesignBound D M * √n < ‖rowData R ω‖
  by_contra! he
  have hpow := pow_le_pow_left₀ (norm_nonneg _) he 2
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [mul_pow, Real.sq_sqrt hpos.le] at hpow
  have hk : ‖empiricalGram (rowData R ω)‖ ≤ (gaussianDesignBound D M)^2 := by
    rw [empiricalGram_opNorm, ← div_eq_inv_mul]
    exact (div_le_iff₀ hpos).mpr hpow
  exact hω.elim (not_lt_of_ge hk)
    (not_lt_of_ge ((centered_empiricalGram_opNorm_le hn _).trans hk))

/-- Both joint covariance bounds hold on one event of probability tending to one.
The dimensions, covariance matrices and probability spaces may vary with n. -/
theorem gaussian_sampleCovariance_tendsto_one
    {J W : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    [∀ n, MeasurableSpace (W n)] (μ : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (μ n)]
    (S : ∀ n, Matrix (J n) (J n) ℝ)
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (J n))
    (hS : ∀ n, (S n).PosSemidef) (hi : ∀ n, iIndepFun (R n) (μ n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (μ n))
    {D M : ℝ} (hD : 0 ≤ D) (hd : ∀ n, 0 < n → (Fintype.card (J n) : ℝ) ≤ D * n)
    (hM : ∀ n, ‖S n‖ ≤ M) :
    Tendsto (fun n ↦ (μ n).real {ω |
      ‖empiricalGram (rowData (R n) ω)‖ ≤ (gaussianDesignBound D M)^2 ∧
      ‖empiricalGram (sampleCenter n * rowData (R n) ω)‖ ≤ (gaussianDesignBound D M)^2})
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1 - exp (-(n : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let good : Set (W n) := {ω | ‖empiricalGram (rowData (R n) ω)‖ ≤ (gaussianDesignBound D M)^2 ∧
      ‖empiricalGram (sampleCenter n * rowData (R n) ω)‖ ≤ (gaussianDesignBound D M)^2}
    have hbad : (μ n).real goodᶜ ≤ exp (-(n : ℝ)) := by
      apply le_trans (measureReal_mono ?_) (gaussian_sampleCovariance_tail (hS n) hn
        (R n) (hi n) (hlaw n) hD (hd n hn) (hM n))
      intro ω hω
      simpa only [good, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] using hω
    have hu := measureReal_union_le (μ := μ n) good goodᶜ
    rw [union_compl_self, probReal_univ] at hu
    change 1 - _ ≤ (μ n).real good
    linarith
  · exact Eventually.of_forall fun _ ↦ measureReal_le_one

open scoped MatrixOrder in
omit [IsProbabilityMeasure P] in
private theorem subtract_mean_hasLaw {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    {X : Ω → EuclideanSpace ℝ ι} (hX : HasLaw X (multivariateGaussian m S) P) :
    HasLaw (fun ω ↦ X ω - m) (multivariateGaussian 0 S) P := by
  suffices h : HasLaw (fun x : EuclideanSpace ℝ ι ↦ x - m)
      (multivariateGaussian 0 S) (multivariateGaussian m S) from h.fun_comp hX
  refine ⟨by fun_prop, ?_⟩
  unfold multivariateGaussian
  have h₁ : Measurable (fun x : EuclideanSpace ℝ ι ↦ x - m) := by fun_prop
  have h₂ : Measurable (fun x : EuclideanSpace ℝ ι ↦
    m + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) := by fun_prop
  rw [Measure.map_map h₁ h₂]
  congr 1
  funext x
  simp

/-- Largest norm of the two principal covariance blocks selected by the two views. -/
noncomputable def maxMarginalNorm {p q : ℕ} (f : Fin p ↪ ι) (g : Fin q ↪ ι)
    (A : Matrix ι ι ℝ) : ℝ := max ‖A.submatrix f f‖ ‖A.submatrix g g‖

/-- The two marginal sample covariance matrices have bounded norms with probability
tending to one, simultaneously for subtraction of the known mean and sample centering.
The raw observations can have any common population mean. -/
theorem gaussian_marginal_sampleCovariances_tendsto_one
    {J W : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    [∀ n, MeasurableSpace (W n)] (μ : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (μ n)]
    {p q : ℕ → ℕ} (f : ∀ n, Fin (p n) ↪ J n) (g : ∀ n, Fin (q n) ↪ J n)
    (m : ∀ n, EuclideanSpace ℝ (J n)) (S : ∀ n, Matrix (J n) (J n) ℝ)
    (X : ∀ n, Fin n → W n → EuclideanSpace ℝ (J n))
    (hS : ∀ n, (S n).PosSemidef) (hi : ∀ n, iIndepFun (X n) (μ n))
    (hlaw : ∀ n i, HasLaw (X n i) (multivariateGaussian (m n) (S n)) (μ n))
    {D M : ℝ} (hD : 0 ≤ D) (hd : ∀ n, 0 < n → (Fintype.card (J n) : ℝ) ≤ D * n)
    (hM : ∀ n, ‖S n‖ ≤ M) :
    Tendsto (fun n ↦ (μ n).real {ω |
      maxMarginalNorm (f n) (g n) (empiricalGram (rowData (fun i η ↦ X n i η - m n) ω))
          ≤ (gaussianDesignBound D M)^2 ∧
      maxMarginalNorm (f n) (g n) (empiricalGram (sampleCenter n * rowData (X n) ω))
          ≤ (gaussianDesignBound D M)^2}) atTop (𝓝 1) := by
  let R n (i : Fin n) (ω : W n) := X n i ω - m n
  have hR n : iIndepFun (R n) (μ n) := (hi n).comp (fun _ x ↦ x - m n) (fun _ ↦ by fun_prop)
  have hlim := gaussian_sampleCovariance_tendsto_one μ S R hS hR
    (fun n i ↦ subtract_mean_hasLaw (hlaw n i)) hD hd hM
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    have hshift : rowData (X n) ω = Matrix.of (fun i j ↦ rowData (R n) ω i j + m n j) := by
      ext i j
      change X n i ω j = (X n i ω j - m n j) + m n j
      abel
    have hc : sampleCenter n * rowData (X n) ω = sampleCenter n * rowData (R n) ω := by
      rw [hshift, sampleCenter_add_mean hn]
    have hblock (A : Matrix (J n) (J n) ℝ) : maxMarginalNorm (f n) (g n) A ≤ ‖A‖ :=
      max_le (marginal_opNorm_le A (f n)) (marginal_opNorm_le A (g n))
    refine ⟨(hblock _).trans hω.1, ?_⟩
    rw [hc]
    exact (hblock _).trans hω.2
  · exact Eventually.of_forall fun _ ↦ measureReal_le_one

end Papers.arxiv_2612_50207
