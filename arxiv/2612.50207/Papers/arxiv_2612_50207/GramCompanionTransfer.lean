/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionMarchenkoPastur
public import Papers.arxiv_2612_50207.RidgeHatGramLimits
public import Papers.arxiv_2612_50207.HatSpectralEdgeProbability
public import Papers.arxiv_2612_50207.WeakBulkScalarCompact
import Mathlib.Tactic

/-! # Passing from the feature Gram spectrum to the observation Gram spectrum -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Polynomial MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The two rectangular Gram matrices have the same nonzero spectrum with
multiplicity. This test-sum identity also accounts for every zero eigenvalue. -/
theorem rowGramSpectrum_transpose_sum {r q : ℕ} (d : ℕ) (Y : Matrix (Fin r) (Fin q) ℝ)
    (f : ℝ → ℝ) :
    ∑ i, f (rowGramSpectrum d Y i) + (q : ℝ) * f 0 =
      ∑ j, f (rowGramSpectrum d Yᵀ j) + (r : ℝ) * f 0 := by
  classical
  let A := (d : ℝ)⁻¹ • (Y * Yᵀ)
  let B := (d : ℝ)⁻¹ • (Yᵀ * Yᵀᵀ)
  have hA : A.IsHermitian := (rowGram_posSemidef d Y).isHermitian
  have hB : B.IsHermitian := (rowGram_posSemidef d Yᵀ).isHermitian
  have h : X ^ q * A.charpoly = X ^ r * B.charpoly := by
    simpa [A, B, Matrix.smul_mul, Matrix.mul_smul] using
      charpoly_mul_comm' ((d : ℝ)⁻¹ • Y) Yᵀ
  have he := congrArg (fun p : ℝ[X] ↦ (p.roots.map f).sum) h
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) A.charpoly_monic.ne_zero),
    roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) B.charpoly_monic.ne_zero),
    roots_X_pow, roots_X_pow, hA.roots_charpoly_eq_eigenvalues,
    hB.roots_charpoly_eq_eigenvalues] at he
  have zeroSum (m : ℕ) : ((m • ({0} : Multiset ℝ)).map (fun x ↦ f x)).sum = (m : ℝ) * f 0 := by
    induction m with
    | zero => simp
    | succ m ih => simp [succ_nsmul, ih, add_mul]
  simpa [rowGramSpectrum, Finset.sum, add_comm, Function.comp_def, A, B, zeroSum] using he

/-- The empirical observation law is the aspect ratio times the empirical feature
law, with the correction at zero. Both dimensions may be positive in either order. -/
theorem rowGramSpectrum_transpose_average {n q : ℕ} (hn : 0 < n)
    (Y : Matrix (Fin n) (Fin q) ℝ) (f : ℝ → ℝ) :
    (n : ℝ)⁻¹ * ∑ i, f (rowGramSpectrum n Y i) =
      ((q : ℝ) / n) * ((q : ℝ)⁻¹ * ∑ i, f (rowGramSpectrum n Yᵀ i)) +
        (1 - (q : ℝ) / n) * f 0 := by
  have he := rowGramSpectrum_transpose_sum n Y f
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hzero : q = 0
  · subst q
    simp only [Nat.cast_zero, zero_mul, add_zero, Fin.sum_univ_zero, zero_add] at he
    simp [he, hn']
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hzero
  field_simp [hq', hn']
  linarith

/-- The continuous part of the companion Marchenko–Pastur law. -/
noncomputable def gramBulk (γ : ℝ) : Measure ℝ :=
  let a := (1 - Real.sqrt γ) ^ 2
  let b := (1 + Real.sqrt γ) ^ 2
  (volume.restrict (Ioo a b)).withDensity
    (fun s ↦ ENNReal.ofReal (Real.sqrt ((b-s)*(s-a))/(2*Real.pi*s)))

private instance (γ : ℝ) : IsFiniteMeasure (gramBulk γ) :=
  isFiniteMeasure_of_le (companionMarchenkoPastur γ) (by
    intro s
    change gramBulk γ s ≤ (1-γ).toNNReal • (Measure.dirac 0) s + gramBulk γ s
    exact le_add_of_nonneg_left bot_le)

/-- The ordinary Marchenko–Pastur measure for the feature covariance, at a positive
aspect ratio. The bulk has the usual factor `1/γ` and the atom has mass `(1−1/γ)₊`. -/
noncomputable def featureGramMarchenkoPastur (γ : ℝ) : Measure ℝ :=
  if 0 < γ then (1-γ⁻¹).toNNReal • Measure.dirac 0 + (γ⁻¹).toNNReal • gramBulk γ
  else if γ = 0 then Measure.dirac 1 else 0

/-- Density formula for the feature law, in the normalization of the ordinary
Marchenko–Pastur theorem. The interval is open even when its lower endpoint is zero. -/
theorem featureGramMarchenkoPastur_of_pos {γ : ℝ} (hγ : 0 < γ) :
    featureGramMarchenkoPastur γ =
      (1-γ⁻¹).toNNReal • Measure.dirac 0 +
      (volume.restrict (Ioo ((1-Real.sqrt γ)^2) ((1+Real.sqrt γ)^2))).withDensity
        (fun s ↦ ENNReal.ofReal (Real.sqrt ((((1+Real.sqrt γ)^2)-s)*
          (s-((1-Real.sqrt γ)^2)))/(2*Real.pi*γ*s))) := by
  rw [featureGramMarchenkoPastur, ite_eq_left hγ]
  congr 1
  change (ENNReal.ofReal γ⁻¹) • gramBulk γ = _
  unfold gramBulk
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext s
  simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hγ.le)]
  congr 1
  ring

/-- For every bounded continuous test, the companion law equals `γ` times the
feature law plus the signed correction `(1−γ) f(0)` in the integral. -/
theorem companionMarchenkoPastur_integral_eq_feature {γ : ℝ} (hγ : 0 < γ) (f : ℝ →ᵇ ℝ) :
    ∫ s, f s ∂(companionMarchenkoPastur γ) =
      γ * (∫ s, f s ∂(featureGramMarchenkoPastur γ)) + (1-γ)*f 0 := by
  change ∫ s, f s ∂((1-γ).toNNReal • Measure.dirac 0 + gramBulk γ) = _
  rw [featureGramMarchenkoPastur, ite_eq_left hγ]
  rw [integral_add_measure (f.integrable ((1-γ).toNNReal • Measure.dirac 0))
      (f.integrable (gramBulk γ)),
    integral_add_measure (f.integrable ((1-γ⁻¹).toNNReal • Measure.dirac 0))
      (f.integrable ((γ⁻¹).toNNReal • gramBulk γ)), integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac]
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal', max_eq_left (inv_nonneg.mpr hγ.le)]
  rcases le_total γ 1 with h | h
  · have hi : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ).mpr h
    rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr hi)]
    field_simp
    ring
  · have hi : γ⁻¹ ≤ 1 := (inv_le_one₀ hγ).mpr h
    rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr hi)]
    field_simp
    ring

/-- Weak convergence of the feature spectral distribution in probability implies
the companion weak limit for the observation Gram spectrum, for any rectangular designs. -/
theorem rowGramWeak_of_featureGramWeak {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) {N q : ℕ → ℕ} (hn : ∀ n, 0 < N n)
    (Y : ∀ n, Ω n → Matrix (Fin (N n)) (Fin (q n)) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 γ))
    (hweak : ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun n ω ↦
      (q n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y n ω)ᵀ j) -
        ∫ s, f s ∂(featureGramMarchenkoPastur γ))) :
    ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y n ω) j) -
        ∫ s, f s ∂(companionMarchenkoPastur γ)) := by
  intro f
  rw [companionMarchenkoPastur_integral_eq_feature hγ f]
  simp_rw [rowGramSpectrum_transpose_average (hn _)]
  apply (tendsto_asymptoticEventFilter P _ _).mp
  have hc := hratio.comp (eventFilter_tendsto_sampleIndex P)
  have hw := (tendsto_asymptoticEventFilter P
    (fun n ω ↦ (q n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y n ω)ᵀ j)) _).mpr (hweak f)
  exact (hc.mul hw).add ((tendsto_const_nhds.sub hc).mul_const (f 0))

end Papers.arxiv_2612_50207
