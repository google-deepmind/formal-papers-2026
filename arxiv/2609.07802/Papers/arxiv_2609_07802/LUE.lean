/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Defs
import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreLUEDet
import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartBidiagonal
import PaperLib.Probability.RandomMatrix.DeterminantalProjection
import PaperLib.Probability.HaarFactorization.GaussianReplacement
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Analysis.Matrix.SpectralOperators
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import Papers.arxiv_2609_07802.Common
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The LUE one-point density (2.2) and the series (2.3)

For a `d × d` matrix `G_d` with i.i.d. standard complex Gaussian entries
(`stdComplexGaussianMatrix d d`, `𝔼|z|² = 1`), the eigenvalues of `G_d G_dᴴ` form the Laguerre
unitary ensemble with parameter `0`. We prove

* `lintegral_sum_eigenvalues_eq` (2.2): `𝔼 Σ_j f(λ_j) = ∫_0^∞ f(x) e^{-x} Σ_{k<d} L_k(x)² dx`
  for every nonnegative Borel `f`;
* `Y_eq_sqrt_pi_mul_sum_u` (2.3): `Y_d = √π Σ_{k<d} u_k`.

The proof transports `stdComplexGaussianMatrix` to PaperLib's `stdComplexMatrixMeasure`
(`lue_stdComplexGaussianMatrix_eq_map`, entries scaled by `1/√2`), applies the
Dumitriu–Edelman joint eigenvalue law (`map_eigenvalues₀_stdComplexMatrixMeasure`,
`lintegral_bidiagChiMeasure_symm`), rewrites the LUE weight as the projection DPP built from
the orthonormal Laguerre functions `laguerrePhi 0 k` (`det_laguerrePhi_sq_eq_laguerreLUEWeight`),
and uses the one-point correlation identity `integral_sum_dppPiMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open MeasureTheory ProbabilityTheory Real Finset
open scoped Matrix

/-! ### Gaussian normalization bridge -/

private lemma lue_scalar_eq_map :
    TauCeti.Probability.properComplexGaussianScalar =
      stdComplexGaussian.map (fun z : ℂ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * z) := by
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hpair : Measurable fun p : ℝ × ℝ ↦ (⟨p.fst, p.snd⟩ : ℂ) := by
    have h : (fun p : ℝ × ℝ ↦ (⟨p.fst, p.snd⟩ : ℂ)) =
        fun p ↦ (p.fst : ℂ) + (p.snd : ℂ) * Complex.I := by
      funext ⟨a, b⟩; apply Complex.ext <;> simp
    rw [h]; fun_prop
  have h1 : TauCeti.Probability.properComplexGaussianScalar =
      (TauCeti.Probability.properComplexGaussianScalar.map (fun z ↦ (z.re, z.im))).map
        (fun p : ℝ × ℝ ↦ (⟨p.fst, p.snd⟩ : ℂ)) := by
    rw [Measure.map_map hpair (by fun_prop)]
    have : ((fun p : ℝ × ℝ ↦ (⟨p.fst, p.snd⟩ : ℂ)) ∘ fun z : ℂ ↦ (z.re, z.im)) = id := by
      funext z; simp
    rw [this, Measure.map_id]
  rw [h1, TauCeti.Probability.map_re_im_properComplexGaussianScalar, stdComplexGaussian_def,
    Measure.map_map (by fun_prop) hpair]
  have hcomp : ((fun z : ℂ ↦ ((c : ℝ) : ℂ) * z) ∘ fun p : ℝ × ℝ ↦ (⟨p.fst, p.snd⟩ : ℂ)) =
      (fun p : ℝ × ℝ ↦ (⟨p.fst, p.snd⟩ : ℂ)) ∘ Prod.map (c * ·) (c * ·) := by
    funext p; apply Complex.ext <;> simp
  rw [hcomp, ← Measure.map_map hpair (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_const_mul]
  have hv : ∀ h, (NNReal.mk (c ^ 2) h) * 1 = 1 / 2 := fun h ↦ by
    ext
    simp [c]
  simp only [hv, mul_zero]

private lemma lue_scalar_eq_map_star :
    TauCeti.Probability.properComplexGaussianScalar =
      stdComplexGaussian.map (fun z : ℂ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star z) := by
  calc TauCeti.Probability.properComplexGaussianScalar
      = stdComplexGaussian.map (fun z : ℂ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * z) := lue_scalar_eq_map
    _ = (stdComplexGaussian.map star).map (fun z : ℂ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * z) := by
        rw [map_star_stdComplexGaussian]
    _ = _ := Measure.map_map (by fun_prop) (by fun_prop)

/-- The unit-variance complex Gaussian matrix law is the image of the `E|z|² = 2` law
`stdComplexMatrixMeasure` under multiplication by `1/√2`. -/
private theorem lue_stdComplexGaussianMatrix_eq_map (N K : ℕ) :
    stdComplexGaussianMatrix N K =
      (stdComplexMatrixMeasure N K).map (fun X ↦ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • X) := by
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc
  set g : ℂ → ℂ := fun z ↦ c * star z with hg
  have hgm : Measurable g := by fun_prop
  have hrow : (Measure.pi fun _ : Fin K ↦ stdComplexGaussian.map g) =
      (stdComplexVecMeasure K).map (fun x j ↦ g (x j)) := by
    rw [stdComplexVecMeasure_def]
    exact (Measure.pi_map_pi (fun _ ↦ hgm.aemeasurable)).symm
  have hGm : Measurable fun (x : Fin K → ℂ) (j : Fin K) ↦ g (x j) := by fun_prop
  have hmat : (Measure.pi fun _ : Fin N ↦ (stdComplexVecMeasure K).map (fun x j ↦ g (x j))) =
      (stdComplexMatrixMeasure N K).map (fun q i j ↦ g (q i j)) := by
    rw [stdComplexMatrixMeasure_def]
    exact (Measure.pi_map_pi (fun _ ↦ hGm.aemeasurable)).symm
  rw [stdComplexGaussianMatrix_def, complexGaussianMatrix_def,
    TauCeti.Probability.properComplexGaussianMeasure_zero_one_eq_pi, lue_scalar_eq_map_star,
    ← hc, ← hg, hrow, hmat, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext q
  ext i j
  simp [g, c]

/-! ### Eigenvalue bookkeeping -/

private lemma lue_eigenvalues₀_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

private lemma lue_eigenvalues_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues = hB.eigenvalues := by
  subst h; rfl

private lemma lue_sum_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {β : Type*} [AddCommMonoid β] (g : ℝ → β) :
    ∑ j, g (hA.eigenvalues j) = ∑ k, g (hA.eigenvalues₀ k) :=
  Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun k ↦ g (hA.eigenvalues₀ k))

private lemma lue_eigenvalues_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {r : ℝ} (hr : 0 ≤ r) (j : Fin n) :
    (hA.smul (IsSelfAdjoint.all r)).eigenvalues j = r * hA.eigenvalues j := by
  unfold Matrix.IsHermitian.eigenvalues
  exact Matrix.IsHermitian.eigenvalues₀_smul_of_nonneg hA hr _

private lemma lue_measurable_eigenvalues₀ (n K : ℕ) :
    Measurable fun X : Matrix (Fin n) (Fin K) ℂ ↦
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀ := by
  have hcont_mat : Continuous fun X : Matrix (Fin n) (Fin K) ℂ ↦ X * Xᴴ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  exact (continuous_eigenvalues₀_of_continuous hcont_mat
    (fun X ↦ Matrix.isHermitian_mul_conjTranspose_self X)).measurable

/-! ### The Laguerre unitary ensemble -/

private lemma lue_scaleTwo_lintegral {n : ℕ} (g : (Fin n → ℝ) → ENNReal) (s : Set (Fin n → ℝ))
    (hs : MeasurableSet s) :
    ∫⁻ x in (fun y i ↦ (2 : ℝ) * y i) '' s, g x ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ n) * ∫⁻ y in s, g (fun i ↦ 2 * y i) ∂volume := by
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ 2 * y i
  have hf' : ∀ y ∈ s,
      HasFDerivWithinAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) s y :=
    fun y _ ↦ ((hasFDerivAt_id y).const_smul (2 : ℝ)).hasFDerivWithinAt
  have hfinj : Set.InjOn f s := fun y₁ _ y₂ _ h ↦ funext fun i ↦ by
    have := congr_fun h i; simp only [f] at this; linarith
  have hdet : |((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det| = (2 : ℝ) ^ n := by
    have hlin : ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det =
        (Matrix.diagonal (fun _ : Fin n ↦ (2 : ℝ))).det := by
      rw [← det_toLin'_toContinuousLinearMap]
      congr 1; ext y i; simp [Matrix.mulVec_diagonal]
    rw [hlin, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      abs_of_pos (by positivity)]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf' hfinj g]
  simp_rw [hdet]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma lue_image_two_posOrthant (n : ℕ) :
    (fun y : Fin n → ℝ ↦ fun i ↦ (2 : ℝ) * y i) '' posOrthant n = posOrthant n := by
  ext x; simp only [Set.mem_image, mem_posOrthant]
  exact ⟨fun ⟨y, hy, hxy⟩ i ↦ by rw [← hxy]; linarith [hy i],
    fun hx ↦ ⟨fun i ↦ x i / 2, fun i ↦ half_pos (hx i), funext fun i ↦ by ring⟩⟩

/-- Dumitriu–Edelman step: one-point statistics of `X Xᴴ / 2` under
`stdComplexMatrixMeasure (m + 1) (0 + (m + 1))` as a ratio of `β = 2` Laguerre weight integrals. -/
private lemma lue_lintegral_eig_betaWeight (m : ℕ) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ X, ∑ k, f ((Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀ k / 2)
        ∂(stdComplexMatrixMeasure (m + 1) (0 + (m + 1))) =
      (∫⁻ x in posOrthant (m + 1),
          (∑ i, f (x i / 2)) * ENNReal.ofReal (laguerreBetaWeight 2 0 x) ∂volume) /
        ∫⁻ x in posOrthant (m + 1), ENNReal.ofReal (laguerreBetaWeight 2 0 x) ∂volume := by
  set Ψ : (Fin (Fintype.card (Fin (m + 1))) → ℝ) → ENNReal := fun v ↦ ∑ k, f (v k / 2)
  have hΨm : Measurable Ψ :=
    Finset.measurable_sum _ fun k _ ↦ hf.comp ((measurable_pi_apply k).div_const 2)
  have hmeas_p : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      (isHermitian_bidiagGram p.fst p.snd).eigenvalues₀ :=
    (continuous_eigenvalues₀_of_continuous continuous_bidiagGram
      (fun p ↦ isHermitian_bidiagGram p.fst p.snd)).measurable
  set φ : (Fin (m + 1) → ℝ) → ENNReal := fun x ↦ ∑ i, f (x i / 2)
  have hφm : Measurable φ :=
    Finset.measurable_sum _ fun k _ ↦ hf.comp ((measurable_pi_apply k).div_const 2)
  have hφs : ∀ (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → ℝ), φ (x ∘ σ) = φ x :=
    fun σ x ↦ Equiv.sum_comp σ (fun i ↦ f (x i / 2))
  obtain ⟨-, -, hlaw⟩ := lintegral_bidiagChiMeasure_symm (β := 2) (by norm_num) m 0 hφm hφs
  refine (lintegral_map hΨm (lue_measurable_eigenvalues₀ _ _)).symm.trans ?_
  rw [map_eigenvalues₀_stdComplexMatrixMeasure m 0, lintegral_map hΨm hmeas_p]
  refine (lintegral_congr fun p ↦ ?_).trans hlaw
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin _)) _ _ fun k ↦ rfl

/-- The substitution `x = 2 y` turns the ratio of `β = 2` Laguerre weight integrals into the
corresponding ratio of LUE weight integrals. -/
private lemma lue_betaWeight_ratio_eq (m : ℕ) (f : ℝ → ENNReal) :
    (∫⁻ x in posOrthant (m + 1),
          (∑ i, f (x i / 2)) * ENNReal.ofReal (laguerreBetaWeight 2 0 x) ∂volume) /
        ∫⁻ x in posOrthant (m + 1), ENNReal.ofReal (laguerreBetaWeight 2 0 x) ∂volume =
      (∫⁻ y in posOrthant (m + 1), (∑ i, f (y i)) * ENNReal.ofReal (laguerreLUEWeight 0 y)) /
        ∫⁻ y in posOrthant (m + 1), ENNReal.ofReal (laguerreLUEWeight 0 y) := by
  set φ : (Fin (m + 1) → ℝ) → ENNReal := fun x ↦ ∑ i, f (x i / 2) with hφdef
  have hnum := lue_scaleTwo_lintegral
    (fun x : Fin (m + 1) → ℝ ↦ φ x * ENNReal.ofReal (laguerreBetaWeight 2 0 x))
    (posOrthant (m + 1)) (measurableSet_posOrthant (m + 1))
  have hden := lue_scaleTwo_lintegral
    (fun x : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (laguerreBetaWeight 2 0 x))
    (posOrthant (m + 1)) (measurableSet_posOrthant (m + 1))
  rw [lue_image_two_posOrthant] at hnum hden
  rw [hnum, hden]
  set e := (m + 1) * 0 + (m + 1) * (m + 1 - 1)
  have hnum' : ∫⁻ y in posOrthant (m + 1),
      φ (fun i ↦ 2 * y i) * ENNReal.ofReal (laguerreBetaWeight 2 0 (fun i ↦ 2 * y i)) =
      ENNReal.ofReal ((2 : ℝ) ^ e) * ∫⁻ y in posOrthant (m + 1),
        (∑ i, f (y i)) * ENNReal.ofReal (laguerreLUEWeight 0 y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    rw [laguerreBetaWeight_two_smul, ENNReal.ofReal_mul (by positivity)]
    simp only [hφdef, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    ring
  have hden' : ∫⁻ y in posOrthant (m + 1),
      ENNReal.ofReal (laguerreBetaWeight 2 0 (fun i ↦ 2 * y i)) =
      ENNReal.ofReal ((2 : ℝ) ^ e) * ∫⁻ y in posOrthant (m + 1),
        ENNReal.ofReal (laguerreLUEWeight 0 y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    rw [laguerreBetaWeight_two_smul, ENNReal.ofReal_mul (by positivity)]
  rw [hnum', hden', ← mul_assoc, ← mul_assoc]
  have hc_ne0 : ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * ENNReal.ofReal ((2 : ℝ) ^ e) ≠ 0 :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne').ne'
  have hc_top : ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * ENNReal.ofReal ((2 : ℝ) ^ e) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.mul_div_mul_left _ _ hc_ne0 hc_top]

/-- Rescaled LUE weight identity for one-point statistics of `X Xᴴ` under
`stdComplexMatrixMeasure (m + 1) (0 + (m + 1))`. -/
private lemma lue_lintegral_eig_wishart (m : ℕ) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∀ n, n = 0 + (m + 1) →
    ∫⁻ X, ∑ k, f ((Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀ k / 2)
        ∂(stdComplexMatrixMeasure (m + 1) n) =
      (∫⁻ y in posOrthant (m + 1), (∑ i, f (y i)) * ENNReal.ofReal (laguerreLUEWeight 0 y)) /
        ∫⁻ y in posOrthant (m + 1), ENNReal.ofReal (laguerreLUEWeight 0 y) := by
  intro n hn
  subst hn
  rw [lue_lintegral_eig_betaWeight m hf, lue_betaWeight_ratio_eq]

/-! ### The LUE as a projection determinantal point process -/

private lemma lue_restrict_posOrthant (N : ℕ) :
    (volume : Measure (Fin N → ℝ)).restrict (posOrthant N) =
      Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  have h : posOrthant N = Set.univ.pi (fun _ : Fin N ↦ Set.Ioi (0 : ℝ)) := by ext x; simp
  rw [h, volume_pi]
  exact Measure.restrict_pi_pi _ _

private lemma lue_integrable_phi (N : ℕ) (i j : Fin N) :
    Integrable (fun t ↦ laguerrePhi 0 i.val t * laguerrePhi 0 j.val t)
      ((volume : Measure ℝ).restrict (Set.Ioi 0)) :=
  integrableOn_laguerrePhi_mul_Ioi 0 i.val j.val

private lemma lue_ortho_phi (N : ℕ) (i j : Fin N) :
    ∫ t, laguerrePhi 0 i.val t * laguerrePhi 0 j.val t ∂((volume : Measure ℝ).restrict (Set.Ioi 0))
      = if i = j then 1 else 0 := by
  rw [integral_laguerrePhi_mul_Ioi]
  simp only [Fin.val_inj]

private lemma lue_lintegral_posOrthant_eq_dpp (N : ℕ) {g : (Fin N → ℝ) → ENNReal}
    (hg : Measurable g) :
    ∫⁻ y in posOrthant N, g y * ENNReal.ofReal (laguerreLUEWeight 0 y) =
      ENNReal.ofReal ((N.factorial : ℝ) / laguerrePolyDetConst 0 N ^ 2) *
        ∫⁻ y, g y ∂(dppPiMeasure ((volume : Measure ℝ).restrict (Set.Ioi 0))
          (fun i : Fin N ↦ laguerrePhi 0 i.val)) := by
  set φ : Fin N → ℝ → ℝ := fun i ↦ laguerrePhi 0 i.val with hφdef
  set C := laguerrePolyDetConst 0 N with hCdef
  have hC : C ≠ 0 := laguerrePolyDetConst_ne_zero 0 N
  have hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) ((volume : Measure ℝ).restrict (Set.Ioi 0))
    := lue_integrable_phi N
  have hpt : ∀ y ∈ posOrthant N, g y * ENNReal.ofReal (laguerreLUEWeight 0 y) =
      ENNReal.ofReal ((N.factorial : ℝ) / C ^ 2) * (ENNReal.ofReal (detDensity φ y) * g y) := by
    intro y hy
    have h1 := det_laguerrePhi_sq_eq_laguerreLUEWeight 0 N hy
    rw [← hCdef] at h1
    have h2 : laguerreLUEWeight 0 y = (N.factorial : ℝ) / C ^ 2 * detDensity φ y := by
      rw [detDensity_def, ← Matrix.det_transpose]
      have ht : (Matrix.of fun i j : Fin N ↦ φ j (y i))ᵀ =
          Matrix.of fun i j : Fin N ↦ laguerrePhi 0 i.val (y j) := by ext i j; rfl
      rw [ht, h1]
      have : (N.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    rw [h2, ENNReal.ofReal_mul (by positivity)]
    ring
  rw [setLIntegral_congr_fun (measurableSet_posOrthant N) hpt,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lue_restrict_posOrthant, dppPiMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀
      (integrable_detDensity_of_integrable_mul hφ).aemeasurable.ennreal_ofReal hg.aemeasurable]
  rfl

private lemma lue_laguerrePhi_sq (k : ℕ) (t : ℝ) :
    laguerrePhi 0 k t * laguerrePhi 0 k t = Real.exp (-t) * laguerre k t ^ 2 := by
  have hL : laguerrePoly 0 k t = laguerre k t := by
    rw [laguerre_def, ← eval_laguerrePolynomial,
      ← Polynomial.genLaguerre_natCast_eq_laguerrePolynomial, Nat.cast_zero]
  rw [laguerrePhi_def, hL]
  have hf : ((k.factorial : ℝ) / ((k + 0).factorial : ℝ)) = 1 := by
    simp [Nat.factorial_ne_zero]
  rw [hf, Real.sqrt_one, Nat.cast_zero, zero_div, Real.rpow_zero]
  have he : Real.exp (-t / 2) * Real.exp (-t / 2) = Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  calc _ = (Real.exp (-t / 2) * Real.exp (-t / 2)) * laguerre k t ^ 2 := by ring
    _ = _ := by rw [he]

private lemma lue_measurable_laguerre (k : ℕ) : Measurable (laguerre k) := by
  have : laguerre k = fun x ↦ (Polynomial.genLaguerre ℝ 0 k).eval x := funext (laguerre_def k)
  rw [this]
  exact (Polynomial.continuous _).measurable

/-- One-point marginal identity for a projection DPP: the sum of the coordinate marginals of
`dppPiMeasure μ φ` is `μ` with density `t ↦ K(t, t)`, `K` the Gram kernel of `φ`. -/
private lemma lue_sum_map_dppPiMeasure {μ : Measure ℝ} [SigmaFinite μ] {N : ℕ}
    {φ : Fin N → ℝ → ℝ} (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0) :
    (∑ i : Fin N, (dppPiMeasure μ φ).map (fun x : Fin N → ℝ ↦ x i)) =
      μ.withDensity (fun t ↦ ENNReal.ofReal (gramKernel φ t t)) := by
  set P := dppPiMeasure μ φ
  have : IsProbabilityMeasure P := isProbabilityMeasure_dppPiMeasure_of_integrable_mul hφ hortho
  have hKint : Integrable (fun t ↦ gramKernel φ t t) μ := by
    simp_rw [gramKernel_apply]
    exact integrable_finsetSum _ fun j _ ↦ hφ j j
  ext A hA
  rw [FunLike.coe_sum, Finset.sum_apply, withDensity_apply _ hA]
  rw [Finset.sum_congr rfl fun i _ ↦ Measure.map_apply (measurable_pi_apply i) hA]
  have hfA : ∀ i j, Integrable (fun t ↦ A.indicator 1 t * φ i t * φ j t) μ := by
    intro i j
    refine ((hφ i j).indicator hA).congr (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ A <;> simp [ht]
  have hreal := integral_sum_dppPiMeasure hφ hortho hfA
  have hind : ∀ (i : Fin N) (x : Fin N → ℝ),
      A.indicator (1 : ℝ → ℝ) (x i) = ((fun x : Fin N → ℝ ↦ x i) ⁻¹' A).indicator 1 x := by
    intro i x; by_cases hx : x i ∈ A <;> simp [hx]
  simp_rw [hind] at hreal
  rw [integral_finsetSum _ fun i _ ↦ by
    exact (integrable_const (1 : ℝ)).indicator (measurable_pi_apply i hA)] at hreal
  rw [Finset.sum_congr rfl fun i _ ↦ integral_indicator_one (measurable_pi_apply i hA)]
    at hreal
  have hrhs : (fun t ↦ A.indicator (1 : ℝ → ℝ) t * gramKernel φ t t) =
      A.indicator (fun t ↦ gramKernel φ t t) := by
    funext t; by_cases ht : t ∈ A <;> simp [ht]
  rw [hrhs, integral_indicator hA, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t ↦ gramKernel_diag_nonneg φ t) hKint.restrict.aestronglyMeasurable]
    at hreal
  simp_rw [Measure.real_def] at hreal
  rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top P _)] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P _)
    (hKint.restrict (s := A)).lintegral_lt_top.ne).mp hreal

private lemma lue_dpp_one_point (N : ℕ) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ x, ∑ i, f (x i) ∂(dppPiMeasure ((volume : Measure ℝ).restrict (Set.Ioi 0))
        (fun i : Fin N ↦ laguerrePhi 0 i.val)) =
      ∫⁻ x in Set.Ioi (0 : ℝ),
        f x * ENNReal.ofReal (Real.exp (-x) * ∑ k ∈ range N, laguerre k x ^ 2) := by
  set μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi 0) with hμ
  set φ : Fin N → ℝ → ℝ := fun i ↦ laguerrePhi 0 i.val with hφdef
  set P := dppPiMeasure μ φ with hP
  have hK : ∀ t, gramKernel φ t t = Real.exp (-t) * ∑ k ∈ range N, laguerre k t ^ 2 := by
    intro t
    rw [gramKernel_apply, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ Real.exp (-t) * laguerre k t ^ 2) N]
    exact Finset.sum_congr rfl fun i _ ↦ lue_laguerrePhi_sq i.val t
  have hKmeas : Measurable (fun t ↦ ENNReal.ofReal (gramKernel φ t t)) := by
    simp_rw [hK]
    exact ((Real.measurable_exp.comp measurable_neg).mul
      (Finset.measurable_sum _ fun k _ ↦ (lue_measurable_laguerre k).pow_const 2)).ennreal_ofReal
  calc ∫⁻ x, ∑ i, f (x i) ∂P = ∑ i, ∫⁻ x, f (x i) ∂P :=
        lintegral_finsetSum _ fun i _ ↦ hf.comp (measurable_pi_apply i)
    _ = ∑ i : Fin N, ∫⁻ t, f t ∂(P.map (fun x : Fin N → ℝ ↦ x i)) :=
        Finset.sum_congr rfl fun i _ ↦ (lintegral_map hf (measurable_pi_apply i)).symm
    _ = ∫⁻ t, f t ∂(∑ i : Fin N, P.map (fun x : Fin N → ℝ ↦ x i)) :=
        (lintegral_finsetSum_measure _ _ _).symm
    _ = ∫⁻ t, ENNReal.ofReal (gramKernel φ t t) * f t ∂μ := by
        rw [lue_sum_map_dppPiMeasure (lue_integrable_phi N) (lue_ortho_phi N),
          lintegral_withDensity_eq_lintegral_mul _ hKmeas hf]
        rfl
    _ = _ := by
        refine lintegral_congr fun t ↦ ?_
        rw [hK, mul_comm]

/-! ### Equation (2.2) -/

/-- Scaling `X ↦ X/√2` halves the eigenvalues of `X Xᴴ`, so it turns the one-point statistic
`Σ_k f(λ_k)` into `Σ_k f(λ_k / 2)`. -/
private lemma lue_sum_eigenvalues₀_smul_inv_sqrt_two {n : ℕ} (f : ℝ → ENNReal)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    ∑ k, f ((Matrix.isHermitian_mul_conjTranspose_self
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • X)).eigenvalues₀ k) =
      ∑ k, f ((Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀ k / 2) := by
  set c : ℝ := (Real.sqrt 2)⁻¹ with hc
  have hmat : ((c : ℂ) • X) * ((c : ℂ) • X)ᴴ = ((1 / 2 : ℝ)) • (X * Xᴴ) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Complex.coe_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [hc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [lue_eigenvalues₀_congr _ ((Matrix.isHermitian_mul_conjTranspose_self X).smul
    (IsSelfAdjoint.all (1 / 2 : ℝ))) hmat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.IsHermitian.eigenvalues₀_smul_of_nonneg
    (Matrix.isHermitian_mul_conjTranspose_self X) (by norm_num)]
  ring_nf

/-- Equation (2.2): the eigenvalues `λ_j` of `G_d G_dᴴ` satisfy
`𝔼 Σ_j f(λ_j) = ∫_0^∞ f(x) ρ_d(x) dx` with `ρ_d(x) = e^{-x} Σ_{k<d} L_k(x)²`, for every
nonnegative Borel `f`. -/
theorem lintegral_sum_eigenvalues_eq (d : ℕ) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ G, ∑ j, f ((Matrix.isHermitian_mul_conjTranspose_self G).eigenvalues j)
        ∂(stdComplexGaussianMatrix d d) =
      ∫⁻ x in Set.Ioi (0 : ℝ),
        f x * ENNReal.ofReal (Real.exp (-x) * ∑ k ∈ range d, laguerre k x ^ 2) := by
  rcases d with _ | m
  · simp
  have hsum : ∀ G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      ∑ j, f ((Matrix.isHermitian_mul_conjTranspose_self G).eigenvalues j) =
        ∑ k, f ((Matrix.isHermitian_mul_conjTranspose_self G).eigenvalues₀ k) :=
    fun G ↦ lue_sum_eigenvalues _ f
  have hFm : Measurable fun G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ ↦
      ∑ k, f ((Matrix.isHermitian_mul_conjTranspose_self G).eigenvalues₀ k) :=
    Finset.measurable_sum _ fun k _ ↦
      hf.comp ((measurable_pi_apply k).comp (lue_measurable_eigenvalues₀ _ _))
  simp_rw [hsum]
  rw [lue_stdComplexGaussianMatrix_eq_map, lintegral_map hFm (by fun_prop)]
  simp_rw [lue_sum_eigenvalues₀_smul_inv_sqrt_two f]
  rw [lue_lintegral_eig_wishart m hf (m + 1) (by omega),
    lue_lintegral_posOrthant_eq_dpp (m + 1) (g := fun y ↦ ∑ i, f (y i))
      (Finset.measurable_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i))]
  have hden := lue_lintegral_posOrthant_eq_dpp (m + 1) (g := fun _ ↦ 1) measurable_const
  simp only [one_mul] at hden
  rw [hden]
  set φ : Fin (m + 1) → ℝ → ℝ := fun i ↦ laguerrePhi 0 i.val
  have : IsProbabilityMeasure (dppPiMeasure ((volume : Measure ℝ).restrict (Set.Ioi 0)) φ) :=
    isProbabilityMeasure_dppPiMeasure_of_integrable_mul (lue_integrable_phi _)
      (lue_ortho_phi _)
  have hk0 : ENNReal.ofReal (((m + 1).factorial : ℝ) / laguerrePolyDetConst 0 (m + 1) ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos (by positivity) (lt_of_le_of_ne (sq_nonneg _)
      (Ne.symm (pow_ne_zero 2 (laguerrePolyDetConst_ne_zero 0 (m + 1))))))).ne'
  rw [lintegral_const, measure_univ, ENNReal.mul_div_mul_left _ _ hk0 ENNReal.ofReal_ne_top,
    mul_one, div_one]
  exact lue_dpp_one_point (m + 1) hf

/-! ### Equation (2.3) -/

private lemma lue_eigenvalues_congr_map {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {n : ℕ} (hn : Module.finrank ℂ E = n)
    {S T : E →ₗ[ℂ] E} (h : S = T) (hS : S.IsSymmetric) (hT : T.IsSymmetric) :
    hS.eigenvalues hn = hT.eigenvalues hn := by
  subst h; rfl

/-- The nuclear norm is the sum of the square roots of the eigenvalues of `Aᴴ A`. -/
private lemma matrixNuclearNorm_eq_sum_sqrt_eigenvalues {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    A.matrixNuclearNorm = ∑ j, √((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j) := by
  have hmap : (Matrix.toEuclideanLin A).adjoint ∘ₗ Matrix.toEuclideanLin A =
      Matrix.toEuclideanLin (Aᴴ * A) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toLpLin_mul 2 2 2]
  have key : ∀ i : Fin (Fintype.card (Fin d)), (Matrix.toEuclideanLin A).singularValues i =
      √((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues₀ i) := fun i ↦
    ((Matrix.toEuclideanLin A).singularValues_fin finrank_euclideanSpace i).trans
      (congrArg Real.sqrt (congrFun (lue_eigenvalues_congr_map _ hmap _ _) i))
  rw [Matrix.matrixNuclearNorm_def, Finset.sum_congr rfl fun i _ ↦ key i]
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun i ↦ √((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues₀ i))).symm

private lemma lue_nuclearNorm_smul {d : ℕ} (hd : 0 < d) (G : Matrix (Fin d) (Fin d) ℂ) :
    (((Real.sqrt d)⁻¹ : ℂ) • G).matrixNuclearNorm =
      (Real.sqrt d)⁻¹ *
        ∑ k, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self G).eigenvalues₀ k) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hmat : (((Real.sqrt d)⁻¹ : ℂ) • G)ᴴ * (((Real.sqrt d)⁻¹ : ℂ) • G) =
      ((d : ℝ)⁻¹) • (Gᴴ * G) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Complex.coe_smul]
    congr 1
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt hd'.le]
  have heig : (Matrix.isHermitian_conjTranspose_mul_self G).eigenvalues =
      (Matrix.isHermitian_mul_conjTranspose_self G).eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (Matrix.charpoly_mul_comm _ _)
  rw [matrixNuclearNorm_eq_sum_sqrt_eigenvalues, lue_eigenvalues_congr _
    ((Matrix.isHermitian_conjTranspose_mul_self G).smul (IsSelfAdjoint.all (d : ℝ)⁻¹)) hmat,
    ← lue_sum_eigenvalues _ Real.sqrt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lue_eigenvalues_smul (Matrix.isHermitian_conjTranspose_mul_self G) (inv_nonneg.mpr hd'.le),
    heig, Real.sqrt_mul (inv_nonneg.mpr hd'.le), Real.sqrt_inv]

private lemma lue_integrableOn_sqrt_mul (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) * Real.exp (-x) * laguerre k x ^ 2)
      (Set.Ioi 0) := by
  refine (Polynomial.integrableOn_poly_mul_laguerreWeight (α := 1 / 2) (by norm_num)
    ((Polynomial.genLaguerre ℝ 0 k) ^ 2)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Polynomial.eval_pow, ← laguerre_def]
  ring

/-- Step 1 of (2.3): `Y_d = 𝔼 Σ_k √λ_k`, `λ` the eigenvalues of `G_d G_dᴴ`. -/
private lemma lue_Y_eq_integral {d : ℕ} (hd : 0 < d) :
    Y d = ∫ G, ∑ k, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self G).eigenvalues₀ k)
      ∂(stdComplexGaussianMatrix d d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Y_def, alphaC_def]
  simp_rw [lue_nuclearNorm_smul hd]
  rw [integral_const_mul, integral_const_mul, ← mul_assoc, ← mul_assoc]
  rw [rpow_three_halves hd'.le]
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd').ne'
  field_simp

/-- Step 2 of (2.3): `𝔼 Σ_k √λ_k = ∫_0^∞ √x ρ_d(x) dx` (as lower integrals), from (2.2). -/
private lemma lue_lintegral_sum_sqrt_eq (d : ℕ) :
    ∫⁻ G, ENNReal.ofReal
        (∑ k, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self G).eigenvalues₀ k))
        ∂(stdComplexGaussianMatrix d d) =
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.sqrt x * (Real.exp (-x) * ∑ k ∈ range d, laguerre k x ^ 2)) := by
  have h22 := lintegral_sum_eigenvalues_eq d
    (f := fun x ↦ ENNReal.ofReal (Real.sqrt x)) Real.continuous_sqrt.measurable.ennreal_ofReal
  calc _ = ∫⁻ G, ∑ j, ENNReal.ofReal
          (Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self G).eigenvalues j))
          ∂(stdComplexGaussianMatrix d d) := by
        refine lintegral_congr fun G ↦ ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Real.sqrt_nonneg _),
          lue_sum_eigenvalues _ (fun x ↦ ENNReal.ofReal (Real.sqrt x))]
    _ = _ := h22
    _ = _ := lintegral_congr fun x ↦ (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm

/-- Equation (2.3): `Y_d / √π = Σ_{k<d} u_k`. -/
theorem Y_eq_sqrt_pi_mul_sum_u (d : ℕ) : Y d = Real.sqrt π * ∑ k ∈ range d, u k := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Y_def, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  have hY := lue_Y_eq_integral hd
  have hL := lue_lintegral_sum_sqrt_eq d
  set S : Matrix (Fin d) (Fin d) ℂ → ℝ := fun G ↦
    ∑ k, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self G).eigenvalues₀ k) with hS
  have hSm : Measurable S :=
    Finset.measurable_sum _ fun k _ ↦
      Real.continuous_sqrt.measurable.comp
        ((measurable_pi_apply k).comp (lue_measurable_eigenvalues₀ _ _))
  have hS0 : ∀ G, 0 ≤ S G := fun G ↦ Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg _
  set ρ : ℝ → ℝ := fun x ↦ Real.exp (-x) * ∑ k ∈ range d, laguerre k x ^ 2 with hρ
  have hρ0 : ∀ x, 0 ≤ Real.sqrt x * ρ x := fun x ↦ mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ ↦ sq_nonneg _))
  have hsplit : (fun x ↦ Real.sqrt x * ρ x) =
      fun x ↦ ∑ k ∈ range d, x ^ ((1 : ℝ) / 2) * Real.exp (-x) * laguerre k x ^ 2 := by
    funext x
    simp only [hρ, Finset.mul_sum, Real.sqrt_eq_rpow]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : IntegrableOn (fun x ↦ Real.sqrt x * ρ x) (Set.Ioi 0) := by
    rw [hsplit]
    exact integrable_finsetSum _ fun k _ ↦ lue_integrableOn_sqrt_mul k
  rw [hY, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hS0) hSm.aestronglyMeasurable, hL,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hρ0) hint.aestronglyMeasurable, hsplit,
    integral_finsetSum _ fun k _ ↦ lue_integrableOn_sqrt_mul k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [u_def, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', one_mul]

end Papers.arxiv_2609_07802
