/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.EntropyLaplace
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Subentropy of a diagonal state as a Gaussian entropy gap

Adapted for arXiv:2611.30220v1 from the author's companion and the Apache-2.0 subentropy
proofs of the Omega Institute, revision `d3e1e931e66ad4a3f54c95ef96cf723edcd7e792`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Representations

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ComplexOrder

private theorem reciprocal_kernel_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    let f := fun s : ℝ ↦ ((1+s)⁻¹ - ∏ i, (1+s*p i)⁻¹) / s^2
    IntegrableOn f (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), f s) =
        matrixSubentropy (diagonal (fun i ↦ (p i : ℂ))) := by
  let A : Matrix ι ι ℂ := diagonal (fun i ↦ (p i : ℂ))
  have hA : A.PosSemidef := Matrix.PosSemidef.diagonal
    (fun i ↦ by simpa [Complex.le_def] using hp i)
  have htr : A.trace = 1 := by
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hs, Complex.ofReal_one]
  have himage : (Inv.inv : ℝ → ℝ) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact inv_pos.mpr (mem_Ioi.mp hy)
    · intro hx
      exact ⟨x⁻¹, mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hx)), inv_inv x⟩
  have hd : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (Inv.inv : ℝ → ℝ) (-(s^2)⁻¹) (Ioi 0) s := by
    intro s hs'
    exact (hasDerivAt_inv hs'.ne').hasDerivWithinAt
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    (inv_injective.injOn) (subentropyKernel A)
  have hv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    (inv_injective.injOn) (subentropyKernel A)
  rw [himage] at hi hv
  have heq : ∀ s ∈ Ioi (0 : ℝ),
      |-(s^2)⁻¹| • subentropyKernel A s⁻¹ =
        ((1+s)⁻¹ - ∏ i, (1+s*p i)⁻¹) / s^2 := by
    intro s hs'
    have hspos : 0 < s := hs'
    have hs0 : s ≠ 0 := hs'.ne'
    have hs1 : 1+s ≠ 0 := by linarith [hs'.out]
    have hsp : ∀ i, 1+s*p i ≠ 0 := by
      intro i
      have := hp i
      positivity
    rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s)), smul_eq_mul,
      kernel_diagonal p s⁻¹ (inv_ne_zero hs0)]
    have hp' : ∀ i, s⁻¹ / (s⁻¹ + p i) = (1+s*p i)⁻¹ := by
      intro i
      field_simp [hs0, hsp i]
    simp_rw [hp']
    have hfirst : s⁻¹/(1+s⁻¹) = (1+s)⁻¹ := by
      field_simp [hs0, hs1]
      ring
    rw [hfirst]
    simp only [div_eq_mul_inv]
    ring
  refine ⟨(hi.mp (integrable_subentropy_kernel hA htr)).congr_fun heq measurableSet_Ioi, ?_⟩
  change (∫ s in Ioi (0 : ℝ), ((1+s)⁻¹ - ∏ i, (1+s*p i)⁻¹) / s^2) = _
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, ← hv]
  rfl

private def pairSquare {ι : Type*} (z : (ι × Fin 2) → ℝ) (i : ι) : ℝ :=
  ((z (i,0))^2 + (z (i,1))^2) / 2

private theorem pairSquare_nonneg {ι : Type*} (z : (ι × Fin 2) → ℝ) (i : ι) :
    0 ≤ pairSquare z i := by
  dsimp [pairSquare]
  positivity

private theorem weighted_gaussian_laplace {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (s : ℝ) (hs : 0 ≤ s) :
    (∫ z : (ι × Fin 2) → ℝ, Real.exp (-s * ∑ i, p i * pairSquare z i)
      ∂Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)) =
        ∏ i, (1+s*p i)⁻¹ := by
  have heq : ∀ z : (ι × Fin 2) → ℝ,
      -s * ∑ i, p i * pairSquare z i = ∑ j : ι × Fin 2, -(s*p j.1)*(z j)^2/2 := by
    intro z
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.sum_univ_two, pairSquare]
    ring
  simp_rw [heq]
  exact diagonal_gaussian_laplace p hp s hs

private theorem coordinate_gaussian_laplace {ι : Type*} [Fintype ι]
    (i : ι) (s : ℝ) (hs : 0 ≤ s) :
    (∫ z : (ι × Fin 2) → ℝ, Real.exp (-s * pairSquare z i)
      ∂Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)) = (1+s)⁻¹ := by
  classical
  have h := weighted_gaussian_laplace (fun j : ι ↦ if j=i then 1 else 0)
    (fun j ↦ by split_ifs <;> norm_num) s hs
  have hprod : (∏ j : ι, (1+s*(if j=i then 1 else 0))⁻¹) = (1+s)⁻¹ := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  rw [hprod] at h
  simpa using h

private theorem integrable_exp_nonpos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ)
    (hf : AEStronglyMeasurable f μ) (hneg : ∀ z, f z ≤ 0) :
    Integrable (fun z ↦ Real.exp (f z)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (Real.continuous_exp.comp_aestronglyMeasurable hf) ?_
  exact Filter.Eventually.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (hneg z)

private abbrev pairGaussian (ι : Type*) [Fintype ι] :=
  Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)

private def pairEnergy {ι : Type*} [Fintype ι] (p : ι → ℝ) (z : (ι × Fin 2) → ℝ) :=
  ∑ i, p i * pairSquare z i

private def expGapKernel {ι : Type*} [Fintype ι] (p : ι → ℝ) (u : ℝ × ((ι × Fin 2) → ℝ)) :=
  (∑ i, p i * Real.exp (-u.1 * pairSquare u.2 i) - Real.exp (-u.1 * pairEnergy p u.2)) / u.1^2

private theorem expGapKernel_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (s : ℝ) (z : (ι × Fin 2) → ℝ) :
    0 ≤ expGapKernel p (s, z) :=
  div_nonneg (exponential_jensen_gap_nonneg p (pairSquare z) hp hs s) (sq_nonneg s)

private theorem coordinate_exp_integrable {ι : Type*} [Fintype ι] (i : ι) (s : ℝ) (hs' : 0 ≤ s) :
    Integrable (fun z ↦ Real.exp (-s * pairSquare z i)) (pairGaussian ι) := by
  apply integrable_exp_nonpos (pairGaussian ι) _ (by dsimp [pairSquare]; fun_prop)
  intro z
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs') (pairSquare_nonneg z i)

private theorem pairEnergy_exp_integrable {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (s : ℝ) (hs' : 0 ≤ s) :
    Integrable (fun z ↦ Real.exp (-s * pairEnergy p z)) (pairGaussian ι) := by
  apply integrable_exp_nonpos (pairGaussian ι) _ (by dsimp [pairEnergy, pairSquare]; fun_prop)
  intro z
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs')
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (pairSquare_nonneg z i)

private theorem expGapKernel_slice_integrable {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (s : ℝ) (hs' : 0 ≤ s) :
    Integrable (fun z ↦ expGapKernel p (s, z)) (pairGaussian ι) :=
  ((integrable_finsetSum Finset.univ
    (fun i _ ↦ (coordinate_exp_integrable i s hs').const_mul (p i))).sub
    (pairEnergy_exp_integrable p hp s hs')).div_const (s ^ 2)

private theorem expGapKernel_mean {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (s : ℝ) (hs' : 0 ≤ s) :
    (∫ z, expGapKernel p (s, z) ∂pairGaussian ι) =
      ((1+s)⁻¹ - ∏ i, (1+s*p i)⁻¹) / s^2 := by
  classical
  dsimp only [expGapKernel]
  rw [integral_div, integral_sub
    (integrable_finsetSum Finset.univ
      (fun i _ ↦ (coordinate_exp_integrable i s hs').const_mul (p i)))
    (pairEnergy_exp_integrable p hp s hs'),
    integral_finsetSum Finset.univ (fun i _ ↦ (coordinate_exp_integrable i s hs').const_mul (p i))]
  have heq : ∀ i, (∫ z : (ι × Fin 2) → ℝ,
      p i * Real.exp (-s * pairSquare z i) ∂pairGaussian ι) = p i * (1+s)⁻¹ := by
    intro i
    rw [integral_const_mul, coordinate_gaussian_laplace i s hs']
  simp_rw [heq]
  unfold pairEnergy
  rw [weighted_gaussian_laplace p hp s hs', ← Finset.sum_mul, hs, one_mul]

/-- Diagonal subentropy equals the expected finite entropy Jensen gap of
independent squared Gaussian coordinate pairs. The gap itself is integrable;
no exchange of two nonintegrable entropy terms is used. -/
theorem diagonal_subentropy_gaussian_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    let γ := Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)
    let X := fun (z : (ι × Fin 2) → ℝ) (i : ι) ↦ ((z (i,0))^2 + (z (i,1))^2)/2
    let a := fun z ↦ ∑ i, p i * X z i
    Integrable (fun z ↦ Real.negMulLog (a z) - ∑ i, p i * Real.negMulLog (X z i)) γ ∧
      matrixSubentropy (diagonal (fun i ↦ (p i : ℂ))) =
        ∫ z, (Real.negMulLog (a z) - ∑ i, p i * Real.negMulLog (X z i)) ∂γ := by
  classical
  let γ := pairGaussian ι
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let G := fun z ↦ Real.negMulLog (pairEnergy p z) - ∑ i, p i * Real.negMulLog (pairSquare z i)
  let f := expGapKernel p
  -- Identify the Gaussian measure and the entropy gap in the statement with their named forms.
  change Integrable G γ ∧ matrixSubentropy (diagonal (fun i ↦ (p i : ℂ))) = ∫ z, G z ∂γ
  have hk := reciprocal_kernel_integral p hp hs
  have hprod : Integrable f (ν.prod γ) := by
    have hf : Measurable f := by
      unfold f expGapKernel pairEnergy pairSquare
      fun_prop
    refine (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
      exact expGapKernel_slice_integrable p hp s hs'.le
    · refine hk.1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
      have heq : (∫ z, ‖f (s,z)‖ ∂γ) = ∫ z, f (s,z) ∂γ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z ↦
          Real.norm_of_nonneg (expGapKernel_nonneg p hp hs s z)
      rw [heq, expGapKernel_mean p hp hs s hs'.le]
  have hcongr : (fun z ↦ ∫ s, f (s,z) ∂ν) =ᵐ[γ] G := by
    apply Filter.Eventually.of_forall
    intro z
    have h := (entropy_jensen_laplace p (pairSquare z) hp hs (pairSquare_nonneg z)).2
    dsimp only [ν, f, expGapKernel, pairEnergy]
    rw [h]
    dsimp only [G, pairEnergy, Real.negMulLog]
    simp_rw [neg_mul, mul_neg, Finset.sum_neg_distrib]
    ring
  refine ⟨hprod.integral_prod_right.congr hcongr, ?_⟩
  rw [← integral_congr_ae hcongr]
  calc
    matrixSubentropy (diagonal (fun i ↦ (p i : ℂ))) =
        ∫ s, ((1+s)⁻¹ - ∏ i, (1+s*p i)⁻¹) / s^2 ∂ν := hk.2.symm
    _ = ∫ s, ∫ z, f (s,z) ∂γ ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
      exact (expGapKernel_mean p hp hs s hs'.le).symm
    _ = _ := integral_integral_swap hprod

private theorem abs_entropy_bound (u : ℝ) (hu : 0 ≤ u) :
    |Real.negMulLog u| ≤ 1 + u^2 := by
  rcases le_total u 1 with hsmall | hlarge
  · rw [abs_of_nonneg (Real.negMulLog_nonneg hu hsmall)]
    have h := Real.negMulLog_le_one_sub_self hu
    nlinarith [sq_nonneg u]
  · have hup : 0 < u := lt_of_lt_of_le zero_lt_one hlarge
    have hlog : 0 ≤ Real.log u := Real.log_nonneg hlarge
    have hneg : Real.negMulLog u ≤ 0 := by
      simp only [Real.negMulLog]
      simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hu hlog)
    rw [abs_of_nonpos hneg]
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hup) hu
    simp only [Real.negMulLog] at *
    nlinarith

/-- The entropy of one squared complex Gaussian coordinate is absolutely integrable.
The real and imaginary coordinates are independent standard real Gaussians. -/
private theorem integrable_gaussian_pair_entropy {ι : Type*} [Fintype ι] (i : ι) :
    Integrable (fun z : (ι × Fin 2) → ℝ ↦
      Real.negMulLog (((z (i,0))^2 + (z (i,1))^2) / 2))
        (Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)) := by
  have hm : Integrable (fun x : ℝ ↦ ‖x‖^4) (gaussianReal 0 1) := by
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) (4 : NNReal)).integrable_norm_pow
      (by norm_num : (4 : ℕ) ≠ 0)
  have hfour (j : ι × Fin 2) :
      Integrable (fun z : (ι × Fin 2) → ℝ ↦ (z j)^4)
        (Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)) := by
    have h := integrable_comp_eval (μ := fun _ : ι × Fin 2 ↦ gaussianReal 0 1)
      (i := j) hm
    have habs : Integrable (fun z : (ι × Fin 2) → ℝ ↦ |(z j)^4|)
        (Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)) := by
      simpa only [Real.norm_eq_abs, pow_abs] using h
    exact habs.congr (Filter.Eventually.of_forall fun z ↦ abs_of_nonneg (by positivity))
  refine ((integrable_const (1 : ℝ)).add ((hfour (i,0)).add (hfour (i,1)))).mono'
    (by fun_prop) ?_
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs]
  -- Evaluate the fourth-moment bound at the two real coordinates of this Gaussian pair.
  change |Real.negMulLog (((z (i,0))^2 + (z (i,1))^2)/2)| ≤
    1 + ((z (i,0))^4 + (z (i,1))^4)
  have hu : 0 ≤ ((z (i,0))^2 + (z (i,1))^2) / 2 := by positivity
  have h := abs_entropy_bound _ hu
  have hsq := sq_nonneg ((z (i,0))^2 - (z (i,1))^2)
  nlinarith

private theorem coordinate_entropy_exchangeable {ι : Type*} [Fintype ι]
    (i j : ι) :
    (∫ z : (ι × Fin 2) → ℝ,
      Real.negMulLog (((z (i,0))^2 + (z (i,1))^2)/2)
        ∂Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)) =
    (∫ z : (ι × Fin 2) → ℝ,
      Real.negMulLog (((z (j,0))^2 + (z (j,1))^2)/2)
        ∂Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)) := by
  classical
  let e : (ι × Fin 2) ≃ (ι × Fin 2) :=
    Equiv.prodCongr (Equiv.swap i j) (Equiv.refl (Fin 2))
  have h := (measurePreserving_piCongrLeft
    (fun _ : ι × Fin 2 ↦ gaussianReal 0 1) e).integral_comp'
    (fun z ↦ Real.negMulLog (((z (i,0))^2 + (z (i,1))^2)/2))
  simpa [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, e] using h.symm

/-- In a fixed finite dimension, diagonal subentropy is the expected entropy
of the Gaussian quadratic form minus the entropy expectation of any one
coordinate. The quadratic-form entropy is integrable, including at zero weights. -/
theorem diagonal_subentropy_gaussian_entropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (i₀ : ι) :
    let γ := Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)
    let X := fun (z : (ι × Fin 2) → ℝ) (i : ι) ↦ ((z (i,0))^2 + (z (i,1))^2)/2
    let a := fun z ↦ ∑ i, p i * X z i
    Integrable (fun z ↦ Real.negMulLog (a z)) γ ∧
      matrixSubentropy (diagonal (fun i ↦ (p i : ℂ))) =
        (∫ z, Real.negMulLog (a z) ∂γ) - (∫ z, Real.negMulLog (X z i₀) ∂γ) := by
  classical
  let γ := Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)
  let X := fun (z : (ι × Fin 2) → ℝ) (i : ι) ↦ ((z (i,0))^2 + (z (i,1))^2)/2
  let a := fun z ↦ ∑ i, p i * X z i
  have hg := diagonal_subentropy_gaussian_gap p hp hs
  have hb : Integrable (fun z ↦ ∑ i, p i * Real.negMulLog (X z i)) γ :=
    integrable_finsetSum Finset.univ
      (fun i _ ↦ (integrable_gaussian_pair_entropy i).const_mul (p i))
  have ha : Integrable (fun z ↦ Real.negMulLog (a z)) γ := by
    refine (hg.1.add hb).congr ?_
    exact Filter.Eventually.of_forall fun z ↦ sub_add_cancel _ _
  have hbaseline : (∫ z, ∑ i, p i * Real.negMulLog (X z i) ∂γ) =
      ∫ z, Real.negMulLog (X z i₀) ∂γ := by
    rw [integral_finsetSum Finset.univ
      (fun i _ ↦ (integrable_gaussian_pair_entropy i).const_mul (p i))]
    calc
      ∑ i, (∫ z, p i * Real.negMulLog (X z i) ∂γ) =
          ∑ i, p i * (∫ z, Real.negMulLog (X z i₀) ∂γ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_const_mul]
        exact congrArg (fun r ↦ p i*r) (coordinate_entropy_exchangeable i i₀)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  refine ⟨ha, ?_⟩
  rw [hg.2, integral_sub ha hb, hbaseline]

end Papers.arxiv_2611_30220.Representations
