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

public import Papers.arxiv_2612_42617.GaussianQuadraticFluctuation
public import Papers.arxiv_2612_42617.WhitenedCovariance
public import Papers.arxiv_2612_42617.RotationResponseKL
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Exact second moment of a centered Gaussian sample covariance

Polarization of the Gaussian quadratic-form variance gives the four-coordinate
contraction. Independence of distinct rows then supplies the factor 1/n.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace ProbabilityTheory MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

private theorem gaussianCoordProduct_memLp (μ : Measure (Feature p)) [IsGaussian μ] (i j : Fin p) :
    MemLp (fun x : Feature p => x i * x j) 2 μ := by
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  exact (IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 4 (by norm_num)).mul
    (IsGaussian.memLp_dual μ (EuclideanSpace.proj j) 4 (by norm_num))

private theorem gaussianForm_memLp (μ : Measure (Feature p)) [IsGaussian μ] (A : Covariance p) :
    MemLp (quadraticLoss A) 2 μ := by
  have heq : quadraticLoss A = fun g => ∑ i, ∑ j, A i j * (g i * g j) := by
    funext g
    simp only [quadraticLoss, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
    (gaussianCoordProduct_memLp μ i j).const_mul _

/-- The covariance of two symmetric Gaussian quadratic forms is twice their
Frobenius inner product. -/
theorem covariance_quadraticLoss_stdGaussian {A C : Covariance p} (ha : A.IsHermitian)
    (hc : C.IsHermitian) : cov[quadraticLoss A, quadraticLoss C; stdGaussian (Feature p)] =
      2 * ∑ i, ∑ j, A i j * C i j := by
  let μ := stdGaussian (Feature p)
  have hv (D : Covariance p) (hd : D.IsHermitian) : Var[quadraticLoss D; μ] =
      2 * ∑ i, ∑ j, D i j ^ 2 := by
    rw [variance_eq_integral (gaussianForm_memLp μ D).aemeasurable,
      integral_quadraticLoss_stdGaussian]
    exact integral_sq_quadraticLoss_sub_trace hd
  have hadd : quadraticLoss (A+C) = quadraticLoss A + quadraticLoss C := by
    funext g
    simp [quadraticLoss, add_mulVec, dotProduct_add]
  have h := hv (A+C) (ha.add hc)
  rw [hadd, variance_add (gaussianForm_memLp μ A) (gaussianForm_memLp μ C), hv A ha, hv C hc] at h
  simp only [Matrix.add_apply, add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc] at h
  change cov[quadraticLoss A, quadraticLoss C; μ] = _
  linarith

private def dyad (u v : Response p) : Covariance p := vecMulVec u v + vecMulVec v u

private theorem dyad_hermitian (u v : Response p) : (dyad u v).IsHermitian := by
  ext i j
  simp only [dyad, conjTranspose_apply, Matrix.add_apply, vecMulVec_apply, star_trivial]
  ring

private theorem form_dyad (u v : Response p) (g : Feature p) :
    quadraticLoss (dyad u v) g = 2 * ((u ⬝ᵥ g.ofLp) * (v ⬝ᵥ g.ofLp)) := by
  simp only [quadraticLoss, dyad, add_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [dotProduct_comm g.ofLp u, dotProduct_comm g.ofLp v]
  ring

private theorem sum_vecMulVec_product (u v w z : Response p) :
    ∑ i, ∑ j, (u i * v j) * (w i * z j) = (u ⬝ᵥ w) * (v ⬝ᵥ z) := by
  unfold dotProduct
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem covariance_gaussian_projections (u v w z : Response p) :
    cov[fun g : Feature p => (u ⬝ᵥ g.ofLp) * (v ⬝ᵥ g.ofLp),
      fun g => (w ⬝ᵥ g.ofLp) * (z ⬝ᵥ g.ofLp); stdGaussian (Feature p)] =
        (u ⬝ᵥ w)*(v ⬝ᵥ z) + (u ⬝ᵥ z)*(v ⬝ᵥ w) := by
  have h := covariance_quadraticLoss_stdGaussian (dyad_hermitian u v) (dyad_hermitian w z)
  have he (a b : Response p) : quadraticLoss (dyad a b) =
      fun g => 2 * ((a ⬝ᵥ g.ofLp) * (b ⬝ᵥ g.ofLp)) := funext (form_dyad a b)
  rw [he u v, he w z, covariance_const_mul_left, covariance_const_mul_right] at h
  simp only [dyad, Matrix.add_apply, vecMulVec_apply, add_mul, mul_add, Finset.sum_add_distrib,
    sum_vecMulVec_product] at h
  linarith

/-- The centered fourth moment of coordinates of one N(0,B) row, allowing
singular B. -/
theorem covariance_gaussianCoordProducts {B : Covariance p} (hB : B.PosSemidef) (i j k l : Fin p) :
    cov[fun x : Feature p => x i * x j, fun x => x k * x l; multivariateGaussian 0 B] =
      B i k * B j l + B i l * B j k := by
  let T := CFC.sqrt B
  have hT : Tᵀ=T := (CFC.sqrt_nonneg B).posSemidef.isHermitian.isSymm.eq
  have hdot (a b : Fin p) : T a ⬝ᵥ T b = B a b := by
    change (T*Tᵀ) a b = _
    rw [hT, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  let f := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) T
  have hmap : multivariateGaussian 0 B = (stdGaussian (Feature p)).map f := by
    simp [multivariateGaussian, f, T]
  rw [hmap, covariance_map_fun (by fun_prop) (by fun_prop) f.continuous.measurable.aemeasurable]
  change cov[fun g : Feature p => (T i ⬝ᵥ g.ofLp)*(T j ⬝ᵥ g.ofLp),
    fun g => (T k ⬝ᵥ g.ofLp)*(T l ⬝ᵥ g.ofLp); stdGaussian (Feature p)] = _
  rw [covariance_gaussian_projections, hdot, hdot, hdot, hdot]

private theorem coordProduct_mean {B : Covariance p} (hB : B.PosSemidef) (i j : Fin p) :
    (∫ x : Feature p, x i * x j ∂multivariateGaussian 0 B) = B i j := by
  let ν := multivariateGaussian (0 : Feature p) B
  have h₂ (a : Fin p) : MemLp (fun x : Feature p => x a) 2 ν :=
    IsGaussian.memLp_dual ν (EuclideanSpace.proj a) 2 (by simp)
  have hmean (a : Fin p) : (∫ x : Feature p, x a ∂ν) = 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (μ :=
      ν) IsGaussian.integrable_fun_id
    simpa [ν] using h
  have h := covariance_eval_multivariateGaussian (μ := (0 : Feature p)) hB i j
  change cov[fun x : Feature p => x i, fun x => x j; ν] = B i j at h
  rw [covariance_eq_sub (h₂ i) (h₂ j), hmean, hmean, zero_mul, sub_zero] at h
  exact h

private theorem cov_sum_iid {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g) (hf₂ : MemLp f 2 ν) (hg₂ : MemLp g 2 ν) :
    cov[fun X : Fin n → E => ∑ r, f (X r), fun X => ∑ r, g (X r); Measure.pi (fun _ => ν)] =
      n * cov[f,g;ν] := by
  let ρ := Measure.pi (fun _ : Fin n => ν)
  have hcross (i j : Fin n) :
      cov[fun X : Fin n → E => f (X i), fun X => g (X j); ρ] = if i=j then cov[f,g;ν] else 0 := by
    split_ifs with hij
    · subst j
      have hi := measurePreserving_eval (fun _ : Fin n => ν) i
      rw [← covariance_map_fun hf.aestronglyMeasurable hg.aestronglyMeasurable
        hi.measurable.aemeasurable,
        hi.map_eq]
    · have hind := (iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => id)
          (fun _ => aemeasurable_id)).indepFun hij
      exact (hind.comp hf hg).covariance_eq_zero (hf₂.comp_measurePreserving
        (measurePreserving_eval _ i))
        (hg₂.comp_measurePreserving (measurePreserving_eval _ j))
  change cov[fun X : Fin n → E => ∑ r, f (X r), fun X => ∑ r, g (X r); ρ] = _
  rw [covariance_fun_sum_fun_sum (X := fun i (X : Fin n → E) => f (X i))
    (Y := fun i (X : Fin n → E) => g (X i))
    (fun i => hf₂.comp_measurePreserving (measurePreserving_eval _ i))
    (fun j => hg₂.comp_measurePreserving (measurePreserving_eval _ j))]
  change (∑ i : Fin n, ∑ j : Fin n,
    cov[fun X : Fin n → E => f (X i), fun X => g (X j); ρ]) = _
  simp [hcross]

private theorem sampleCovariance_entry (X : Design n p) (i j : Fin p) :
    sampleCovariance X i j = (n:ℝ)⁻¹ * ∑ r, X r i * X r j := rfl

private theorem sampleCovariance_memLp (B : Covariance p) (i j : Fin p) :
    MemLp (fun X : Design n p => sampleCovariance X i j) 2 (gaussianRows n B) := by
  simp only [sampleCovariance_entry]
  exact (memLp_finsetSum Finset.univ (f := fun r (X : Design n p) => X r i * X r j) fun r _ =>
    (gaussianCoordProduct_memLp (multivariateGaussian 0 B) i j).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => multivariateGaussian 0 B) r)).const_mul _

private theorem sampleCovariance_mean (hn : 0 < n) {B : Covariance p} (hB :
    B.PosSemidef) (i j : Fin p) :
    (∫ X, sampleCovariance X i j ∂gaussianRows n B) = B i j := by
  let ν := multivariateGaussian (0 : Feature p) B
  let ρ := gaussianRows n B
  let f := fun x : Feature p => x i * x j
  have hr (r : Fin n) : Integrable (fun X : Design n p => f (X r)) ρ :=
    ((gaussianCoordProduct_memLp ν i j).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => ν) r)).integrable (by norm_num)
  have hval (r : Fin n) : (∫ X : Design n p, f (X r) ∂ρ) = B i j := by
    have h := (measurePreserving_eval (fun _ : Fin n => ν) r).hasLaw.integral_comp
      (f := f) (gaussianCoordProduct_memLp ν i j).aestronglyMeasurable
    exact h.trans (coordProduct_mean hB i j)
  change (∫ X : Design n p, (n:ℝ)⁻¹ * ∑ r, f (X r) ∂ρ) = _
  rw [integral_const_mul, integral_finsetSum _ fun r _ => hr r]
  simp [hval, hn.ne']

/-- Covariances of the entries of the sample covariance, including the
normalization for the number of independent rows. -/
theorem centeredSampleCovariance_entry_moment (hn : 0 < n) {B : Covariance p} (hB : B.PosSemidef)
    (i j k l : Fin p) :
    (∫ X, (sampleCovariance X-B) i j * (sampleCovariance X-B) k l ∂gaussianRows n B) =
      (n:ℝ)⁻¹ * (B i k*B j l + B i l*B j k) := by
  let ν := multivariateGaussian (0 : Feature p) B
  let ρ := gaussianRows n B
  let f := fun x : Feature p => x i*x j
  let g := fun x : Feature p => x k*x l
  have hmean := sampleCovariance_mean hn hB
  change (∫ X, (sampleCovariance X i j - B i j)*(sampleCovariance X k l - B k l) ∂ρ) = _
  rw [← hmean i j, ← hmean k l]
  change cov[fun X => sampleCovariance X i j, fun X => sampleCovariance X k l; ρ] = _
  change cov[fun X : Design n p => (n:ℝ)⁻¹ * ∑ r, f (X r),
    fun X => (n:ℝ)⁻¹ * ∑ r, g (X r); ρ] = _
  have hsum : cov[fun X : Design n p => ∑ r, f (X r), fun X => ∑ r, g (X r); ρ] = n * cov[f,g;ν] :=
    cov_sum_iid ν (f := f) (g := g) (by dsimp [f]; fun_prop) (by dsimp [g]; fun_prop)
      (gaussianCoordProduct_memLp ν i j) (gaussianCoordProduct_memLp ν k l)
  have hval : cov[f,g;ν] = B i k*B j l + B i l*B j k := covariance_gaussianCoordProducts hB i j k l
  rw [covariance_const_mul_left, covariance_const_mul_right, hsum, hval]
  field_simp

private theorem matrixSandwich_entry (D A : Covariance p) (i l : Fin p) :
    (D*A*D) i l = ∑ j, ∑ k, A j k * (D i j * D k l) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem integrable_matrix_of_entries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Covariance p} (hf : ∀ i j, Integrable (fun x => f x i j) μ) : Integrable f μ := by
  have heq : f = fun x => ∑ i, ∑ j, f x i j • Matrix.single i j (1 : ℝ) := by
    funext x
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single (f x)
  rw [heq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hf i j).smul_const _

/-- Exact matrix fourth-order calculation for iid rows N(0,B). The sample
size is positive and B may have a nontrivial null space. -/
theorem gaussianSampleCovariance_sandwich (hn : 0 < n) {B A : Covariance p}
    (hB : B.PosSemidef) (hA : A.IsHermitian) :
    let Δ := fun X : Design n p => sampleCovariance X - B
    Integrable (fun X => Δ X*A*Δ X) (gaussianRows n B) ∧
    (∫ X, Δ X*A*Δ X ∂gaussianRows n B) =
      (n:ℝ)⁻¹ • (B*A*B + (B*A).trace • B) := by
  let Δ := fun X : Design n p => sampleCovariance X-B
  let ρ := gaussianRows n B
  have hΔ (i j : Fin p) : MemLp (fun X => Δ X i j) 2 ρ :=
    (sampleCovariance_memLp (n := n) B i j).sub (memLp_const _)
  let F := fun X => Δ X*A*Δ X
  let u (i j k l : Fin p) (X : Design n p) := A j k * (Δ X i j * Δ X k l)
  have hu (i j k l) : Integrable (u i j k l) ρ := ((hΔ i j).integrable_mul (hΔ k l)).const_mul _
  have he (i l : Fin p) : (fun X => F X i l) = fun X => ∑ j, ∑ k, u i j k l X :=
    funext fun _ => matrixSandwich_entry ..
  have hF : Integrable F ρ := by
    apply integrable_matrix_of_entries
    intro i l
    rw [he]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hu i j k l
  refine ⟨hF, ?_⟩
  change (∫ X, F X ∂ρ) = _
  ext i l
  let entry := (Matrix.entryLinearMap ℝ ℝ i l).toContinuousLinearMap
  have hEntry : (∫ X, F X ∂ρ) i l = ∫ X, F X i l ∂ρ := (entry.integral_comp_comm hF).symm
  rw [hEntry, he, integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hu i j k l)]
  simp_rw [integral_finsetSum _ (fun k _ => hu _ _ k _), u, integral_const_mul]
  have hval (j k : Fin p) : (∫ X, Δ X i j * Δ X k l ∂ρ) =
      (n:ℝ)⁻¹ * (B i k * B j l + B i l * B j k) :=
        centeredSampleCovariance_entry_moment hn hB i j k l
  simp_rw [hval]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply,
    mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [hA.isSymm.apply j k]; ring
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [hA.isSymm.apply j k]; ring

/-- Lemma E.5. Here K is the population covariance and A is the symmetric test matrix. -/
theorem regularizedDeviation_sandwich_moment (hn : 0 < n) {K A : Covariance p}
    (hK : K.PosSemidef) (hA : A.IsHermitian) (r : ℝ) :
    let B := whitenedPopulation K r
    let Δ := regularizedDeviation (n := n) K r
    Integrable (fun X => Δ X*A*Δ X) (gaussianRows n K) ∧
    (∫ X, Δ X*A*Δ X ∂gaussianRows n K) = (n:ℝ)⁻¹ • (B*A*B + (B*A).trace • B) := by
  let B := whitenedPopulation K r
  let T := transformRows (n := n) (regularizedWhitener K r)
  let f := fun X : Design n p => (sampleCovariance X-B)*A*(sampleCovariance X-B)
  have hT : Measurable T := (continuous_transformRows _).measurable
  have hpush : (gaussianRows n K).map T = gaussianRows n B := gaussianRows_map_whitener n hK r
  have hf : Measurable f :=
    ((continuous_sampleCovariance.sub continuous_const).matrix_mul continuous_const
      |>.matrix_mul (continuous_sampleCovariance.sub continuous_const)).measurable
  have hchange : (fun X : Design n p => regularizedDeviation K r X *
    A * regularizedDeviation K r X) =
      f ∘ T := by
    funext X
    rw [regularizedDeviation_eq_centered]
    rfl
  obtain ⟨hint, hval⟩ := gaussianSampleCovariance_sandwich hn
    (whitenedPopulation_posSemidef hK r) hA
  change Integrable _ _ ∧ (∫ X, regularizedDeviation K r X*A*regularizedDeviation
    K r X ∂gaussianRows n K) = _
  rw [hchange]
  refine ⟨?_, ?_⟩
  · apply (integrable_map_measure hf.aestronglyMeasurable hT.aemeasurable).mp
    rw [hpush]
    exact hint
  · exact ((show HasLaw T (gaussianRows n B) (gaussianRows n K) from
      ⟨hT.aemeasurable,hpush⟩).integral_comp hf.aestronglyMeasurable).trans hval

private theorem quadraticLoss_conjugate_moment (C U : Covariance p) (w : Feature p) :
    quadraticLoss (Uᵀ*C*U) w = quadraticLoss C (rotateFeature U w) := by
  simp only [quadraticLoss, rotateFeature, WithLp.ofLp_toLp]
  rw [← mulVec_mulVec _ (Uᵀ*C), ← mulVec_mulVec _ Uᵀ, dotProduct_mulVec, vecMul_transpose]

/-- Exact weighted directional fluctuation. Taking U=Lʳ and w=Lˢz gives
each linear word in the iterated-resolvent argument. -/
theorem regularizedDeviation_projected_moment (hn : 0 < n) {K : Covariance p}
    (hK : K.PosSemidef) (r : ℝ) (U : Covariance p) (w : Feature p) :
    let B := whitenedPopulation K r
    let C := Uᵀ*B*U
    (∫ X, quadraticLoss B (rotateFeature U (rotateFeature (regularizedDeviation
      K r X) w)) ∂gaussianRows n K) =
      (n:ℝ)⁻¹ * quadraticLoss (B*C*B + (B*C).trace • B) w := by
  let B := whitenedPopulation K r
  let C := Uᵀ*B*U
  let Δ := regularizedDeviation (n := n) K r
  have hC : C.IsHermitian := by
    simpa only [C, conjTranspose_eq_transpose_of_trivial] using
      ((whitenedPopulation_posSemidef hK r).conjTranspose_mul_mul_same U).isHermitian
  obtain ⟨hi, hv⟩ := regularizedDeviation_sandwich_moment hn hK hC r
  let φ : Covariance p →ₗ[ℝ] ℝ :=
    { toFun := fun D => quadraticLoss D w
      map_add' := fun D F => by simp [quadraticLoss, add_mulVec, dotProduct_add]
      map_smul' := fun c D => by simp [quadraticLoss, smul_mulVec, dotProduct_smul] }
  let ψ := φ.toContinuousLinearMap
  have heq (X : Design n p) : quadraticLoss B (rotateFeature U (rotateFeature (Δ X) w)) =
      ψ (Δ X*C*Δ X) := by
    change _ = quadraticLoss (Δ X*C*Δ X) w
    rw [← quadraticLoss_conjugate_moment, ← quadraticLoss_conjugate_moment,
      (regularizedDeviation_isHermitian X hK r).isSymm.eq]
  change (∫ X, quadraticLoss B (rotateFeature U (rotateFeature (Δ X) w)) ∂gaussianRows n K) = _
  simp_rw [heq]
  rw [ψ.integral_comp_comm hi, hv, map_smul]
  rfl

/-- Isserlis' formula in the uncentered form used in the proof of Lemma E.5
and in the known covariance calculation. The test matrix K can be indefinite. -/
theorem gaussian_outerProduct_fourthMoment {B K : Covariance p}
    (hB : B.PosSemidef) (hK : K.IsHermitian) :
    let Y := fun y : Feature p => vecMulVec y.ofLp y.ofLp
    let μ := multivariateGaussian (0 : Feature p) B
    Integrable (fun y => Y y * K * Y y) μ ∧
    (∫ y, Y y * K * Y y ∂μ) = (B*K).trace • B + (2:ℝ) • (B*K*B) := by
  intro Y μ
  let D := fun y => Y y - B
  have hi : Integrable D μ := by
    apply integrable_matrix_of_entries
    intro i j
    exact ((gaussianCoordProduct_memLp μ i j).integrable (by norm_num)).sub (integrable_const _)
  have hm : (∫ y, D y ∂μ) = 0 := by
    ext i j
    let e := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    change e (∫ y, D y ∂μ) = 0
    rw [← e.integral_comp_comm hi]
    change (∫ y : Feature p, y i * y j - B i j ∂μ) = 0
    rw [integral_sub ((gaussianCoordProduct_memLp μ i j).integrable (by norm_num))
      (integrable_const _), coordProduct_mean hB]
    simp
  -- For one row the sample covariance is exactly its outer product.
  let F := fun y => D y * K * D y
  have hF : AEStronglyMeasurable F μ :=
    ((hi.aestronglyMeasurable.mul aestronglyMeasurable_const).mul hi.aestronglyMeasurable)
  have hrow := measurePreserving_eval (fun _ : Fin 1 => μ) 0
  have hcov (X : Design 1 p) : sampleCovariance X = Y (X 0) := by
    ext i j
    simp [sampleCovariance_entry, Y, vecMulVec_apply]
  obtain ⟨hInt, hVal⟩ := gaussianSampleCovariance_sandwich (n := 1) (by decide) hB hK
  simp only [hcov, Nat.cast_one, inv_one, one_smul] at hInt hVal
  have hint : Integrable F μ := (hrow.integrable_comp hF).mp hInt
  have hval : (∫ y, F y ∂μ) = B*K*B + (B*K).trace • B :=
    (hrow.hasLaw.integral_comp hF).symm.trans hVal
  -- The two cross terms integrate to zero because D is centered.
  let T : Covariance p →ₗ[ℝ] Covariance p :=
    { toFun := fun A => A*K*B + B*K*A
      map_add' := fun A C => by simp only [Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun c A => by simp [smul_add] }
  let L := T.toContinuousLinearMap
  have he : (fun y => Y y * K * Y y) = fun y => F y + L (D y) + B*K*B := by
    funext y
    change Y y * K * Y y = D y*K*D y + (D y*K*B + B*K*D y) + B*K*B
    simp only [D, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  have hcross := L.integrable_comp hi
  have hsum : Integrable (fun y => F y + L (D y)) μ := hint.add hcross
  refine ⟨hsum.add (integrable_const _), ?_⟩
  rw [integral_add hsum (integrable_const (B*K*B)), integral_add hint hcross,
    L.integral_comp_comm hi, hm, map_zero, hval, integral_const, probReal_univ, one_smul, two_smul]
  abel

end Papers.arxiv_2612_42617
