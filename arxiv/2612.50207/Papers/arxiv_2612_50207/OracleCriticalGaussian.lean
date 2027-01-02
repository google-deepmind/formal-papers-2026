/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalPosteriorExperiment
public import Papers.arxiv_2612_50207.PosteriorGaussianInnovations
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic

/-! # Simulating a weaker spherical Gaussian signal with independent noise -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory SphericalDesign

private theorem gaussian_sum_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    MeasurePreserving (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 + z.2)
      ((multivariateGaussian 0 A).prod (multivariateGaussian 0 B))
      (multivariateGaussian 0 (A+B)) := by
  refine ⟨by fun_prop, Measure.ext_of_charFun ?_⟩
  rw [charFun_map_add_prod_eq_mul]
  funext t
  simp only [Pi.mul_apply, charFun_multivariateGaussian hA, charFun_multivariateGaussian hB,
    charFun_multivariateGaussian (hA.add hB), inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub, ← Complex.exp_add, add_mulVec, dotProduct_add, Complex.ofReal_add]
  congr 1
  ring

variable {p q : ℕ}
local notation "I" => Fin (p+1) ⊕ Fin (q+1)
local notation "E" => EuclideanSpace ℝ I
/-- Multipliers for the original observations in the Gaussian comparison. -/
def sphericalDegradeRetained (a : ℝ) : I → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ a)
/-- Multipliers for the independent noise added to the second view. -/
def sphericalDegradeAdded (b : ℝ) : I → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ b)

private theorem degraded_covariance (u : Fin (p+1) → ℝ) (v : Fin (q+1) → ℝ)
    {a b s r : ℝ} (har : a*s = r) (hab : a^2+b^2 = 1) :
    let D := diagonal (sphericalDegradeRetained (p := p) (q := q) a)
    let N := diagonal (sphericalDegradeAdded (p := p) (q := q) b)
    Dᵀ * covariance s u v * D + Nᵀ * (1 : Matrix I I ℝ) * N = covariance r u v := by
  dsimp only
  rw [diagonal_transpose, diagonal_transpose, Matrix.mul_one]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  all_goals simp [Matrix.add_apply, mul_diagonal, diagonal_mul, SphericalDesign.covariance, sphericalDegradeRetained, sphericalDegradeAdded,
    diagonal_apply, vecMulVec_apply, Matrix.one_apply, smul_eq_mul]
  all_goals first
    | split_ifs <;> simp_all [sq]
    | linear_combination u _ * v _ * har

/-- A single noise row is independent of the data. Its X coordinates have
zero coefficient, so the transformation retains the observed X view. -/
noncomputable def sphericalDegradeRow (a b : ℝ) (z d : E) : E :=
  toEuclideanCLM (𝕜 := ℝ) (diagonal (sphericalDegradeAdded b))ᵀ z +
    toEuclideanCLM (𝕜 := ℝ) (diagonal (sphericalDegradeRetained a))ᵀ d

/-- The two coordinates of the transformation in Appendix A.1. -/
theorem sphericalDegradeRow_apply (a b : ℝ) (z d : E) :
    (∀ j, sphericalDegradeRow a b z d (.inl j) = d (.inl j)) ∧
    ∀ j, sphericalDegradeRow a b z d (.inr j) = a*d (.inr j) + b*z (.inr j) := by
  constructor <;> intro j <;>
    simp [sphericalDegradeRow, ofLp_toEuclideanCLM, diagonal_transpose, mulVec_diagonal,
      sphericalDegradeAdded, sphericalDegradeRetained, add_comm]

theorem measurable_sphericalDegradeRow (a b : ℝ) :
    Measurable (fun z : E × E ↦ sphericalDegradeRow a b z.1 z.2) := by
  unfold sphericalDegradeRow
  fun_prop

/-- Independently generated standard Gaussian noise transforms the joint law
of one observed pair from signal s to signal r. -/
theorem sphericalDegradeRow_measurePreserving (θ : SphericalParameters p q)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hrs : r ≤ s) (hs₁ : s ≤ 1) :
    MeasurePreserving (fun z : E × E ↦ sphericalDegradeRow (r/s)
        (Real.sqrt (1-(r/s)^2)) z.1 z.2)
      ((multivariateGaussian 0 (1 : Matrix I I ℝ)).prod
        (multivariateGaussian 0 (covariance s θ.1.val θ.2.val)))
      (multivariateGaussian 0 (covariance r θ.1.val θ.2.val)) := by
  let a := r/s
  let b := Real.sqrt (1-a^2)
  let D := diagonal (sphericalDegradeRetained (p := p) (q := q) a)
  let N := diagonal (sphericalDegradeAdded (p := p) (q := q) b)
  let S := covariance s θ.1.val θ.2.val
  have hS : S.PosSemidef := posterior_spherical_covariance_posSemidef _ _ _
    (mem_sphere_zero_iff_norm.mp θ.1.property) (mem_sphere_zero_iff_norm.mp θ.2.property)
    (by rwa [abs_of_pos hs])
  have ha : |a| ≤ 1 := by rw [abs_of_nonneg (div_nonneg hr hs.le)]; exact (div_le_one hs).2 hrs
  have hab : a^2+b^2 = 1 := by
    have h := Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).2 ha))
    dsimp only [b]; linarith
  have hN := measurePreserving_gaussian_transpose N 0 1 PosSemidef.one
  have hD := measurePreserving_gaussian_transpose D 0 S hS
  simp only [map_zero] at hN hD
  have hA := (PosSemidef.one (n := I) (R := ℝ)).conjTranspose_mul_mul_same N
  have hB := hS.conjTranspose_mul_mul_same D
  rw [conjTranspose_eq_transpose_of_trivial] at hA hB
  have h := (gaussian_sum_law hA hB).comp (hN.prod hD)
  rw [add_comm (Nᵀ * 1 * N), degraded_covariance _ _ (div_mul_cancel₀ r hs.ne') hab] at h
  exact h

/-- Fresh standard Gaussian rows used as an independent random seed. -/
noncomputable def sphericalNoiseLaw (n p q : ℕ) : Measure (SphericalSample n p q) :=
  Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin (p+1) ⊕ Fin (q+1)) _ ℝ)

instance (n p q : ℕ) : IsProbabilityMeasure (sphericalNoiseLaw n p q) := by
  unfold sphericalNoiseLaw
  infer_instance

private theorem simulate_independent_rows {V : Type*} [MeasurableSpace V]
    (n : ℕ) (μ ν ξ : Measure V) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ]
    (T : V × V → V) (hT : MeasurePreserving T (μ.prod ν) ξ) :
    MeasurePreserving (fun z : (Fin n → V) × (Fin n → V) ↦ fun i ↦ T (z.1 i,z.2 i))
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν))
      (Measure.pi fun _ : Fin n ↦ ξ) := by
  have rows := measurePreserving_pi (α := fun _ : Fin n ↦ V × V) (β := fun _ : Fin n ↦ V)
    (fun _ ↦ μ.prod ν) (fun _ ↦ ξ) (f := fun _ ↦ T) (fun _ ↦ hT)
  exact rows.comp (measurePreserving_arrowProdEquivProdArrow V V (Fin n) (fun _ ↦ μ) (fun _ ↦ ν)).symm

attribute [local irreducible] multivariateGaussian sphericalDegradeRow SphericalDesign.covariance

/-- At every fixed orientation the rowwise transformation has exactly the
weaker sample law, for every finite sample size. -/
theorem spherical_degradation_sample_law (n : ℕ) (θ : SphericalParameters p q)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hrs : r ≤ s) (hs₁ : s ≤ 1) :
    MeasurePreserving (fun w : SphericalSample n p q × SphericalSample n p q ↦
      fun i ↦ sphericalDegradeRow (r/s) (Real.sqrt (1-(r/s)^2)) (w.1 i) (w.2 i))
      ((sphericalNoiseLaw n p q).prod (sphericalSamplingKernel n p q s θ))
      (sphericalSamplingKernel n p q r θ) := by
  rw [sphericalSamplingKernel_apply, sphericalSamplingKernel_apply]
  exact simulate_independent_rows n (multivariateGaussian 0 (1 : Matrix I I ℝ))
    (multivariateGaussian 0 (covariance s θ.1.val.ofLp θ.2.val.ofLp))
    (multivariateGaussian 0 (covariance r θ.1.val.ofLp θ.2.val.ofLp))
    _ (sphericalDegradeRow_measurePreserving θ hr hs hrs hs₁)

end Papers.arxiv_2612_50207
