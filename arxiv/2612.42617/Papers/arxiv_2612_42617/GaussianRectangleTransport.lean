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

public import Papers.arxiv_2612_42617.GaussianNet
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # Transposition and covariance transport for rectangular Gaussian designs -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Exchange sample and feature indices, retaining the Euclidean structure on each new row. -/
def transposeDesign (X : Design n p) : Design p n :=
  fun j => WithLp.toLp 2 (fun i => (X i).ofLp j)

@[fun_prop]
theorem continuous_transposeDesign : Continuous (transposeDesign (n := n) (p := p)) := by
  unfold transposeDesign
  fun_prop

theorem designMatrix_transposeDesign (X : Design n p) :
    designMatrix (transposeDesign X) = (designMatrix X)ᵀ := rfl

theorem norm_designMatrix_sq (hn : 0 < n) (X : Design n p) :
    ‖designMatrix X‖ ^ 2 = (n : ℝ) * ‖sampleCovariance X‖ := by
  rw [norm_sampleCovariance_eq_designNorm]
  field_simp

private def packGaussianEntries (x : Fin n × Fin p → ℝ) : Design n p :=
  fun i => WithLp.toLp 2 (fun j => x (i, j))

private theorem packGaussianEntries_preserving (n p : ℕ) :
    MeasurePreserving (packGaussianEntries (n := n) (p := p))
      (Measure.pi fun _ => gaussianReal 0 1) (gaussianRows n (1 : Covariance p)) := by
  let hcur := Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin p) => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at hcur
  have hpack : Measurable (fun x : Fin n → Fin p → ℝ => fun i => WithLp.toLp 2 (x i)) := by
    fun_prop
  constructor
  · unfold packGaussianEntries
    fun_prop
  · change (Measure.pi _).map ((fun x : Fin n → Fin p → ℝ => fun i => WithLp.toLp 2 (x i)) ∘
        (MeasurableEquiv.curry (Fin n) (Fin p) ℝ)) = _
    rw [← Measure.map_map hpack (MeasurableEquiv.measurable _), hcur,
      Measure.pi_map_pi (fun _ => (show Measurable (WithLp.toLp 2 (V :=
        Fin p → ℝ)) by fun_prop).aemeasurable)]
    simp only [gaussianRows, multivariateGaussian_zero_one, map_pi_eq_stdGaussian]

/-- Transposing iid standard normal entries gives iid standard Gaussian rows of the
opposite shape. -/
theorem gaussianRows_unit_map_transposeDesign (n p : ℕ) :
    (gaussianRows n (1 : Covariance p)).map transposeDesign =
      gaussianRows p (1 : Covariance n) := by
  let e := Equiv.prodComm (Fin n) (Fin p)
  let σ := MeasurableEquiv.piCongrLeft (fun _ : Fin p × Fin n => ℝ) e
  have hswap := measurePreserving_piCongrLeft (fun _ : Fin p × Fin n => gaussianReal 0 1) e
  have hpack := packGaussianEntries_preserving n p
  have hpack' := packGaussianEntries_preserving p n
  have heq : transposeDesign ∘ packGaussianEntries (n := n) (p := p) =
      packGaussianEntries (n := p) (p := n) ∘ σ := by
    funext x j
    ext i
    change x (i,j) = σ x (e (i,j))
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin p × Fin n => ℝ) e x (i,j)).symm
  rw [← hpack.map_eq, Measure.map_map continuous_transposeDesign.measurable hpack.measurable, heq]
  exact (hpack'.comp hswap).map_eq

/-- The covariance norms of a rectangle and its transpose differ only by their sample divisors. -/
theorem gaussianRows_unit_sampleCovariance_tail_transpose (hn : 0 < n) (hp : 0 < p) (t : ℝ) :
    gaussianRows n (1 : Covariance p) {X | t < ‖sampleCovariance X‖} =
      gaussianRows p (1 : Covariance n) {Y | ((n : ℝ) / p) * t < ‖sampleCovariance Y‖} := by
  rw [← gaussianRows_unit_map_transposeDesign n p,
    Measure.map_apply continuous_transposeDesign.measurable
    (measurableSet_lt measurable_const continuous_sampleCovariance.norm.measurable)]
  congr 1
  ext X
  change t < ‖sampleCovariance X‖ ↔ _ < ‖sampleCovariance (transposeDesign X)‖
  rw [norm_sampleCovariance_eq_designNorm, norm_sampleCovariance_eq_designNorm,
    designMatrix_transposeDesign, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [lt_div_iff₀ hn', lt_div_iff₀ hp']
  field_simp

/-- Congruence by the population covariance square root bounds the top sample eigenvalue. -/
theorem norm_sampleCovariance_transformRows_sqrt_le {B : Covariance p} (hB : B.PosSemidef)
    (X : Design n p) :
    ‖sampleCovariance (transformRows (CFC.sqrt B) X)‖ ≤ ‖B‖ * ‖sampleCovariance X‖ := by
  rw [sampleCovariance_transformRows, (CFC.sqrt_nonneg B).posSemidef.isHermitian.isSymm.eq]
  calc
    _ ≤ (‖CFC.sqrt B‖ * ‖sampleCovariance X‖) * ‖CFC.sqrt B‖ :=
      (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ = _ := by
      rw [CFC.norm_sqrt B hB.nonneg]
      nlinarith only [congrArg (fun x : ℝ => x * ‖sampleCovariance X‖)
        (Real.sq_sqrt (norm_nonneg B))]

/-- A strict upper tail for identity covariance transfers to any positive
semidefinite covariance. -/
theorem gaussianRows_sampleCovariance_tail_le_unit (n : ℕ) {B : Covariance p}
    (hB : B.PosSemidef) (t : ℝ) :
    gaussianRows n B {X | ‖B‖ * t < ‖sampleCovariance X‖} ≤
      gaussianRows n (1 : Covariance p) {X | t < ‖sampleCovariance X‖} := by
  have hmap : (gaussianRows n (1 : Covariance p)).map (transformRows (CFC.sqrt B)) =
      gaussianRows n B := by
    rw [gaussianRows_map_transformRows n _ Matrix.PosSemidef.one, Matrix.mul_one,
      (CFC.sqrt_nonneg B).posSemidef.isHermitian.isSymm.eq, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  rw [← hmap, Measure.map_apply (continuous_transformRows _).measurable
    (measurableSet_lt measurable_const continuous_sampleCovariance.norm.measurable)]
  apply measure_mono
  intro X hX
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hX (norm_sampleCovariance_transformRows_sqrt_le hB X))
    (norm_nonneg _)

end Papers.arxiv_2612_42617
