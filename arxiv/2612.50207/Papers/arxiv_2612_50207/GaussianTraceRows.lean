/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianLinearForm
public import Papers.arxiv_2612_50207.FrobeniusSpectralLipschitz
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic

/-! # Generating paired Gaussian row matrices from one standard Gaussian vector -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Flat" n => EuclideanSpace ℝ (Fin n × ι)

/-- Generate the raw data row by row from one Euclidean vector of standard Gaussian
coordinates, adding the same mean and covariance square root in every row. -/
noncomputable def gaussianTraceRows (n : ℕ) (m : E) (S : Matrix ι ι ℝ)
    (z : Flat n) : Matrix (Fin n) ι ℝ :=
  fun i j ↦ (m + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (toLp 2 (fun k ↦ z (i,k)))) j

open scoped Matrix.Norms.L2Operator in
private theorem norm_gaussianRowMap (S : Matrix ι ι ℝ) (hS : S.PosSemidef) :
    ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ = Real.sqrt ‖S‖ := by
  rw [l2_opNorm_toEuclideanCLM, CFC.norm_sqrt S hS.nonneg]

open scoped Matrix.Norms.Frobenius

/-- As a map from Euclidean coordinates to data with Frobenius distance, the
Lipschitz constant is bounded by the square root of the covariance operator norm. -/
theorem gaussianTraceRows_lipschitzWith (n : ℕ) (m : E) (S : Matrix ι ι ℝ)
    (hS : S.PosSemidef) :
    LipschitzWith (Real.toNNReal (Real.sqrt (Matrix.instL2OpNormedAddCommGroup.norm S)))
      (gaussianTraceRows n m S) := by
  let L := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hn := norm_gaussianRowMap S hS
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _), ← hn]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  let row (a : Flat n) (i : Fin n) : E := toLp 2 (fun j ↦ a (i,j))
  have row_sub (i : Fin n) : toLp 2 ((gaussianTraceRows n m S z - gaussianTraceRows n m S z') i) =
      L (row (z-z') i) := by
    change (m + L (row z i)) - (m + L (row z' i)) = L (row z i - row z' i)
    rw [map_sub, add_sub_add_left_eq_sub]
  have split (a : Flat n) : ‖a‖^2 = ∑ i, ‖row a i‖^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, row]
  have norm_rows (A : Matrix (Fin n) ι ℝ) : ‖A‖^2 = ∑ i, ‖toLp 2 (A i)‖^2 := by
    simp only [frobenius_norm_sq_eq_sum_sq, EuclideanSpace.real_norm_sq_eq]
  rw [norm_rows, mul_pow, split, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [row_sub, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

/-- The generated rows have the product multivariate Gaussian law, including for a
singular covariance. -/
theorem gaussianTraceRows_row_law (n : ℕ) (m : E) (S : Matrix ι ι ℝ) :
    HasLaw (fun z i ↦ toLp 2 (gaussianTraceRows n m S z i))
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian m S) (stdGaussian (Flat n)) := by
  let γ := gaussianReal 0 1
  have flatten : MeasurePreserving (ofLp : (Flat n) → (Fin n × ι → ℝ))
      (stdGaussian (Flat n)) (Measure.pi fun _ ↦ γ) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have curryRows : MeasurePreserving (MeasurableEquiv.curry (Fin n) ι ℝ)
      (Measure.pi fun _ : Fin n × ι ↦ γ) (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : ι ↦ γ) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun _ : Fin n ↦ fun _ : ι ↦ γ)
  let L := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have aff : MeasurePreserving (fun v : E ↦ m + L v) (stdGaussian E) (multivariateGaussian m S) :=
    ⟨by fun_prop, rfl⟩
  have lp : MeasurePreserving (toLp 2 : (ι → ℝ) → E) (Measure.pi fun _ : ι ↦ γ) (stdGaussian E) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact ((measurePreserving_pi _ _ (fun _ : Fin n ↦ aff.comp lp)).comp (curryRows.comp flatten)).hasLaw

/-- Independent observations with the given row laws are identically distributed,
as a whole raw data matrix, to this function of one standard Gaussian vector. -/
theorem gaussianTraceRows_identDistrib {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (R : Fin n → Ω → E) (m : E) (S : Matrix ι ι ℝ)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian m S) P) :
    IdentDistrib (rowData R) (gaussianTraceRows n m S) P (stdGaussian (Flat n)) := by
  have joint : HasLaw (fun ω i ↦ R i ω) (Measure.pi fun _ : Fin n ↦ multivariateGaussian m S) P := by
    refine ⟨AEMeasurable.of_eval (fun i ↦ (hlaw i).aemeasurable), ?_⟩
    rw [hi.map_fun_eq_pi_map (fun i ↦ (hlaw i).aemeasurable)]
    simp_rw [fun i ↦ (hlaw i).map_eq]
  exact (joint.identDistrib (gaussianTraceRows_row_law n m S)).comp
    (show Measurable (fun a : Fin n → E ↦ (fun i j ↦ a i j : Matrix (Fin n) ι ℝ)) by fun_prop)

end Papers.arxiv_2612_50207
