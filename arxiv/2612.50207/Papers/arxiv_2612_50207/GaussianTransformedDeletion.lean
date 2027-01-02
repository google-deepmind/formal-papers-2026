/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianColumnDeletion
public import Papers.arxiv_2612_50207.RankOneSignalCoordinates
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-! # Independence of the reduced Gaussian views in the original coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory

/-- A linear change of row coordinates by U sends a Gaussian column vector to the law
with mean Uᵀμ and covariance UᵀSU. The covariance may be singular. -/
theorem measurePreserving_gaussian_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (hS : S.PosSemidef) :
    let L := toEuclideanCLM (𝕜 := ℝ) Uᵀ
    MeasurePreserving L (multivariateGaussian μ S) (multivariateGaussian (L μ) (Uᵀ * S * U)) := by
  intro L
  have hT : (Uᵀ * S * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same U
  have hadj : L.adjoint = toEuclideanCLM (𝕜 := ℝ) U := by
    change star (toEuclideanCLM (𝕜 := ℝ) Uᵀ) = _
    rw [← map_star]
    change toEuclideanCLM (𝕜 := ℝ) Uᵀᴴ = _
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  refine ⟨L.continuous.measurable, IsGaussian.ext ?_ ?_⟩
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian]
    exact IsGaussian.integrable_id
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id, hadj, covarianceBilin_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian hT]
    simp only [ofLp_toEuclideanCLM, ← mulVec_mulVec, dotProduct_transpose_mulVec]
    apply dotProduct_comm

theorem rowData_transpose {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (U : Matrix ι ι ℝ) (R : Fin n → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    rowData (fun i ω ↦ toEuclideanCLM (𝕜 := ℝ) Uᵀ (R i ω)) ω = rowData R ω * U := by
  ext i j
  exact congrFun (mulVec_transpose U (WithLp.ofLp (R i ω))) j

variable {p q n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
local notation "I" => Fin (p + 1) ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I

/-- Starting with the original independent Gaussian rows, transform X by A, discard its
first column and retain Y. The two resulting matrices are independent for raw observations,
known-mean residuals and sample-centered data, with the same A in all three statements. -/
theorem gaussian_transformed_delete_first_indepFun_both_centerings
    (R : Fin n → Ω → E) {μ : E} {S : Matrix I I ℝ} (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P)
    (u : Fin (p + 1) → ℝ) (v : Fin q → ℝ) (hxy : S.toBlocks₁₂ = vecMulVec u v)
    (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (hAu : Aᵀ *ᵥ u = Pi.single 0 1) :
    let Xminus := fun (Z : Matrix (Fin n) I ℝ) ↦ (Z.toCols₁ * A).submatrix id Fin.succ
    let Z := rowData R
    let Z₀ := rowData (fun i ω ↦ R i ω - μ)
    let Zc := fun ω ↦ sampleCenter n * Z ω
    IndepFun (fun ω ↦ Xminus (Z ω)) (fun ω ↦ (Z ω).toCols₂) P ∧
      IndepFun (fun ω ↦ Xminus (Z₀ ω)) (fun ω ↦ (Z₀ ω).toCols₂) P ∧
      IndepFun (fun ω ↦ Xminus (Zc ω)) (fun ω ↦ (Zc ω).toCols₂) P := by
  intro Xminus Z Z₀ Zc
  let U := fromBlocks A 0 0 (1 : Matrix (Fin q) (Fin q) ℝ)
  let T := Uᵀ * S * U
  let L := toEuclideanCLM (𝕜 := ℝ) Uᵀ
  let R' := fun i ω ↦ L (R i ω)
  have hT : T.PosSemidef := by
    simpa only [T, conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same U
  have hblock : T.toBlocks₁₂ = vecMulVec (Pi.single 0 1) v :=
    rankOne_crossBlock_after_transform S u v hxy A hAu
  have hcros (a : Fin p) (b : Fin q) : T.toBlocks₁₂ ((0 : Fin (p + 1)).succAbove a) b = 0 := by
    rw [hblock]
    simp [vecMulVec_apply]
  have hi' : iIndepFun R' P := hi.comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable)
  have hlaw' (i : Fin n) : HasLaw (R' i) (multivariateGaussian (L μ) T) P :=
    (measurePreserving_gaussian_transpose U μ S hS).fun_comp_hasLaw (hlaw i)
  obtain ⟨hr, hm, hc⟩ := gaussian_deleteXColumn_indepFun_both_centerings R' hT hi' hlaw' 0 hcros

  have hcols (D : Matrix (Fin n) I ℝ) : D * U = fromCols (D.toCols₁ * A) D.toCols₂ := by
    conv_lhs => rw [← fromCols_toCols D]
    rw [fromCols_mul_fromBlocks]
    simp
  have hx (D : Matrix (Fin n) I ℝ) :
      (D * U).submatrix id (fun a ↦ keepAfterDeletingXColumn (q := q) 0 (.inl a)) =
        Xminus D := by rw [hcols]; rfl
  have hy (D : Matrix (Fin n) I ℝ) : (D * U).submatrix id Sum.inr = D.toCols₂ := by
    rw [hcols]; rfl
  have hraw (ω) : rowData R' ω = Z ω * U := rowData_transpose U R ω
  have hmean (ω) : rowData (fun i ω ↦ R' i ω - L μ) ω = Z₀ ω * U := by
    simpa only [R', L, map_sub] using rowData_transpose U (fun i ω ↦ R i ω - μ) ω
  have hcenter (ω) : sampleCenter n * rowData R' ω = Zc ω * U := by
    rw [hraw, ← Matrix.mul_assoc]
  exact ⟨by simpa only [hraw, hx, hy] using hr,
    by simpa only [hmean, hx, hy] using hm,
    by simpa only [hcenter, hx, hy] using hc⟩

end Papers.arxiv_2612_50207
