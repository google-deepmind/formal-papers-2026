/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeDataContraction
public import Papers.arxiv_2612_50207.RidgeMatrixBounds
public import Papers.arxiv_2612_50207.ShiftedInverseSqrt
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The fixed-design derivative of the ridge-normalized data matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Filter
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

/-- Differentiate the penalty in a fixed Gram eigenbasis. Its eigenvalues may repeat. -/
theorem hasDerivAt_ridgeDataFactor {r d : ℕ} (W : Matrix (Fin r) (Fin d) ℝ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z : ℝ ↦ W * CFC.sqrt ((Wᵀ * W + z • 1)⁻¹))
      ((-(1/2 : ℝ)) • ((W * CFC.sqrt ((Wᵀ * W + x • 1)⁻¹)) * (Wᵀ * W + x • 1)⁻¹)) x := by
  let S := Wᵀ * W
  have hS : S.PosSemidef := by
    simpa only [S, conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self W
  let U := Unitary.conjStarAlgAut ℝ _ hS.isHermitian.eigenvectorUnitary
  let f := fun (z : ℝ) (i : Fin d) ↦ (Real.sqrt (hS.isHermitian.eigenvalues i + z))⁻¹
  let g := fun i ↦ (-(1/2 : ℝ)) * (f x i * (f x i * f x i))
  have root (z : ℝ) (hz : 0 < z) :
      CFC.sqrt ((S + z • 1)⁻¹) = U (diagonal (f z)) := by
    rw [shifted_invSqrt_eq_cfc S hS hz, hS.isHermitian.cfc_eq]
    rfl
  have hinv : (S + x • 1)⁻¹ = U (diagonal fun i ↦ f x i * f x i) := by
    have hp := (hS.add (PosSemidef.one.smul hx.le)).inv
    rw [← CFC.sqrt_mul_sqrt_self _ hp.nonneg, root x hx, ← map_mul U, diagonal_mul_diagonal]
  have hcoef : W * U (diagonal g) =
      (-(1/2 : ℝ)) • ((W * CFC.sqrt ((S + x • 1)⁻¹)) * (S + x • 1)⁻¹) := by
    rw [root x hx, hinv, Matrix.mul_assoc, ← map_mul U, diagonal_mul_diagonal,
      ← Matrix.mul_smul, ← map_smul U, ← diagonal_smul]
    rfl
  have scalar (i : Fin d) : HasDerivAt (fun z ↦ f z i) (g i) x := by
    let a := hS.isHermitian.eigenvalues i
    have hp : 0 < a+x := add_pos_of_nonneg_of_pos (hS.eigenvalues_nonneg i) hx
    have hq : 0 < Real.sqrt (a+x) := Real.sqrt_pos.mpr hp
    have h := (((hasDerivAt_id x).const_add a).sqrt hp.ne').inv hq.ne'
    apply h.congr_deriv
    dsimp [g, f, a]
    ring
  have modes (v : Fin d → ℝ) :
      W * U (diagonal v) = ∑ i, v i • (W * U (single i i 1)) := by
    have hd : diagonal v = ∑ i, v i • (single i i 1 : Matrix (Fin d) (Fin d) ℝ) := by
      simp only [Matrix.smul_single, smul_eq_mul, mul_one, sum_single_eq_diagonal]
    rw [hd, map_sum U, Matrix.mul_sum]
    simp only [map_smul, Matrix.mul_smul]
  have model : HasDerivAt (fun z ↦ W * U (diagonal (f z))) (W * U (diagonal g)) x := by
    simp_rw [modes]
    exact HasDerivAt.fun_sum fun i _ ↦ (scalar i).smul_const _
  rw [hcoef] at model
  apply model.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with z hz
  exact congrArg (fun T ↦ W * T) (root z hz)

/-- The operator norm of the fixed-design penalty derivative is bounded independently
of the data matrix, its rank, and both dimensions. -/
theorem norm_deriv_ridgeDataFactor_le {r d : ℕ} (W : Matrix (Fin r) (Fin d) ℝ)
    {x : ℝ} (hx : 0 < x) :
    ‖deriv (fun z : ℝ ↦ W * CFC.sqrt ((Wᵀ * W + z • 1)⁻¹)) x‖ ≤ 1/(2*x) := by
  let D := Wᵀ * W + x • 1
  have hS : (Wᵀ * W).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self W
  have hI := (posDef_and_inverse_norm_of_lower_bound D hx (le_add_of_nonneg_left hS.nonneg)).2
  have hm := (l2_opNorm_mul (W * CFC.sqrt D⁻¹) D⁻¹).trans
    (mul_le_mul (ridgeDataFactor_opNorm_le_one W hx) hI (norm_nonneg _) zero_le_one)
  rw [(hasDerivAt_ridgeDataFactor W hx).deriv, norm_smul, norm_neg]
  change ‖(1/2 : ℝ)‖ * ‖(W * CFC.sqrt D⁻¹) * D⁻¹‖ ≤ _
  rw [Real.norm_of_nonneg (by norm_num)]
  calc
    _ ≤ (1/2) * (1 * (1/x)) := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = _ := by ring

/-- On penalties at least `ℓ > 0`, the fixed-design data factor has Lipschitz constant
`1/(2ℓ)` in operator norm. -/
theorem ridgeDataFactor_penalty_sub_le {r d : ℕ} (W : Matrix (Fin r) (Fin d) ℝ)
    {ℓ x y : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) :
    ‖W * CFC.sqrt ((Wᵀ * W + x • 1)⁻¹) - W * CFC.sqrt ((Wᵀ * W + y • 1)⁻¹)‖ ≤
      (1 / (2*ℓ)) * |x-y| := by
  have H := (convex_Ici ℓ : Convex ℝ (Set.Ici ℓ)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (hasDerivAt_ridgeDataFactor W (hℓ.trans_le hz)).differentiableAt)
    (fun z hz ↦ (norm_deriv_ridgeDataFactor_le W (hℓ.trans_le hz)).trans
      (one_div_le_one_div_of_le (by positivity : 0 < 2*ℓ)
        (mul_le_mul_of_nonneg_left hz (by norm_num)))) hy hx
  simpa only [Real.norm_eq_abs] using H

end Papers.arxiv_2612_50207
