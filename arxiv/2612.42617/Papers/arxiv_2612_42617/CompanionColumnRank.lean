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

public import Papers.arxiv_2612_42617.CoordinateResolvent
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite-rank changes to companion Gram matrices

Changing the weights of a set of columns changes the companion by rank at most
the cardinality of that set. Deleting one further column adds at most one to
this bound, uniformly in the deleted index.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2612_42617

variable {n p : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- A weighted sum of column outer products. The weights include any normalization. -/
def weightedCompanion (X : Matrix (Fin n) (Fin p) 𝕜) (w : Fin p → 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  ∑ j, w j • vecMulVec (X.col j) (X.col j)

/-- Common columns with weights agreeing off `H` differ by rank at most `H.card`. -/
theorem weightedCompanion_rank_sub_le (X : Matrix (Fin n) (Fin p) 𝕜)
    (u v : Fin p → 𝕜) (H : Finset (Fin p)) (h : ∀ j ∉ H, u j = v j) :
    (weightedCompanion X u - weightedCompanion X v).rank ≤ H.card := by
  let B : Matrix (Fin p) (Fin n) 𝕜 := .of fun j a => (u j - v j) * X a j
  have hmul : weightedCompanion X u - weightedCompanion X v = X * B := by
    ext a b
    simp only [weightedCompanion, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, Matrix.col_apply, Matrix.mul_apply, B, Matrix.of_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hmul]
  apply (rank_mul_le_right _ _).trans
  apply B.rank_le_card_of_support_subset
  rw [Function.support_subset_iff']
  intro j hj
  funext a
  simp [B, Matrix.row_apply, h j hj]

/-- Nonnegative weights give a positive semidefinite companion. -/
theorem weightedCompanion_posSemidef (X : Matrix (Fin n) (Fin p) ℝ)
    (w : Fin p → ℝ) (hw : ∀ j, 0 ≤ w j) : (weightedCompanion X w).PosSemidef := by
  apply posSemidef_sum
  intro j _
  apply PosSemidef.smul _ (hw j)
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (X.col j)

/-- Omitting a column amounts to setting its weight to zero. -/
theorem leaveOneCompanion_eq_weighted (X : Matrix (Fin n) (Fin p) 𝕜)
    (t : 𝕜) (i : Fin p) :
    leaveOneCompanion X t i = weightedCompanion X (fun j => if j = i then 0 else t) := by
  unfold weightedCompanion leaveOneCompanion
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.smul_sum]
  simp only [ite_true, zero_smul, add_zero]
  exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

/-- A changed head and one deleted column give at most `H.card + 1`, including
when the distinguished column is already in the head. -/
theorem leaveOneCompanion_rank_sub_weighted_le (X : Matrix (Fin n) (Fin p) 𝕜)
    (t : 𝕜) (w : Fin p → 𝕜) (H : Finset (Fin p)) (h : ∀ j ∉ H, w j = t) (i : Fin p) :
    (leaveOneCompanion X t i - weightedCompanion X w).rank ≤ H.card + 1 := by
  rw [leaveOneCompanion_eq_weighted]
  apply (weightedCompanion_rank_sub_le _ _ _ (insert i H) ?_).trans (Finset.card_insert_le _ _)
  intro j hj
  simp only [Finset.mem_insert, not_or] at hj
  simp [hj.1, h j hj.2]

/-- Extending scalars preserves an upper bound on rank: factor the matrix through
a basis of its column space, then apply the scalar homomorphism to both factors. -/
theorem rank_map_fieldHom_le {𝕂 : Type*} [Field 𝕂] (f : 𝕜 →+* 𝕂)
    (A : Matrix (Fin n) (Fin p) 𝕜) : (A.map f).rank ≤ A.rank := by
  classical
  let U := LinearMap.range A.mulVecLin
  let e := Module.finBasis 𝕜 U
  let c (j : Fin p) : U := ⟨A.col j, Pi.single j 1, A.mulVec_single_one j⟩
  let L : Matrix (Fin n) (Fin (Module.finrank 𝕜 U)) 𝕜 := .of fun a k => (e k : Fin n → 𝕜) a
  let R : Matrix (Fin (Module.finrank 𝕜 U)) (Fin p) 𝕜 := .of fun k j => e.repr (c j) k
  have h : A = L * R := by
    ext a j
    have hcol := congrArg (fun v : U => (v : Fin n → 𝕜) a) (e.sum_repr (c j))
    simpa only [Matrix.mul_apply, L, R, Matrix.of_apply, Submodule.coe_sum, Finset.sum_apply,
      SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_comm, c, Matrix.col_apply] using hcol.symm
  calc
    (A.map f).rank = (L.map f * R.map f).rank := by conv_lhs => rw [h, Matrix.map_mul]
    _ ≤ (L.map f).rank := rank_mul_le_left _ _
    _ ≤ Module.finrank 𝕜 U := rank_le_width _
    _ = A.rank := A.finrank_range_mulVecLin

/-- Rank control for the complex matrices in companion resolvents. -/
theorem complex_rank_sub_le_real (A B : Matrix (Fin n) (Fin p) ℝ) :
    (A.map Complex.ofReal - B.map Complex.ofReal).rank ≤ (A - B).rank := by
  rw [← Matrix.map_sub _ Complex.ofReal_sub]
  exact rank_map_fieldHom_le Complex.ofRealHom _

theorem complex_rank_weightedCompanion_sub_le (X : Matrix (Fin n) (Fin p) ℝ)
    (u v : Fin p → ℝ) (H : Finset (Fin p)) (h : ∀ j ∉ H, u j = v j) :
    ((weightedCompanion X u).map Complex.ofReal -
      (weightedCompanion X v).map Complex.ofReal).rank ≤ H.card :=
  (complex_rank_sub_le_real _ _).trans (weightedCompanion_rank_sub_le X u v H h)

theorem complex_rank_leaveOneCompanion_sub_weighted_le (X : Matrix (Fin n) (Fin p) ℝ)
    (t : ℝ) (w : Fin p → ℝ) (H : Finset (Fin p)) (h : ∀ j ∉ H, w j = t) (i : Fin p) :
    ((leaveOneCompanion X t i).map Complex.ofReal -
      (weightedCompanion X w).map Complex.ofReal).rank ≤ H.card + 1 :=
  (complex_rank_sub_le_real _ _).trans (leaveOneCompanion_rank_sub_weighted_le X t w H h i)

/-- Multiplying column `j` by the square root of its population weight. -/
noncomputable def sqrtWeightedColumns (X : Matrix (Fin n) (Fin p) ℝ) (γ : Fin p → ℝ) :
    Matrix (Fin n) (Fin p) ℝ := .of fun a j => Real.sqrt (γ j) * X a j

theorem weightedCompanion_sqrtWeightedColumns (X : Matrix (Fin n) (Fin p) ℝ)
    (γ w : Fin p → ℝ) (hγ : ∀ j, 0 ≤ γ j) :
    weightedCompanion (sqrtWeightedColumns X γ) w =
      weightedCompanion X (fun j => w j * γ j) := by
  ext a b
  simp only [weightedCompanion, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, Matrix.col_apply, sqrtWeightedColumns, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination w j * X a j * X b j * Real.sq_sqrt (hγ j)

/-- A normalized companion containing precisely the population-weighted columns outside `H`. -/
noncomputable def tailCompanion (X : Matrix (Fin n) (Fin p) ℝ) (t : ℝ) (γ : Fin p → ℝ)
    (H : Finset (Fin p)) : Matrix (Fin n) (Fin n) ℝ :=
  weightedCompanion X (fun j => if j ∈ H then 0 else t * γ j)

/-- Deleting a head and a distinguished column from common population-weighted data
costs at most one rank per head index and one for the distinguished index. -/
theorem leaveOneCompanion_rank_sub_tail_le (X : Matrix (Fin n) (Fin p) ℝ)
    (t : ℝ) (γ : Fin p → ℝ) (H : Finset (Fin p)) (hγ : ∀ j, 0 ≤ γ j) (i : Fin p) :
    (leaveOneCompanion (sqrtWeightedColumns X γ) t i - tailCompanion X t γ H).rank ≤
      H.card + 1 := by
  rw [leaveOneCompanion_eq_weighted, weightedCompanion_sqrtWeightedColumns _ _ _ hγ]
  apply (weightedCompanion_rank_sub_le _ _ _ (insert i H) ?_).trans (Finset.card_insert_le _ _)
  intro j hj
  simp only [Finset.mem_insert, not_or] at hj
  simp [hj.1, hj.2]

end Papers.arxiv_2612_42617
