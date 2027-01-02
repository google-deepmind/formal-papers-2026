/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PenaltyRootPerturbation
public import Papers.arxiv_2612_50207.PencilResidual
import Mathlib.Tactic

/-! # The angle between two leading eigenvectors -/

@[expose] public section
namespace Papers.arxiv_2612_50207.OrderedPencilBasis

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "N" => Fintype.card d
variable {A D : Matrix d d ℝ}

/-- In a Euclidean orthonormal eigenbasis the coefficient along u is its inner product with u. -/
theorem repr_eq_dotProduct (F : OrderedPencilBasis A 1) (k : Fin N) (v : d → ℝ) :
    F.basis.repr v k = F.basis k ⬝ᵥ v := by
  have ho (j : Fin N) : F.basis k ⬝ᵥ F.basis j = if k = j then 1 else 0 := by
    simpa only [one_mulVec] using F.orth k j
  have h := congrArg (fun z : d → ℝ ↦ F.basis k ⬝ᵥ z) (F.basis.sum_repr v)
  change F.basis k ⬝ᵥ (∑ j, F.basis.repr v j • F.basis j) = _ at h
  rw [dotProduct_sum] at h
  simpa [dotProduct_smul, ho, mul_ite] using h

/-- The residual at the leading root bounds the part of any vector orthogonal
to the leading eigenvector, with the spectral gap as divisor. -/
theorem leading_orthogonal_component_le_residual (F : OrderedPencilBasis A 1) (dim : 2 ≤ N)
    {g : ℝ} (hg : 0 < g)
    (hgap : g ≤ F.root ((0 : Fin 2).castLE dim) - F.root ((1 : Fin 2).castLE dim)) (v : d → ℝ) :
    let k := (0 : Fin 2).castLE dim
    let u := F.basis k
    ‖toLp 2 (v - (u ⬝ᵥ v) • u)‖ ≤ ‖toLp 2 (pencilResidual A 1 (F.root k) v)‖/g := by
  intro k u
  have hsep (j : Fin N) (hj : j ≠ k) : g ≤ |F.root j - F.root k| := by
    have hj' : (1 : Fin 2).castLE dim ≤ j := by
      change 1 ≤ j.val
      by_contra! hn
      exact hj (Fin.ext (by change j.val = 0; omega))
    rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    exact hgap.trans (sub_le_sub_left (F.decreasing hj') _)
  have h := F.off_direction_energy_le_residual k v (F.root k) g hg hsep
  simp only [one_mulVec, inv_one, dot_self_eq_normSq, repr_eq_dotProduct] at h
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hg.le)).mp
  rw [div_pow]
  exact h

/-- With a gap g at A the component of the leading eigenvector of D perpendicular to
the leading eigenvector of A is bounded by twice the matrix perturbation divided by g. -/
theorem leading_orthogonal_component_le (F : OrderedPencilBasis A 1) (G : OrderedPencilBasis D 1)
    (dim : 2 ≤ N) {g : ℝ} (hg : 0 < g)
    (hgap : g ≤ F.root ((0 : Fin 2).castLE dim) - F.root ((1 : Fin 2).castLE dim)) :
    let k := (0 : Fin 2).castLE dim
    let u := F.basis k
    let v := G.basis k
    ‖toLp 2 (v - (u ⬝ᵥ v) • u)‖ ≤ 2*‖A-D‖/g := by
  intro k u v
  let r := pencilResidual A 1 (F.root k) v
  have hnorm : ‖toLp 2 v‖ = 1 := by
    have hs : ‖toLp 2 v‖^2 = 1 := by
      simpa [v, one_mulVec, dot_self_eq_normSq] using G.orth k k
    nlinarith only [hs, norm_nonneg (toLp 2 v)]
  have hres : r = (A-D) *ᵥ v + (G.root k - F.root k) • v := by
    have he : D *ᵥ v = G.root k • v := by simpa only [one_mulVec] using G.eigen k
    simp only [r, pencilResidual, sub_mulVec, smul_mulVec, one_mulVec, sub_smul, he]
    abel
  have hr : ‖toLp 2 r‖ ≤ 2*‖A-D‖ := by
    rw [hres, toLp_add, toLp_smul]
    apply (norm_add_le _ _).trans
    have hA := (A-D).l2_opNorm_mulVec (toLp 2 v)
    rw [hnorm, mul_one] at hA
    have hw := F.root_sub_le_opNorm G k
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, hnorm, mul_one, two_mul]
    exact add_le_add hA hw
  exact (F.leading_orthogonal_component_le_residual dim hg hgap v).trans
    (div_le_div_of_nonneg_right hr hg.le)

end Papers.arxiv_2612_50207.OrderedPencilBasis
