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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Bounding the trace by rank and operator norm -/

@[expose] public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

/-- The absolute value of the trace of a real or complex matrix is bounded by its
rank times its Euclidean operator norm. -/
theorem norm_trace_le_rank_mul_opNorm {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι 𝕜) : ‖C.trace‖ ≤ (C.rank : ℝ) * ‖C‖ := by
  let T := Matrix.toEuclideanLin C
  let S := T.rangeRestrict.comp T.range.subtype
  let b := stdOrthonormalBasis 𝕜 T.range
  have htrace : C.trace = LinearMap.trace 𝕜 T.range S := by
    calc
      C.trace = LinearMap.trace 𝕜 _ T :=
        (C.trace_toLin_eq (EuclideanSpace.basisFun ι 𝕜).toBasis).symm
      _ = LinearMap.trace 𝕜 T.range S :=
        LinearMap.trace_comp_comm' T.rangeRestrict T.range.subtype
  have hrank : C.rank = Module.finrank 𝕜 T.range :=
    C.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun ι 𝕜).toBasis
      (EuclideanSpace.basisFun ι 𝕜).toBasis
  have hdiag (i) : ‖⟪b i, S (b i)⟫_𝕜‖ ≤ ‖C‖ := by
    have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) C).le_opNorm
      (b i : EuclideanSpace 𝕜 ι)
    change ‖S (b i)‖ ≤ ‖C‖ * ‖b i‖ at h
    simpa only [b.norm_eq_one, one_mul, mul_one] using
      (norm_inner_le_norm (b i) (S (b i))).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [htrace, LinearMap.trace_eq_sum_inner S b, hrank]
  calc
    _ ≤ ∑ i, ‖⟪b i, S (b i)⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank 𝕜 T.range), ‖C‖ := Finset.sum_le_sum fun i _ => hdiag i
    _ = _ := by simp

end Papers.arxiv_2612_42617
