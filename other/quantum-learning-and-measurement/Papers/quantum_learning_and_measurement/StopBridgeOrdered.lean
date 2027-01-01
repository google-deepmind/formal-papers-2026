/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeEachCut
public import Papers.quantum_learning_and_measurement.StopBridgeColumns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
open Phase.MemorySchedule

/-- `ordered` is given by `Matrix.toEuclideanLin (A.submatrix id (Fintype.equivFin a).symm)`. -/
def ordered (A : Matrix b a ℂ) : Space (Fintype.card a) →ₗ[ℂ] EuclideanSpace ℂ b :=
  Matrix.toEuclideanLin (A.submatrix id (Fintype.equivFin a).symm)

/-- `residual` is given by `tail (Phase.MemorySchedule.spectrum (ordered A)) j`. -/
def residual (A : Matrix b a ℂ) (j : ℕ) : ℝ :=
  tail (Phase.MemorySchedule.spectrum (ordered A)) j

omit [DecidableEq a] [DecidableEq b]

omit [Fintype b] in
theorem ordered_rank [Finite b] (A : Matrix b a ℂ) :
    finrank ℂ (ordered A).range = A.rank := by
  let _ := Fintype.ofFinite b
  let e := (Fintype.equivFin a).symm
  have h := Matrix.rank_eq_finrank_range_toLin (A.submatrix (Equiv.refl b) e)
    (EuclideanSpace.basisFun b ℂ).toBasis
    (EuclideanSpace.basisFun (Fin (Fintype.card a)) ℂ).toBasis
  rw [Matrix.rank_submatrix] at h
  exact h.symm

omit [Fintype b] in
theorem ordered_linear (A B : Matrix b a ℂ) (c : ℂ) :
    ordered (A - c • B) = ordered A - c • ordered B := by
  simp only [ordered,Matrix.submatrix_sub,Matrix.submatrix_smul,Pi.sub_apply,Pi.smul_apply,
    map_sub,map_smul]

omit [Fintype b] in
theorem ordered_column (A : Matrix b a ℂ) (i : Fin (Fintype.card a)) :
    ordered A (EuclideanSpace.basisFun _ ℂ i) =
      WithLp.toLp 2 (Aᵀ ((Fintype.equivFin a).symm i)) := by
  rw [ordered,Matrix.toEuclideanLin,Matrix.toLpLin_apply,EuclideanSpace.basisFun_apply]
  ext x
  simp [Matrix.mulVec,PiLp.single_apply,dotProduct]

omit [Fintype a] in
theorem norm_column (A : Matrix b a ℂ) (i : a) :
    ‖(WithLp.toLp 2 (Aᵀ i) : EuclideanSpace ℂ b)‖ ^ 2 = ((Aᴴ*A) i i).re := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),inner_matrix_col_col]
  rfl

theorem ordered_total (A : Matrix b a ℂ) (B : Phase.MemorySchedule.Frame (Fintype.card a)) :
    ∑ i, ‖ordered A (B i)‖^2 = (hs A A).re := by
  rw [frame_total,← frame_total (ordered A) (EuclideanSpace.basisFun _ ℂ)]
  simp only [ordered_column,norm_column,hs,Matrix.trace,diag_apply,Complex.re_sum]
  exact Equiv.sum_comp (Fintype.equivFin a).symm (fun i => ((Aᴴ*A) i i).re)

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
