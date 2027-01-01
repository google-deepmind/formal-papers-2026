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

public import Papers.quantum_learning_and_measurement.StopBridgeThreshold
public import Mathlib.Analysis.InnerProductSpace.SingularValues

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

/-- Abbreviation for `EuclideanSpace ℂ (Fin p)`. -/
abbrev Space (p : ℕ) := EuclideanSpace ℂ (Fin p)
/-- Abbreviation for `OrthonormalBasis (Fin p) ℂ (Space p)`. -/
abbrev Frame (p : ℕ) := OrthonormalBasis (Fin p) ℂ (Space p)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (T : Space p →ₗ[ℂ] E)

/-- `spectrum` is given by `fun i => T.singularValues i ^ 2`. -/
def spectrum : Profile p := fun i => T.singularValues i ^ 2
/-- `frame` is given by `T.isSymmetric_adjoint_comp_self.eigenvectorBasis
finrank_euclideanSpace_fin`. -/
def frame : Frame p := T.isSymmetric_adjoint_comp_self.eigenvectorBasis
  finrank_euclideanSpace_fin

theorem spectrum_sorted : Sorted (spectrum T) :=
  ⟨fun _ => sq_nonneg _,fun _ _ hij => pow_le_pow_left₀ (T.singularValues_nonneg _)
    (T.singularValues_antitone hij) _⟩

theorem spectrum_supported {k : ℕ} (hk : finrank ℂ T.range ≤ k) :
    Supported (spectrum T) k := by
  intro i hi
  rw [spectrum,T.singularValues_eq_zero_iff_le_finrank_range.mpr (hk.trans hi),zero_pow
    (by decide : 2 ≠ 0)]

theorem diagonal (i : Fin p) :
    LinearMap.adjoint T (T (frame T i)) = (spectrum T i : ℂ) • frame T i := by
  rw [spectrum,T.sq_singularValues_fin finrank_euclideanSpace_fin]
  exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis _ i

theorem frame_value (i : Fin p) : ‖T (frame T i)‖^2 = spectrum T i := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),← LinearMap.adjoint_inner_left,
    diagonal,inner_smul_left,inner_self_eq_norm_sq_to_K,(frame T).norm_eq_one]
  simp

theorem frame_expansion (v : Space p) :
    ‖T v‖^2 = ∑ i, spectrum T i * ‖⟪frame T i,v⟫_ℂ‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_pow,← RCLike.ofReal_eq_complex_ofReal,
    ← inner_self_eq_norm_sq_to_K,← LinearMap.adjoint_inner_right,
    ← (frame T).sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.adjoint_inner_right,← LinearMap.adjoint_inner_left,diagonal,inner_smul_left,
    Complex.conj_ofReal,← inner_conj_symm v (frame T i),RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_mul,
    Complex.ofReal_pow,← Complex.conj_mul']
  ring

theorem frame_total (b : Frame p) :
    ∑ i, ‖T (b i)‖^2 = ∑ i, spectrum T i := by
  simp only [frame_expansion]
  rw [sum_comm]
  simp only [← Finset.mul_sum,b.sum_sq_norm_inner_left,(frame T).norm_eq_one,one_pow,mul_one]

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
