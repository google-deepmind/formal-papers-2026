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

public import Papers.quantum_learning_and_measurement.StopBridgeEigenTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

/-- `slice` is given by `univ.filter fun i : Fin p => j ≤ i.val`. -/
def slice (p j : ℕ) := univ.filter fun i : Fin p => j ≤ i.val

variable {x : Profile p} {j : ℕ}

theorem tail_lower (hx : Sorted x) (w : Profile p) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∑ i, w i = (slice p j).card) : tail x j ≤ ∑ i, x i * w i := by
  by_cases hj : j < p
  · let b := x ⟨j,hj⟩
    have hi (i : Fin p) :
        (if j ≤ i.val then x i else 0) + b * w i ≤
          x i * w i + (if j ≤ i.val then b else 0) := by
      split
      · next h =>
        have he : x i ≤ b := hx.ordered (show j ≤ i.val from h)
        nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (hw i).2)]
      · next h =>
        have he : b ≤ x i := hx.ordered (show i.val ≤ j by omega)
        simpa using mul_le_mul_of_nonneg_right he (hw i).1
    have hh := sum_le_sum (s:=univ) (fun i _ => hi i)
    rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,hs,← sum_filter,← sum_filter,
      sum_const,nsmul_eq_mul,mul_comm b] at hh
    exact le_of_add_le_add_right hh
  rw [tail_out x (le_of_not_gt hj)]
  exact sum_nonneg (fun i _ => mul_nonneg (hx.nonneg _) (hw i).1)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (T : Space p →ₗ[ℂ] E)

/-- Every orthonormal input frame costs at least the tail of singular squares. -/
theorem frame_tail (b : Frame p) (j : ℕ) :
    tail (spectrum T) j ≤ ∑ i ∈ slice p j, ‖T (b i)‖^2 := by
  simp only [frame_expansion]
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  apply tail_lower (spectrum_sorted T)
  · intro i
    refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [b.sum_sq_norm_inner_left,(frame T).norm_eq_one,one_pow]
  · rw [sum_comm]
    simp only [(frame T).sum_sq_norm_inner_right,b.norm_eq_one,one_pow,sum_const,nsmul_eq_mul,
      mul_one]

theorem spectral_tail (j : ℕ) :
    tail (spectrum T) j = ∑ i ∈ slice p j, ‖T (frame T i)‖^2 := by
  simp only [frame_value]
  rfl

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
