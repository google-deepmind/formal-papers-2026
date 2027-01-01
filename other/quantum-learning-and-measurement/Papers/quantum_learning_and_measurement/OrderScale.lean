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

public import Papers.quantum_learning_and_measurement.OrderAbs

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strictly positive scaling including disconnected and singular blocks
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}

omit [DecidableEq n] in
theorem one_positive (p : H.PosSemidef) (z : ∀ i j, i ≠ j → H i j ≤ 0) (j : n) :
    ∃ v : n → ℝ, 0 ≤ v ∧ 0 < v j ∧ 0 ≤ H *ᵥ v := by
  classical
  rcases point_source_or_kernel p.isHermitian j with ⟨u,h,k⟩|⟨u,h⟩
  · have t : 0 ≤ H *ᵥ u := h.ge
    exact ⟨|u|, abs_nonneg _, abs_pos.mpr k,(abs_source p z t).symm ▸ t⟩
  · have t : 0 ≤ H *ᵥ u := by
      rw [h]
      intro i
      simp [Pi.single_apply]
      split <;> norm_num
    refine ⟨|u|,abs_nonneg _,?_,(abs_source p z t).symm ▸ t⟩
    by_contra! hz
    have uj : |u| j = 0 := le_antisymm hz (abs_nonneg u j)
    have d : (H *ᵥ |u|) j ≤ 0 := by
      refine Finset.sum_nonpos ?_
      intro i _
      by_cases ji : j = i
      · subst i
        rw [uj, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (z j i ji) (abs_nonneg u i)
    norm_num [abs_source p z t,h] at d

omit [DecidableEq n] in
theorem positive_scale (p : H.PosSemidef) (z : ∀ i j, i ≠ j → H i j ≤ 0) :
    ∃ v : n → ℝ, (∀ j, 0 < v j) ∧ 0 ≤ H *ᵥ v := by
  classical
  choose u hu a b using one_positive p z
  refine ⟨∑ i, u i, ?_, ?_⟩
  · intro j
    simp only [Finset.sum_apply]
    exact (a j).trans_le (Finset.single_le_sum (f:=fun i => u i j)
      (fun i _ => hu i j) (Finset.mem_univ _))
  · rw [mulVec_sum]
    exact Finset.sum_nonneg fun i _ => b i

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
