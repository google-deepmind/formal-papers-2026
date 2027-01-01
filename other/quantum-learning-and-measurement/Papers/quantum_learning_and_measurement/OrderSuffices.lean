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

public import Papers.quantum_learning_and_measurement.OrderSquares

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sufficiency for every complex fixed-order parameter
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {a b c r : ℝ} {t : ℂ}

theorem slice_hermitian (a b c : ℝ) (t : ℂ) :
    (plate a b c c 0 t t).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plate]

theorem slice_real (q : Slice a b c r) :
    (plate a b c c 0 r r).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg (slice_hermitian _ _ _ _)
  intro x
  have e : star x ⬝ᵥ (plate a b c c 0 r r) *ᵥ x =
      ((energy a b c r (x 0).re (x 6).re (x 2).re (x 4).re +
        energy a b c r (x 0).im (x 6).im (x 2).im (x 4).im +
        energy a b c r (x 7).re (x 1).re (x 3).re (x 5).re +
        energy a b c r (x 7).im (x 1).im (x 3).im (x 5).im : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [pow_two,energy,plate,Matrix.mulVec,dotProduct,Fin.sum_univ_eight,Complex.mul_re,
        Complex.mul_im] <;> ring
  rw [e, Complex.nonneg_iff]
  exact ⟨add_nonneg (add_nonneg (add_nonneg (energy_nonneg q _ _ _ _)
    (energy_nonneg q _ _ _ _)) (energy_nonneg q _ _ _ _)) (energy_nonneg q _ _ _ _),rfl⟩

theorem slice_complex (q : Slice a b c ‖t‖) :
    (shape false a b c t).PosSemidef := by
  obtain ⟨w,hw,ht⟩ := polar t
  have hs := shift_phase hw (slice_real q)
  rwa [mul_zero,← ht,plate_last] at hs

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
