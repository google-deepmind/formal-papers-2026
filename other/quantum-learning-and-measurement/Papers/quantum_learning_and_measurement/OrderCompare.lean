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

public import Papers.quantum_learning_and_measurement.OrderScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Real comparison matrix and lower bound for a complex quadratic form
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {n : Type} [Fintype n] [DecidableEq n] {M : Mat n}

omit [Fintype n] in
/-- `comparison` is given by `Matrix.of fun i j => if i = j then (M i i).re else -‖M i j‖`. -/
def comparison (M : Mat n) : Matrix n n ℝ :=
  Matrix.of fun i j => if i = j then (M i i).re else -‖M i j‖

omit [Fintype n] in
theorem comparison_symm (h : M.IsHermitian) : (comparison M).IsHermitian := by
  apply isHermitian_iff_isSymm.mpr
  ext i j
  by_cases e : i = j
  · subst j
    rfl
  · simp [comparison,e,Ne.symm e, ← h.apply i j]

omit [Fintype n] in
theorem comparison_psd [Finite n] (h : M.IsHermitian)
    (p : (Matrix.of fun i j => (↑(comparison M i j) : ℂ)).PosSemidef) :
    (comparison M).PosSemidef := by
  let _ := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (comparison_symm h) ?_
  intro v
  rw [star_trivial]
  have t := p.dotProduct_mulVec_nonneg (fun i => (v i : ℂ))
  have k : (0:ℂ) ≤ ↑(v ⬝ᵥ comparison M *ᵥ v) := by
    simpa only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul] using t
  exact (Complex.nonneg_iff.mp k).1

omit [DecidableEq n] in
theorem expectation_real (h : M.IsHermitian) (v : n → ℂ) :
    (star v ⬝ᵥ M *ᵥ v).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have e (a b : n → ℂ) : conj (a ⬝ᵥ b) = star b ⬝ᵥ star a := by
    simp [dotProduct, mul_comm]
  rw [e,star_mulVec,h.eq,star_star,← dotProduct_mulVec]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
