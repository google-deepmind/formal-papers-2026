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

public import Papers.quantum_learning_and_measurement.OrderTwist

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Testing a real two- or three-dimensional section of the cone
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {a b c r : ℝ}

theorem zero_diagonal {F : CM} (p : F.PosSemidef)
    (i j : Ix) (e : F i i = 0) : F j i = 0 := by
  have g : star (Pi.single i 1 : Ix → ℂ) ⬝ᵥ F *ᵥ Pi.single i 1 = 0 := by
    simpa [single_dotProduct, mulVec_single] using e
  have h := congrFun (p.dotProduct_mulVec_zero_iff.mp g) j
  simpa [mulVec_single] using h

theorem cube_quad (p : (plate a b b b r r r).PosSemidef) (x y : ℝ) :
    0 ≤ 2*a*x^2 + 12*r*x*y + 6*(b-2*r)*y^2 := by
  let v : Ix → ℂ := ![x,y,y,y,y,y,y,x]
  have h := p.dotProduct_mulVec_nonneg v
  have d : star v ⬝ᵥ (plate a b b b r r r) *ᵥ v =
      ((2*a*x^2 + 12*r*x*y + 6*(b-2*r)*y^2 : ℝ) : ℂ) := by
    simp [v,Matrix.mulVec,dotProduct,Fin.sum_univ_eight,plate]
    ring
  rw [d] at h
  exact (Complex.nonneg_iff.mp h).1

theorem slice_quad (p : (plate a b c c 0 r r).PosSemidef) (x y z : ℝ) :
    0 ≤ a*x^2 + b*y^2 + 2*c*z^2 + 4*r*(x-y)*z := by
  let v : Ix → ℂ := ![x,0,z,0,z,0,y,0]
  have h := p.dotProduct_mulVec_nonneg v
  have d : star v ⬝ᵥ (plate a b c c 0 r r) *ᵥ v =
      ((a*x^2 + b*y^2 + 2*c*z^2 + 4*r*(x-y)*z : ℝ) : ℂ) := by
    simp [v,Matrix.mulVec,dotProduct,Fin.sum_univ_eight,plate]
    ring
  rw [d] at h
  exact (Complex.nonneg_iff.mp h).1

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
