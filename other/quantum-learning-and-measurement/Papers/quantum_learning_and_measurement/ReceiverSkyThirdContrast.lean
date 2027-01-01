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

public import Papers.quantum_learning_and_measurement.ReceiverSkyOddCubic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Symmetrization of the probability of an outcome after three phase uses
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `powers3` is given by `(A+z^2 • C)+(z • B+z^3 • D)`. -/
def powers3 (A B C D : H) (z : ℂ) : H :=
  (A+z^2 • C)+(z • B+z^3 • D)

theorem third_contrast (A B C D : H) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖powers3 A B C D z‖^2 - ‖powers3 A B C D (-z)‖^2 =
      4*(z * (⟪A,B⟫_ℂ+⟪C,D⟫_ℂ)+conj z*⟪C,B⟫_ℂ+z^3*⟪A,D⟫_ℂ).re := by
  have h : conj z*z=1 := by rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,hz];norm_num
  have ht : powers3 A B C D (-z) = (A+z^2 • C)-(z • B+z^3 • D) := by
    simp only [powers3,neg_sq,show (-z)^3=-(z^3) by ring,neg_smul]
    abel
  rw [ht,powers3,norm_add_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ)]
  have he : ⟪A+z^2 • C,z • B+z^3 • D⟫_ℂ =
      z * (⟪A,B⟫_ℂ+⟪C,D⟫_ℂ)+conj z*⟪C,B⟫_ℂ+z^3*⟪A,D⟫_ℂ := by
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,map_pow]
    linear_combination (conj z*⟪C,B⟫_ℂ+z*(conj z*z+1)*⟪C,D⟫_ℂ)*h
  rw [he]
  simp only [RCLike.re_to_complex]
  ring


end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
