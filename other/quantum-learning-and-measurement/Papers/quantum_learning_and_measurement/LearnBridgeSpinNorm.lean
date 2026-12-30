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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Contractivity of each signed operation
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
variable {A A' B B' : Action (Q E)} {D D' : Op E} {ε δ : ℝ}

omit [CompleteSpace E] in
theorem half_add {U V : Op E} (hu : ‖U‖ ≤ δ) (hv : ‖V‖ ≤ δ) :
    ‖(2:ℂ)⁻¹ • (U+V)‖ ≤ δ := by
  rw [norm_smul, norm_inv, Complex.norm_ofNat]
  linarith [norm_add_le U V]

omit [CompleteSpace E] in
theorem half_sub {U V : Op E} (hu : ‖U‖ ≤ δ) (hv : ‖V‖ ≤ δ) :
    ‖(2:ℂ)⁻¹ • (U-V)‖ ≤ δ := by
  rw [norm_smul, norm_inv, Complex.norm_ofNat]
  linarith [norm_sub_le U V]

theorem measure_bound (D : Op E) : ‖Y * lift D‖ ≤ ‖D‖ := by
  have hy : ‖(Y:Op (Q E))‖ ≤ 1 := norm_pauli 1
  exact (norm_mul_le Y (lift D)).trans
    ((mul_le_of_le_one_left (norm_nonneg (lift D)) hy).trans (lift_bound D))

theorem apply_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {U : V →L[ℂ] V} (hu : ‖U‖ ≤ 1) (x : V) : ‖U x‖ ≤ ‖x‖ :=
  (U.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hu)

theorem discard_bound (ha : ‖A‖ ≤ 1) (D : Op E) : ‖discard A D‖ ≤ ‖D‖ :=
  (pull_bound norm_prepZ (A (lift D))).trans
    ((apply_bound (V := Op (Q E)) (U := A) ha (lift D)).trans (lift_bound D))

theorem y_bound (ha : ‖A‖ ≤ 1) (D : Op E) : ‖measureY A D‖ ≤ ‖D‖ :=
  (pull_bound norm_prepX (A (Y * lift D))).trans
    ((apply_bound (V := Op (Q E)) (U := A) ha (Y * lift D)).trans (measure_bound D))

theorem read_bound (s : Bool) (ha : ‖A‖ ≤ 1) (D : Op E) : ‖read s A D‖ ≤ ‖D‖ := by
  refine half_add ?_ (y_bound ha D)
  rw [norm_smul, weightZ_norm, one_mul]
  exact discard_bound ha D

theorem signed_bound (s : Bool) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (D : Op E) :
    ‖signed s A B D‖ ≤ ‖D‖ :=
  half_sub (read_bound s ha D) (read_bound s hb D)


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
