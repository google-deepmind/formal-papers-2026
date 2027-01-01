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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinNorm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Accumulation of gate and downstream readout errors
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
variable {A A' B B' : Action (Q E)} {D D' : Op E} {ε δ : ℝ}

theorem apply_diff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L M : V →L[ℂ] V} {u v : V} (hl : ‖L‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hc : ‖L - M‖ ≤ ε) (hd : ‖u - v‖ ≤ δ) : ‖L u - M v‖ ≤ ε+δ := by
  have hh : ‖(L-M) v‖ ≤ ε :=
    ((L-M).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hc)
  have he : L u - M v = (L-M) v + L (u-v) := by
    change _ = L v - M v + _
    rw [map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hh ((apply_bound hl _).trans hd))

theorem discard_diff (ha : ‖A‖ ≤ 1) (hd : ‖D'‖ ≤ 1) (hc : ‖A - A'‖ ≤ ε)
    (he : ‖D - D'‖ ≤ δ) : ‖discard A D - discard A' D'‖ ≤ ε+δ := by
  rw [discard, discard, ← pull_sub]
  refine (pull_bound norm_prepZ _).trans
    (apply_diff (V := Op (Q E)) (L := A) (M := A') ha ((lift_bound D').trans hd) hc ?_)
  rw [← map_sub]
  exact (lift_bound _).trans he

theorem y_diff (ha : ‖A‖ ≤ 1) (hd : ‖D'‖ ≤ 1) (hc : ‖A - A'‖ ≤ ε)
    (he : ‖D - D'‖ ≤ δ) : ‖measureY A D - measureY A' D'‖ ≤ ε+δ := by
  rw [measureY, measureY, ← pull_sub]
  refine (pull_bound norm_prepX _).trans
    (apply_diff (V := Op (Q E)) (L := A) (M := A') ha ((measure_bound D').trans hd) hc ?_)
  rw [← mul_sub, ← map_sub]
  exact (measure_bound _).trans he

theorem read_diff (s : Bool) (ha : ‖A‖ ≤ 1) (hd : ‖D'‖ ≤ 1) (hc : ‖A - A'‖ ≤ ε)
    (he : ‖D - D'‖ ≤ δ) : ‖read s A D - read s A' D'‖ ≤ ε+δ := by
  rw [read, read, ← smul_sub, add_sub_add_comm, ← smul_sub]
  refine half_add ?_ (y_diff ha hd hc he)
  rw [norm_smul, weightZ_norm, one_mul]
  exact discard_diff ha hd hc he

theorem signed_diff (s : Bool) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hd : ‖D'‖ ≤ 1)
    (hc : ‖A - A'‖ ≤ ε) (hc' : ‖B - B'‖ ≤ ε) (he : ‖D - D'‖ ≤ δ) :
    ‖signed s A B D - signed s A' B' D'‖ ≤ ε+δ := by
  rw [signed, signed, ← smul_sub, sub_sub_sub_comm]
  exact half_sub (read_diff s ha hd hc he) (read_diff s hb hd hc' he)


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
