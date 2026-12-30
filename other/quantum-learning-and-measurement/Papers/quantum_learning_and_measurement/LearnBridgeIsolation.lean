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

public import Papers.quantum_learning_and_measurement.LearnBridgeDressed
public import Papers.quantum_learning_and_measurement.LearnBridgeMixError

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The randomized conjugates average to the requested drive
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

/-- `oriented` is given by `(-Complex.I) • (rotate j * pauli k * rotate j * lift D)`. -/
def oriented (j k : Fin 3) (D : Op E) := (-Complex.I) •
  (rotate j * pauli k * rotate j * lift D)

omit [CompleteSpace E] in
theorem oriented_center (j : Fin 3) (D : Op E) : oriented j j D = component 2 D := by
  rw [oriented, rotate_pauli]
  rfl

theorem gate_pauli (j k : Fin 3) (g : Choice) :
    star (gate j g : Op (Q E)) * pauli k * gate j g =
      signs g k • (rotate j * pauli k * (rotate j : Op (Q E))) := by
  rw [star_gate, gate, ← mul_assoc, mul_assoc (rotate j), mul_assoc (rotate j),
    pulse_pauli, mul_smul_comm, smul_mul_assoc]

theorem dressed_component (j k : Fin 3) (g : Choice) (D : Op E) :
    star (gate j g) * component k D * gate j g = signs g k • oriented j k D := by
  rw [component, mul_smul_comm, smul_mul_assoc, ← mul_assoc, mul_assoc _ (lift D),
    ← gate_lift, ← mul_assoc, gate_pauli, smul_mul_assoc, smul_comm]
  rfl

theorem dressed_eq (M : Bath E a) (j : Fin 3) (g : Choice) (t : ℝ) :
    dressed M j g t = ∑ k, signs g k • oriented j k (M.field k t) := by
  rw [dressed, raw, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => dressed_component _ _ _ _

theorem isolate_generator (M : Bath E a) (j : Fin 3) (hx : |x| ≤ 1) (t : ℝ) :
    (lottery j hx).average (fun g => dressed M j g t) = x • component 2 (M.field j t) := by
  simp only [Lottery.average, lottery, dressed_eq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, isolate]
  simp [oriented_center]

theorem isolate_channel (M : Bath E a) (j : Fin 3) (hx : |x| ≤ 1) (hl : l ≤ r) :
    ‖(lottery j hx).average (fun g => channel (dressed M j g) l r) -
      channel (focus M j (fun _ => x)) l r‖ ≤
    2 * tail (6*a*(r-l)) 2 := by
  have hh := mix_error (lottery j hx) (dressed_generator M j) (dressed_skew M j)
    (focus_generator M j (f := fun _ => x) ⟨measurable_const, fun _ => hx⟩)
    (focus_skew _ _ _) hl
  simp only [isolate_generator, focus, sub_self, norm_zero, mul_zero, add_zero,
    show 2*(3*a) = 6*a by ring] at hh
  exact hh


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
