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

public import Papers.quantum_learning_and_measurement.StopBridgeSettings

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fields of `Segment` for the companion construction: `length`, `positive`, `menu`. -/
structure Segment (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- `Segment.length` has type `ℕ`. -/
  length : ℕ
  /-- `Segment.positive` has type `0 < length`. -/
  positive : 0 < length
  /-- `Segment.menu` has type `ℕ → Menu E`. -/
  menu : ℕ → Menu E

namespace Segment
variable (s : Segment E)

/-- `Permitted` is given by `∀ j, a j ∈ (s.menu j).choices`. -/
def Permitted (a : ℕ → Gate E) := ∀ j, a j ∈ (s.menu j).choices

/-- `width` is given by `∑ j ∈ range s.length, (s.menu j).width v`. -/
def width (v : E) := ∑ j ∈ range s.length, (s.menu j).width v

/-- `rates` is given by `{z | ∃ a : ℕ → Gate E, s.Permitted a ∧ ∃ u : ∀ j, (a j).Pair, ∑ j ∈ range
s.length, (a j).gain (u j) = z}`. -/
def rates : Set (E →L[ℝ] ℝ) :=
  {z | ∃ a : ℕ → Gate E, s.Permitted a ∧
    ∃ u : ∀ j, (a j).Pair, ∑ j ∈ range s.length, (a j).gain (u j) = z}

theorem rates_image : s.rates = (fun r : ℕ → E →L[ℝ] ℝ => ∑ j ∈ range s.length, r j) ''
    {r | ∀ j, r j ∈ responses (s.menu j).choices} := by
  ext z
  constructor
  · rintro ⟨a,ha,u,rfl⟩
    exact ⟨fun j => (a j).gain (u j), fun j => ⟨a j, ha j, u j, rfl⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    choose a ha u hu using (show ∀ j, r j ∈ responses (s.menu j).choices from hr)
    exact ⟨a,ha,u,sum_congr rfl fun j _ => hu j⟩

theorem rates_compact : IsCompact s.rates := by
  rw [s.rates_image]
  exact (isCompact_pi_infinite (s := fun j => responses (s.menu j).choices)
    fun j => (s.menu j).compact).image (by fun_prop)

theorem width_nonnegative (v : E) : 0 ≤ s.width v :=
  sum_nonneg fun j _ => (s.menu j).nonnegative v

theorem width_ge {a : ℕ → Gate E} (ha : s.Permitted a) (v : E) :
    ∑ j ∈ range s.length, (a j).width v ≤ s.width v :=
  sum_le_sum fun j _ => (s.menu j).width_le (ha j) v

theorem square_ge {a : ℕ → Gate E} (ha : s.Permitted a) (v : E) :
    (∑ j ∈ range s.length, (a j).width v)^2 ≤ s.width v ^ 2 :=
  pow_le_pow_left₀ (sum_nonneg fun j _ => (a j).width_nonneg _) (s.width_ge ha v) _

/-- `best` is given by `(s.menu j).best v`. -/
def best (v : E) (j : ℕ) := (s.menu j).best v

theorem best_permitted (v : E) : s.Permitted (s.best v) := fun j => (s.menu j).best_mem v

theorem width_best (v : E) : ∑ j ∈ range s.length, (s.best v j).width v = s.width v := rfl

/-- `fixed` is given by `Block.fixed s.length s.positive a`. -/
def fixed (a : ℕ → Gate E) := Block.fixed s.length s.positive a

theorem gain_fixed (a : ℕ → Gate E) (u : (s.fixed a).Controls)
    {q : ℕ → ℝ} (hq : StopTail.IsLaw 1 q) :
    (s.fixed a).gain u q = ∑ j ∈ range s.length, (a j).gain (u j) := by
  change (∑ i ∈ range 1, √(StopTail.tail 1 q i) • ((s.fixed a).response u i)) = _
  rw [sum_range_one, hq.tail_zero, Real.sqrt_one,one_smul]
  change (∑ j ∈ Ico 0 s.length, (a j).gain (u j)) = _
  rw [Nat.Ico_zero_eq_range]

theorem value_le {a : ℕ → Gate E} (ha : s.Permitted a) (T : Layout E) (v : E) :
    (Layout.fixed s.length s.positive a T).value v ≤ s.width v ^ 2 + T.value v := by
  rw [Layout.fixed_value]
  exact add_le_add_left (s.square_ge ha v) _

theorem value_best (v : E) (T : Layout E) :
    (Layout.fixed s.length s.positive (s.best v) T).value v = s.width v ^ 2 + T.value v := by
  rw [Layout.fixed_value, s.width_best]

end Segment
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
