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

public import Papers.quantum_learning_and_measurement.LearnBridgePlacement

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pulse schedules and the ordered product of integrated fields
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x a : ℝ} {m n k : ℕ}
variable {M : Bath E a} {f : ℝ → ℝ} {j : Fin 3} {l r T : ℝ}
variable {p q : ℕ} {J : Letters n} {s : Fin n → Bool}
  {g : Fin n → ℝ → ℝ}

theorem lead_order {P : Fin n → Pulse E R} (hs : ∀ i, (P i).side = s i) (xs : List (Fin n)) :
    lead (xs.map P) = ((arrange s xs).map (fun i => (P i).D)).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons, lead, List.foldr_cons, put, hs, ← lead, ih, arrange]
    split <;> simp

/-- `program` is given by `(schedule r).map fun i => cellPulse M (J i) (show Envelope (g i) from
hg i) (s i) hT (r i)`. -/
def program (M : Bath E a) (J : Letters n) (s : Fin n → Bool) (hT : 0 < T)
    (r : Cells n m) (hg : Legal g) : List (Pulse E (a*step T m)) :=
  (schedule r).map fun i => cellPulse M (J i) (show Envelope (g i) from hg i) (s i) hT (r i)

theorem program_length (M : Bath E a) (J : Letters n) (s : Fin n → Bool)
    (hT : 0 < T) (r : Cells n m) (hg : Legal g) :
    (program M J s hT r hg).length = n := by
  rw [program, List.length_map, (schedule_perm r).length_eq, inputs, List.length_ofFn]

theorem program_lead (M : Bath E a) (J : Letters n) {r : Cells n m} (hs : Compatible s r)
    (hT : 0 < T) (hg : Legal g) :
    lead (program M J s hT r hg) =
    (List.ofFn fun i => ∫ t in cell T (r i), weighted M (J i) (g i) t).prod := by
  rw [program, lead_order (s := s) (fun _ => rfl), arrange_schedule hs, inputs,
    List.map_ofFn]
  rfl

theorem program_bound (M : Bath E a) (J : Letters n) (s : Fin n → Bool)
    (ha : 0 ≤ a) (hT : 0 < T) {r : Cells n m} (hr : Function.Injective r) (hg : Legal g) :
    (a*step T m+a*step T m)*(program M J s hT r hg).length ≤ 2*a*T := by
  rw [program_length]
  have hn : n ≤ m := by simpa using Fintype.card_le_of_injective r hr
  rcases eq_or_ne m 0 with hm | hm
  · have hn0 : n = 0 := Nat.eq_zero_of_le_zero (hm ▸ hn)
    simp only [hn0, Nat.cast_zero, mul_zero]
    positivity
  have hh := step_pos hT (Nat.pos_of_ne_zero hm)
  have he : step T m*m = T := div_mul_cancel₀ _ (by exact_mod_cast hm)
  refine (mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ m by exact_mod_cast hn) (by positivity)).trans_eq
      ?_
  linear_combination 2*a*he


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
