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

public import Papers.quantum_learning_and_measurement.StopBridgeCoupled

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}

namespace Carry
variable {i j : ℕ}

theorem coupled_plan (v : Fin s.R → ℕ) (z : Ω) (F : Trial s n → Ω) (a : ℝ) :
    Plan true Ω (reserveStock s v) (coupled v z F a) := by
  induction n generalizing v with
  | zero =>
    rw [coupled_const z (F Fin.elim0) F a (takeOr_start v z F)]
    exact idle true (reserve_pos s v) _
  | succ n ih =>
    by_cases hv : ∀ i, 0 < v i
    · rw [coupled_step hv]
      refine .run _ (stock_allowed hv) ?_
      intro i b
      rw [stock_erase hv]
      exact ih _ _
    rw [coupled_const z z F a (takeOr_skip hv z F)]
    exact idle true (reserve_pos s v) _

/-- Abbreviation for `Option (Trial s (attempts m))`. -/
abbrev Output (m : ℕ) (s : Schedule) := Option (Trial s (attempts m))

/-- `completed` is given by `takeOr (supply m s) none some`. -/
def completed (m : ℕ) (s : Schedule) : Trial s (attempts m) → Output m s :=
  takeOr (supply m s) none some

/-- `stopped` is given by `coupled (supply m s) none some a`. -/
def stopped (m : ℕ) (s : Schedule) (a : ℝ) : Output m s → ℝ → ℝ :=
  coupled (supply m s) none some a

/-- `report` in the companion construction. -/
def report (m : ℕ) (s : Schedule) (a : ℝ) : Output m s → ℝ
  | none => a
  | some ω => estimate s (attempts m) a ω

theorem stopped_plan (m : ℕ) (s : Schedule) (a : ℝ) :
    Plan true (Output m s) (remaining m s) (stopped m s a) := by
  refine (coupled_plan (supply m s) none some a).waste ?_
  intro i hi
  rw [(Multiset.mem_replicate.mp hi).2]
  decide

theorem completed_good {ω : Trial s (attempts m)} (hω : ¬ Over m s (digits ω)) :
    completed m s ω = some ω := by
  rw [completed,takeOr,← played,ite_eq_left (actual_enough hω).1]

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
