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

public import Papers.quantum_learning_and_measurement.StopBridgeCoupledError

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

namespace Stage
variable (h : Stage m s)
include h

variable {d : ℝ → ℝ}
open Carry

theorem stopped_guarantee (hd : Loss d) :
    Guarantees d true (full m s) ((1 + slack m) / precision m s + penalty m) := by
  have hb := add_nonneg (budget_nonneg m s)
    (mul_nonneg (sq_nonneg π) (show 0 ≤ tailBound m from (Real.exp_pos _).le))
  have hc := h.withPilot hd hb (stopped m s) (report m s) (stopped_plan m s)
    (fun _ _ hx => conditional hd h hx)
  rw [← h.decompose] at hc
  refine hc.weaken ?_
  rw [Carry.budget,penalty]
  exact le_of_eq (by ring)

theorem stopped_risk (hd : Loss d) (ht : Continuous d) :
    1 / (1 + (1 + Real.log m / 4) * W m s) ≤ minimax d true (full m s) ∧
      minimax d true (full m s) ≤ (1 + slack m) / precision m s + penalty m :=
  ⟨h.flexible_lower hd ht,(h.stopped_guarantee hd).le hd ht⟩

theorem positive (hd : Loss d) (ht : Continuous d) (flex : Bool) :
    0 < minimax d flex (full m s) := by
  apply lt_of_lt_of_le _ (h.information_lower hd ht flex)
  exact one_div_pos.mpr (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (rate_nonneg _ _) (Nat.cast_nonneg _)))

end Stage
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
