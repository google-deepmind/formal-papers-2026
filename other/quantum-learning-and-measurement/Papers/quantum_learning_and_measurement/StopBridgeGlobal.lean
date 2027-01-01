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

public import Papers.quantum_learning_and_measurement.StopBridgeRiskSqueeze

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

open Carry
variable (S : Sequence)

variable {d : ℝ → ℝ}

theorem declared_energy (hd : Loss d) (ht : Continuous d) :
    Tendsto (fun m => minimax d false (full m (S.schedule m)) * W m (S.schedule m))
      atTop (𝓝 1) := by
  have hh := (declared_asymptotic S hd ht).mul S.ratio
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [stages S] with m h
  rw [mul_assoc]
  exact congrArg (_ * ·) (mul_div_cancel₀ _ h.declared_pos.ne')

theorem minimax_ratio (hd : Loss d) (ht : Continuous d) :
    Tendsto (fun m => minimax d false (full m (S.schedule m)) /
      minimax d true (full m (S.schedule m)) / Real.log m) atTop (𝓝 (1/4)) := by
  have hh := ((declared_asymptotic S hd ht).div
    (stopped_asymptotic S hd ht) one_ne_zero).mul S.asymptotic
  rw [div_one,one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [stages S] with m h
  have hp := h.declared_pos
  have ht' := (S.schedule m).positive
  rw [Pi.div_apply,precision_eq]
  field_simp

theorem both_rates (hd : Loss d) (ht : Continuous d) :
    Tendsto (fun m => minimax d false (full m (S.schedule m)) * W m (S.schedule m))
        atTop (𝓝 1) ∧
      Tendsto (fun m => minimax d true (full m (S.schedule m)) *
        ((attempts m : ℝ) * (S.schedule m).H^2)) atTop (𝓝 1) ∧
      Tendsto (fun m => minimax d false (full m (S.schedule m)) /
        minimax d true (full m (S.schedule m)) / Real.log m) atTop (𝓝 (1/4)) :=
  ⟨declared_energy S hd ht,stopped_asymptotic S hd ht,minimax_ratio S hd ht⟩

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
