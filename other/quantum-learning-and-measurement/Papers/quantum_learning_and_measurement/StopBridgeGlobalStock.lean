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

public import Papers.quantum_learning_and_measurement.StopBridgeGlobal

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



open scoped Classical in
/-- `stock` is given by `if Stage m (canonical.schedule m) then full m (canonical.schedule m) else
Multiset.replicate m 1`. -/
def stock (m : ℕ) : Multiset ℕ :=
  if Stage m (canonical.schedule m) then full m (canonical.schedule m)
  else Multiset.replicate m 1

open scoped Classical in
theorem legal_stock (m : ℕ) : Positive (stock m) ∧ (stock m).sum = m := by
  unfold stock
  split
  · rename_i h
    exact ⟨full_pos _ _,h.full_budget⟩
  refine ⟨fun i hi => ?_,by simp⟩
  rw [(Multiset.mem_replicate.mp hi).2]
  decide

open scoped Classical in
theorem stock_gain {d : ℝ → ℝ} (hd : Loss d) (ht : Continuous d) :
    Tendsto (fun m => minimax d false (stock m) / minimax d true (stock m) / Real.log m)
      atTop (𝓝 (1/4)) := by
  refine (minimax_ratio canonical hd ht).congr' ?_
  filter_upwards [stages canonical] with m h
  rw [stock,ite_eq_left h]

open scoped Classical in
theorem stock_positive {d : ℝ → ℝ} (hd : Loss d) (ht : Continuous d) :
    ∀ᶠ m in atTop, ∀ flex, 0 < minimax d flex (stock m) := by
  filter_upwards [stages canonical] with m h
  rw [stock,ite_eq_left h]
  exact h.positive hd ht

open scoped Classical in
theorem square_chord_continuous : Continuous chord :=
  continuous_const.mul (continuous_const.sub Real.continuous_cos)

open scoped Classical in
theorem angular_gain :
    Tendsto (fun m => minimax angular false (stock m) /
      minimax angular true (stock m) / Real.log m) atTop (𝓝 (1/4)) :=
  stock_gain angle_loss angular_continuous

open scoped Classical in
theorem chord_gain :
    Tendsto (fun m => minimax chord false (stock m) /
      minimax chord true (stock m) / Real.log m) atTop (𝓝 (1/4)) :=
  stock_gain chord_loss square_chord_continuous

open scoped Classical in
theorem global_price :
    ∃ D : ℕ → Multiset ℕ, (∀ m, Positive (D m) ∧ (D m).sum = m) ∧
      Tendsto (fun m => minimax angular false (D m) /
        minimax angular true (D m) / Real.log m) atTop (𝓝 (1/4)) ∧
      Tendsto (fun m => minimax chord false (D m) /
        minimax chord true (D m) / Real.log m) atTop (𝓝 (1/4)) :=
  ⟨stock,legal_stock,angular_gain,chord_gain⟩

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
