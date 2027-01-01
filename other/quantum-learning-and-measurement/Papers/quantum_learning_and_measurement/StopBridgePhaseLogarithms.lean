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

public import Papers.quantum_learning_and_measurement.StopBridgePhaseInventory
public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredBroad
public import Papers.quantum_learning_and_measurement.StopBridgeControlsGlobal

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
noncomputable section
namespace QuantumLearning.StopBridge.Prices.Labs

open MeasurablePolicy
variable {m n : ℕ} {t : Tree} {B : Multiset ℕ} {F : Set (List ℕ)}
open Asymptotics Filter Topology

theorem local_prices :
    ((fun m : ℕ => sSup (inventory m) - Real.log m / 4) =O[atTop]
      (fun _ => (1:ℝ))) ∧
    ((fun m : ℕ => sSup (varying m) - (Real.log m + Real.log (Real.log m)) / 4)
      =O[atTop] (fun _ => (1:ℝ))) := by
  simp only [fixed_ratios,all_ratios]
  exact ⟨fixed_asymptotic,all_asymptotic⟩

theorem additional :
    (fun m : ℕ => (sSup (varying m) - sSup (inventory m)) - Real.log (Real.log m) / 4)
      =O[atTop] (fun _ => (1:ℝ)) := by
  simp only [fixed_ratios,all_ratios]
  exact additional_asymptotic

open _root_.Papers.quantum_learning_and_measurement.QuantumLearning.StopBridge.Circle
    Circle.Controls

theorem angular_risk :
    ∃ B : ℕ → Multiset ℕ, (∀ m, Positive (B m) ∧ (B m).sum = m) ∧
      Tendsto (fun m => optimum angular false (B m) /
        optimum angular true (B m) / Real.log m) atTop (𝓝 (1/4)) := by
  obtain ⟨S,hs,ha,_⟩ := Circle.Controls.global_price
  exact ⟨S,hs,ha⟩

end QuantumLearning.StopBridge.Prices.Labs
end

end Papers.quantum_learning_and_measurement
