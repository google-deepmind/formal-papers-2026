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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpreadEscape
public import Papers.quantum_learning_and_measurement.LearnBridgeLabDiffusion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The spreading family converges operationally to vacuum while the atoms do not
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary
namespace Examples
open Calibration Spectrum Lab
variable {n : ℕ} {G r w : ℝ}

theorem spread_diffuses (hr : 0 < r) : Diffuses atTop spread r := by
  intro ε he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*r/ε))] with n hn
  intro w
  refine (spread_band n w hr).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  have h : 2*r/ε < (n:ℝ) := hn
  linarith [(div_lt_iff₀ he).mp h]

theorem operational_limit (hg : 0 < G) :
    Tendsto (fun n => distance G id (spread n) (Bands.vacuum Unit zero_le_one)) atTop (𝓝 0) :=
  (vacuum_iff hg zero_le_one zero_lt_one).mpr (spread_diffuses zero_lt_one)

theorem operational_signal (hg : 0 < G) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ distance G id (point n) (Bands.vacuum Unit zero_le_one) := by
  obtain ⟨C,hc,h⟩ := local_vacuum Unit hg (zero_le_one : (0:ℝ) ≤ 1)
  refine ⟨1/C,by positivity,fun n => (div_le_iff₀' hc).mpr ?_⟩
  exact (point_band n zero_lt_one).symm.trans_le (h _ _)


end Examples
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
