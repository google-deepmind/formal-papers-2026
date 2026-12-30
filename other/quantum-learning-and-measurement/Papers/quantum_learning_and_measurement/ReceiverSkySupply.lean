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

public import Papers.quantum_learning_and_measurement.ReceiverSkyMassScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# What the total accreted mass does and does not determine
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- A total mass budget, with disjoint contributions from the specified
model and from material whose crossing is unchanged under the intervention. -/
def FitsSupply (last phase r M G : ℝ) : Prop :=
  ∃ exposed other : ℝ, 0 ≤ exposed ∧ 0 ≤ other ∧
    exposed * Grain.fraction r (withWave (Uniform.experiment last phase) r) + other = M ∧
    G = exposed * Grain.fraction r (gained (Uniform.experiment last phase) r)

/-- The sharp identification interval follows even if the epoch, phase,
radius, impact law and encounter rule for the eligible population are fixed.
Only the fraction of the total delivered mass in that population is unknown. -/
theorem supply_interval (last phase : ℝ) {r M G : ℝ} (hr : 0 < r) :
    FitsSupply last phase r M G ↔
    G ∈ Icc 0 (M * causedShare (Uniform.experiment last phase) r) := by
  let p := Uniform.experiment last phase
  have hp : 0 < Grain.fraction r (withWave p r) := (share_bounds last phase hr).2.2.2.2
  have hs : 0 < causedShare p r := lt_trans (by norm_num) (share_bounds last phase hr).1
  constructor
  · rintro ⟨m,u,hm,hu,hM,hG⟩
    rw [hG,← (attributed_identity last phase hr m).1]
    refine ⟨mul_nonneg (mul_nonneg hm hp.le) hs.le,mul_le_mul_of_nonneg_right ?_ hs.le⟩
    linarith only [hu,hM]
  · rintro ⟨h₀,h₁⟩
    let D := G / causedShare p r
    have hd : D ≤ M := (div_le_iff₀ hs).mpr h₁
    let c : Cohort := ⟨last,phase,r,hr,D,div_nonneg h₀ hs.le⟩
    obtain ⟨m,hm,hD,hG,_⟩ := c.historical
    refine ⟨m,M-D,hm,sub_nonneg.mpr hd,?_,?_⟩
    · change _ * Grain.fraction c.radius (withWave c.run c.radius) + _ = _
      rw [hD]
      exact add_sub_cancel _ _
    · exact (div_mul_cancel₀ G hs.ne').symm.trans hG

/-- For the same positive supply the model admits zero attribution and
strictly positive attribution, with identical delivered mass. -/
theorem same_supply (last phase : ℝ) {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    FitsSupply last phase r M 0 ∧ ∃ G, 0 < G ∧ FitsSupply last phase r M G := by
  let g := M * causedShare (Uniform.experiment last phase) r
  have hg : 0 < g := mul_pos hM (lt_trans (by norm_num) (share_bounds last phase hr).1)
  exact ⟨(supply_interval last phase hr).mpr ⟨le_rfl,hg.le⟩,g,hg,
    (supply_interval last phase hr).mpr ⟨hg.le,le_rfl⟩⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
