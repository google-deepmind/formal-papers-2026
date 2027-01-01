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

public import Papers.quantum_learning_and_measurement.DustUniformAngle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The gains and losses are both of first order over the entire parameter band
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

open Set MeasureTheory
open scoped ComplexConjugate


open scoped Real

variable (o : Orbit) (ho : o.Band)

theorem sector_limits :
    let p := window o ho
    32308/10^40 < p.magnitude/(2*π) ∧ p.magnitude/(2*π) < 24168/10^39 := by
  intro p
  have hp : 0 < 2*π := by positivity
  have hl : 203/10^37 ≤ p.magnitude := floor_shear o ho
  have hh : p.ξ ≤ 3037/10^37 := ceiling_size o ho
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · linarith only [hl,Real.pi_lt_d20]
  · linarith only [p.mag_bound.2,hh,Real.pi_gt_d20]

theorem band_exchange {r : ℝ} (hr : 0 < r) :
    let p := window o ho
    323/10^38 < p.missed r ∧ p.missed r < p.newly r ∧ p.newly r < 2417/10^38 := by
  intro p
  have hs : p.ξ ≤ 3037/10^37 := ceiling_size o ho
  have ht := pow_le_pow_left₀ p.nonneg hs 2
  obtain ⟨ha,hb⟩ := abs_le.mp (p.angular_bound hr)
  have ha' : 32308/10^40 < p.magnitude/(2*π) := (sector_limits o ho).1
  have hb' : p.magnitude/(2*π) < 24168/10^39 := (sector_limits o ho).2
  have hn : 6208/10^74 < p.newly r - p.missed r ∧ p.newly r - p.missed r < 38431/10^73 :=
    band_net o ho hr
  refine ⟨?_,?_,?_⟩ <;> linarith only [hn.1,hn.2,ha,hb,ha',hb',ht]

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
