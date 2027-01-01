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

public import Papers.quantum_learning_and_measurement.DustEpoch
public import Papers.quantum_learning_and_measurement.DustRetarded

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A pair released at any time, with a unique history and a phase-independent displacement
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
namespace Orbit
variable (o : Orbit)

theorem past_exposure (ho : o.Band) (b : ℂ) (hb : ‖b‖ = diameter) :
    Radiates o.source o.incident ∧
    ∃ x v, Trajectory vacuum o.incident finish x v ∧ x 0 = b ∧ v 0 = 0 ∧
      (∀ y u, Trajectory vacuum o.incident finish y u → y 0 = b → u 0 = 0 →
        EqOn x y (Icc 0 finish) ∧ EqOn v u (Icc 0 finish)) ∧
      (∀ y u, Trajectory vacuum absent finish y u → y 0 = b → u 0 = 0 →
        (∀ t ∈ Ioc 0 finish, x t ≠ y t) ∧
        3/10^41 ≤ ‖x finish-y finish‖ ∧ ‖x finish-y finish‖ ≤ 228/10^42) := by
  have ht := right_mem_Icc.mpr duration_pos.le
  have he := o.regular duration_pos.le (o.duration ho ht)
  obtain ⟨x,v,h,hx,hv⟩ := he.from_rest b
  refine ⟨o.radiates,x,v,h,hx,hv,fun _ _ g hy hu =>
    he.unique h g (hx.trans hy.symm) hv hu,?_⟩
  intro y u g hy hu
  have h0 (t : ℝ) (h' : t ∈ Icc 0 finish) : y t = b := by
    have hr := motion_eq g (by unfold absent; exact continuous_const) hy hu h'
    simpa only [evolve,shear,forcing,pull,absent,zero_mul,smul_zero,
      intervalIntegral.integral_zero,add_zero] using hr
  rw [h0 _ ht]
  have hb' := norm_pos_iff.mp (hb.symm ▸ diameter_pos : 0 < ‖b‖)
  refine ⟨?_,o.final_size ho h hx hv hb⟩
  intro t h'
  rw [h0 t (Ioc_subset_Icc_self h')]
  exact o.all_times ho h hx hv hb' t h'

end Orbit

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
