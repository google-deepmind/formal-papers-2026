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

public import Papers.quantum_learning_and_measurement.DustSolar

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Displacement during a completed exposure at an arbitrary receiving epoch
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate

/-- Choose the end time of the exposure and the orbital phase freely.
All source times precede the receiving times, including the last one.
Only the two transverse components of the relative position enter here. -/
theorem solar_history (last phase : ℝ) (b : ℂ) (hb : ‖b‖ = diameter) :
    let o := solar (last-finish) phase
    Radiates o.source o.incident ∧
    o.epoch + finish = last ∧
    (∀ t ∈ Icc 0 finish, o.epoch+t-o.delay < o.epoch+t ∧ o.epoch+t ≤ last) ∧
    ∃ x v, Trajectory vacuum o.incident finish x v ∧ x 0 = b ∧ v 0 = 0 ∧
      (∀ y u, Trajectory vacuum o.incident finish y u → y 0 = b → u 0 = 0 →
        EqOn x y (Icc 0 finish) ∧ EqOn v u (Icc 0 finish)) ∧
      (∀ y u, Trajectory vacuum absent finish y u → y 0 = b → u 0 = 0 →
        (∀ t ∈ Ioc 0 finish, x t ≠ y t) ∧
        3/10^41 ≤ ‖x finish-y finish‖ ∧ ‖x finish-y finish‖ ≤ 228/10^42) := by
  intro o
  have h := o.past_exposure (in_band _ _) b hb
  refine ⟨h.1,sub_add_cancel _ _,?_,h.2⟩
  intro t ht
  have hd : 0 < o.delay := show 0 < flight by norm_num [flight,distance,light]
  exact ⟨sub_lt_self _ hd,show last-finish+t ≤ last by linarith only [ht.2]⟩

/-- The background law is shared and the pair may already be in motion. -/
theorem solar_background (epoch phase : ℝ) {B : ℝ → ℂ → ℂ → ℂ} {F x v y u : ℝ → ℂ}
    {T : ℝ} (hT : 0 < T)
    (h : Trajectory B (F + (solar epoch phase).incident) T x v)
    (g : Trajectory B F T y u) (hx : ∀ t ∈ Icc 0 T, x t ≠ 0) :
    (coincidences x y T).Finite ∧ ∃ a ∈ Ico 0 T, ∀ t ∈ Ioo a T, x t ≠ y t :=
  ⟨(solar epoch phase).finite (live _ _) h g hx,
    (solar epoch phase).separates (live _ _) h g hT (hx T (right_mem_Icc.mpr hT.le))⟩

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
