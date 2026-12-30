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

public import Papers.quantum_learning_and_measurement.DustPolarizations

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Motion due to earlier emission at every nonzero aspect
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
namespace Orbit
variable (o : Orbit)

/-- Nondegenerate source, seen away from the edge-on direction. -/
structure Active : Prop where
  /-- `Active.radius` has type `o.radius ≠ 0`. -/
  radius : o.radius ≠ 0
  /-- `Active.frequency` has type `o.omega ≠ 0`. -/
  frequency : o.omega ≠ 0
  /-- `Active.coupling` has type `o.weight ≠ 0`. -/
  coupling : o.weight ≠ 0
  /-- `Active.projection` has type `o.aspect ≠ 0`. -/
  projection : o.aspect ≠ 0

theorem radiative (h : o.Active) (t : ℝ) : o.incident t ≠ 0 := by
  apply norm_pos_iff.mp
  refine lt_of_lt_of_le ?_ (o.minimum_amplitude t)
  have ha : o.strength ≠ 0 := by
    unfold strength
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h.coupling)
      (pow_ne_zero 2 h.radius)) (pow_ne_zero 4 h.frequency)
  exact mul_pos (abs_pos.mpr ha) (abs_pos.mpr (mul_ne_zero (by norm_num) h.projection))

variable {B : ℝ → ℂ → ℂ → ℂ} {F x v y u : ℝ → ℂ} {T : ℝ}

theorem separates (ho : o.Active) (h : Trajectory B (F + o.incident) T x v)
    (g : Trajectory B F T y u) (hT : 0 < T) (hx : x T ≠ 0) :
    ∃ a ∈ Ico 0 T, ∀ s ∈ Ioo a T, x s ≠ y s :=
  earlier_motion h g ⟨hT,le_rfl⟩ hx (by
    simpa only [Pi.add_apply,ne_eq,add_eq_left] using o.radiative ho T)

theorem finite (ho : o.Active) (h : Trajectory B (F + o.incident) T x v)
    (g : Trajectory B F T y u) (hx : ∀ t ∈ Icc 0 T, x t ≠ 0) :
    (coincidences x y T).Finite :=
  finite_matches h g hx (fun t _ => by
    simpa only [Pi.add_apply,ne_eq,add_eq_left] using o.radiative ho t)

theorem retarded_history (ho : o.Active) (hd : 0 < o.delay) (hT : 0 < T)
    (h : Trajectory B o.incident T x v) (g : Trajectory B absent T y u) (hx : x T ≠ 0) :
    Radiates o.source o.incident ∧
    ∃ a ∈ Ico 0 T, ∀ t ∈ Ioo a T, o.epoch+t-o.delay < o.epoch+t ∧ x t ≠ y t := by
  have hw := earlier_motion h g (show T ∈ Ioc 0 T from ⟨hT,le_rfl⟩) hx (o.radiative ho T)
  obtain ⟨a,ha,hs⟩ := hw
  exact ⟨o.radiates,a,ha,fun t ht => ⟨sub_lt_self _ hd,hs t ht⟩⟩

end Orbit

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
