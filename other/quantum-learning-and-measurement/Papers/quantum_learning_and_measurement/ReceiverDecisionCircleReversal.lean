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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleMajorant

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A constant orientation for each half and a right-angle rotation at the midpoint
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

/-- `orientations` is given by `fun i => if i.2 then u else Complex.I*u`. -/
def orientations (u : ℂ) : Times → ℂ := fun i => if i.2 then u else Complex.I*u

theorem allowed_orientations {u : ℂ} (hu : ‖u‖ ≤ 1) (i : Times) : ‖orientations u i‖ ≤ 1 := by
  unfold orientations
  split
  · exact hu
  · rw [norm_mul,Complex.norm_I,one_mul]
    exact hu

theorem echo (u : ℂ) (x : Tape Times) : phaseSum (orientations u) x =
    ∑ i : Tick, quadrupole u (x (i,true) - x (i,false)) := by
  rw [phaseSum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  change quadrupole u (x (i,true)) + quadrupole (Complex.I*u) (x (i,false)) = _
  rw [right_angle]
  exact (map_sub (quadLinear u) _ _).symm

theorem cancels (u : ℂ) {x : Tape Times} (hx : x ∈ constantSky) :
    phaseSum (orientations u) x = 0 := by
  obtain ⟨v,rfl⟩ := hx
  rw [echo]
  apply Finset.sum_eq_zero
  intro i _
  change quadLinear u (weight i • v - weight i • v) = 0
  rw [sub_self,map_zero]

/-- `oscillation` is given by `⟨-major * Real.sin a,-minor * Real.cos a⟩`. -/
def oscillation (a : ℝ) : ℂ := ⟨-major * Real.sin a,-minor * Real.cos a⟩

theorem difference (a : ℝ) (i : Tick) :
    circular a (i,true)-circular a (i,false) =
      (2*weight i*Real.sin (turn i)) • oscillation a := by
  change weight i • orbitWave (a+turn i) - weight i • orbitWave (a-turn i) = _
  apply Complex.ext <;>
    simp only [orbitWave,oscillation,Complex.real_smul,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub] <;> ring

theorem paired_phase (u : ℂ) {x : Tape Times} (hx : x ∈ constantSky) (a : ℝ) :
    phaseSum (orientations u) (x+circular a) =
      oddMoment * quadrupole u (oscillation a) := by
  have he : phaseSum (orientations u) (x+circular a) =
      phaseSum (orientations u) x + phaseSum (orientations u) (circular a) := by
    rw [phaseSum,phaseSum,phaseSum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact map_add (quadLinear (orientations u i)) (x i) (circular a i)
  rw [he,cancels u hx,zero_add,echo,oddMoment,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [difference]
  exact map_smul (quadLinear u) _ _

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
