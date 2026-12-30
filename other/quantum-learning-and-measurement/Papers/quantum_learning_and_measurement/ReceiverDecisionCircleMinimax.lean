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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleRandomized

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One schedule independent of the phase, achieving over 96.25 percent of the optimum
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

/-- `circularValues` is given by `{b : ℝ | ∃ R, Lab R ∧ secureCircle R b}`. -/
def circularValues := {b : ℝ | ∃ R, Lab R ∧ secureCircle R b}
/-- `circularOptimum` is given by `sSup circularValues`. -/
def circularOptimum := sSup circularValues

theorem secured_in : secured ∈ circularValues := by
  obtain ⟨u,hu,he⟩ := diagonals
  exact ⟨_,blind_lab hu.le,blind_success hu.le he⟩

theorem sharp_circle : circularOptimum ≤ (10193/10^38)^2/2 := by
  apply csSup_le ⟨_,secured_in⟩
  rintro b ⟨R,hr,h⟩
  have hn := (angle_range (circular 0) constantSky).1
  have hp := (angle_range (circular 0) constantSky).2
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith only [hp,Real.pi_pos])
  have hb := pow_le_pow_left₀ hs ((Real.sin_le hn).trans opposition_bound) 2
  linarith only [hb,opposite_phases hr h]

theorem circle_minimax :
    50001/10^73 ≤ circularOptimum ∧ circularOptimum < 5195/10^72 ∧
    (9625/10000)*circularOptimum < secured := by
  have hb : BddAbove circularValues := by
    refine ⟨5195/10^72,?_⟩
    rintro b ⟨R,hr,h⟩
    exact (ceiling_circle hr h).le
  refine ⟨le_csSup hb secured_in,?_,?_⟩
  · linarith only [sharp_circle]
  · unfold secured
    linarith only [sharp_circle]

/-- `received` is given by `WithLp.toLp 1 fun i => (inertia/(2*reduced)*duration i.1) • (solar
(last-100000) phase).incident (sampleTime i)`. -/
def received (last phase : ℝ) : Tape Times :=
  WithLp.toLp 1 fun i => (inertia/(2*reduced)*duration i.1) •
    (solar (last-100000) phase).incident (sampleTime i)

theorem received_eq (last p : ℝ) :
    received last p = circular (middle (last-100000) p) :=
  PiLp.ext (fun i => (physical_sampling (last-100000) p i).symm)

theorem all_dates (R : Sensor (Tape Times) Bool) (b last : ℝ) :
    (∀ p, ∀ x ∈ constantSky, b ≤ averageSuccess R (received last p) x - 1/2) ↔
    secureCircle R b := by
  simp only [received_eq]
  constructor
  · intro h a
    obtain ⟨p,hp⟩ := every_phase (last-100000) a
    exact hp ▸ h p
  · exact fun h p => h _

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
