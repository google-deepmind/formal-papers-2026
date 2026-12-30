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

public import Papers.quantum_learning_and_measurement.ReceiverSkyS2Flat
public import Papers.quantum_learning_and_measurement.ReceiverSkyS2Line
public import Papers.quantum_learning_and_measurement.ReceiverSkyS2Curve
public import Papers.quantum_learning_and_measurement.ReceiverSkyTimeBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Absolute S2 phase distances for four classes of background
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open S2 Drift

/-- `rawS2` is given by `Drift.signal series unitAction`. -/
def rawS2 := Drift.signal series unitAction
/-- `nuisance` is given by `Drift.space m series unitAction`. -/
def nuisance (m : Drift.Mask) := Drift.space m series unitAction
/-- `s2Distance` is given by `Drift.distTo m series unitAction`. -/
def s2Distance (m : Drift.Mask) := Drift.distTo m series unitAction

/-- `sumLo` is given by `569115476763711457353152121520285296053076396460418905`. -/
def sumLo : ℕ := 569115476763711457353152121520285296053076396460418905
/-- `sumHi` is given by `569115476763711457353152121520285296053076396460420105`. -/
def sumHi : ℕ := 569115476763711457353152121520285296053076396460420105

/-- The absolute scale uses the same integer samples as the relative fits. -/
theorem norm_range :
    894062564789476/10^22 < ‖rawS2‖ ∧ ‖rawS2‖ < 894062564789478/10^22 := by
  let s := Drift.run solverFlat series witnessFlat
  have ht : s.ok = true ∧ s.baseLo = sumLo ∧ s.baseHi = sumHi := by
    decide +kernel
  have hr := Drift.run_valid (p:=solverFlat) (by decide +kernel) ht.1
  have he : (sumLo:ℝ) ≤ Drift.base series ∧ Drift.base series ≤ (sumHi:ℝ) := by
    rw [← ht.2.1,← ht.2.2]
    exact ⟨hr.baseLo,hr.baseHi⟩
  rw [rawS2,Drift.init_norm _ unit_pos.le]
  have hl := mul_le_mul_of_nonneg_left he.1 unit_pos.le
  have hu := mul_le_mul_of_nonneg_left he.2 unit_pos.le
  unfold sumLo at hl
  unfold sumHi at hu
  push_cast at hl hu
  exact ⟨by linarith only [hl,unit_bounds.1], by linarith only [hu,unit_bounds.2]⟩

theorem gap_range {m : Drift.Mask} {l h : ℕ} (hb : Drift.Bracket m series l h) :
    Drift.frac l * (894062564789476/10^22) ≤ s2Distance m ∧
    s2Distance m ≤ Drift.frac h * (894062564789478/10^22) := by
  obtain ⟨a,b⟩ := Drift.metric unit_pos hb
  exact ⟨le_trans (mul_le_mul_of_nonneg_left norm_range.1.le
    (by unfold Drift.frac Drift.places; positivity)) a,
    b.trans (mul_le_mul_of_nonneg_left norm_range.2.le
    (by unfold Drift.frac Drift.places; positivity))⟩

theorem s2Free :
    89406256478/10^18 < s2Distance knownOnly ∧ s2Distance knownOnly < 89406256480/10^18 := by
  have hh := gap_range (Drift.known_bracket rangeFlat.1)
  norm_num [Drift.frac,Drift.places] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem s2Flat :
    91027890698/10^20 < s2Distance Drift.offset ∧ s2Distance Drift.offset < 91027890700/10^20 := by
  have hh := gap_range rangeFlat
  norm_num [Drift.frac,Drift.places] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem s2Line :
    60322658865/10^22 < s2Distance Drift.drift ∧ s2Distance Drift.drift < 60322658868/10^22 := by
  have hh := gap_range rangeLine
  norm_num [Drift.frac,Drift.places] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem s2Curve :
    333350203/10^22 < s2Distance S2.quadratic ∧ s2Distance S2.quadratic < 333350205/10^22 := by
  have hh := gap_range rangeCurve
  norm_num [Drift.frac,Drift.places] at hh
  constructor <;> linarith only [hh.1,hh.2]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
