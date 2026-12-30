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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationRates
public import Papers.quantum_learning_and_measurement.StopBridgeKnownLifetime
public import Papers.quantum_learning_and_measurement.StopBridgeKnownBudget
public import Papers.quantum_learning_and_measurement.StopBridgeCountedOptimal
public import Papers.quantum_learning_and_measurement.StopBridgeCountedEndpoints
public import Papers.quantum_learning_and_measurement.StopBridgeSliceMinimax
public import Papers.quantum_learning_and_measurement.StopBridgeShiftSharp
public import Papers.quantum_learning_and_measurement.StopBridgeSensitivity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
S16–S19. A qubit with a phase flip, confidence error one eighth
and positive caps at the cuts. Distance one quarter is in the ordinary
regime. Three quarters and one exercise the exceptional laws.
-/

noncomputable section
namespace QuantumLearning.PaperWitness.Certification
open Matrix Filter Metric MeasureTheory Real _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
open _root_.Papers.quantum_learning_and_measurement.Phase.Certification.Integrated
open Cuts Cuts.Build Cuts.Sequential Cuts.Sequential.Loop Cuts.Sequential.Instruments
open _root_.Papers.quantum_learning_and_measurement.Phase.Certification.Finite
open QuantumLearning.Reset.Reuse
open QuantumLearning.CombFactor hiding Register
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

/-- Abbreviation for `Fin 2`. -/
abbrev Q := Fin 2
/-- `target` is given by `diagonal fun i => if i = 0 then 1 else -1`. -/
def target : Mat Q := diagonal fun i => if i = 0 then 1 else -1
/-- `caps` is given by `⟨3,4,false,5⟩`. -/
def caps : Limit := ⟨3,4,false,5⟩
/-- Abbreviation for `1/4`. -/
abbrev ε : ℝ := 1/4
/-- Abbreviation for `1/8`. -/
abbrev η : ℝ := 1/8

theorem unitary : targetᴴ * target = 1 := by
  rw [target,diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

theorem admissible : caps.Valid ∧ ordinary Q ε ∧ allowed true η ∧ allowed false η := by
  norm_num [caps,Limit.Valid,ordinary,Q,ε,η,allowed]

theorem forward :
    Product.costOrder ((Fintype.card Q : ℝ) / ε * log (1/η)) (192*π) 1752195
      (Observations.costs target true (Known.noise target ε) η) ∧
    Product.costOrder ((Fintype.card Q : ℝ) / ε * log (1/η)) (192*π) 1752195
      (Observations.costs target false (Known.gates target ε) η) ∧
    Product.costOrder (Arc.cost (3/4) η) 961 1
      (Observations.costs target true (Known.gates target (3/4)) η) := by
  obtain ⟨_,ho,hp,hb⟩ := admissible
  exact ⟨Observations.channel_cost unitary ho.1 ho.2.1 ho.2.2.1 hp,
    Observations.unitary_cost unitary ho hb,
    Observations.special_cost unitary (by decide) (by norm_num) (by norm_num) hp⟩

theorem actual_costs :
    Price.Optimal target true (Known.noise target ε) η ((Fintype.card Q : ℝ) / ε *
        log (1/η)) (72*π) 1752195 ∧
    Price.Optimal target false (Known.gates target ε) η ((Fintype.card Q : ℝ) / ε *
        log (1/η)) (72*π) 1752195 ∧
    Price.Optimal target true (Known.gates target (3/4)) η (Arc.cost (3/4) η) 363 1 := by
  obtain ⟨_,ho,hp,hb⟩ := admissible
  exact ⟨Price.channel_cost unitary ho.1 ho.2.1 ho.2.2.1 hp,
    Price.unitary_cost unitary ho hb,
    Price.special_cost unitary (by decide) (by norm_num) (by norm_num) hp⟩

open Uniform in
theorem sum_rule :
    let total := ∑ x, information (fun t => affinity (law (tester Q 3) 1)
      (law (tester Q 3) (gate (shift x) (circle t))))
    total ≤ ENNReal.ofReal 3 ∧ total = ENNReal.ofReal 3 := by
  constructor
  · simpa only [Nat.cast_one,one_mul,Nat.cast_ofNat] using
      joint_sensitivity (Uniform.joint Q 3) (shift_balanced (D := Q))
  simpa only [Nat.cast_ofNat] using Uniform.sharp (D := Q) 3 (by decide)

theorem lifetime :
    Known.Law target true (Known.noise target ε) caps (caps.size Q) (caps.room Q) ε η ∧
    Known.Law target false (Known.gates target ε) caps (caps.size Q) (caps.room Q) ε η ∧
    Product.costOrder (Arc.cost (3/4) η) 363 1
      (Known.costs target true (Known.gates target (3/4)) caps η) := by
  obtain ⟨hl,ho,hp,hb⟩ := admissible
  exact ⟨Known.channels unitary hl ho.1 ho.2.1 ho.2.2.1 hp,
    Known.unitaries unitary hl ho hb,
    (Known.special (ε := 3/4) unitary hl (by decide) (by norm_num) (by norm_num) hp).2⟩

theorem finite_budget :
    Known.Each target (Known.noise target ε) 4 ε ∧
    Known.Each target (Known.gates target ε) 4 ε ∧
    Known.Sharp 4 (3/4) (Price.errors target (Known.gates target (3/4)) 4 (some 3)) ∧
    Known.Exact (Price.errors target (Known.gates target 1) 4 (some 3)) := by
  have ho := admissible.2.1
  exact ⟨Known.channel_rate unitary ho.1 (by decide) ho.2.1 ho.2.2.1,
    Known.unitary_rate unitary ho (by decide),
    (Price.sharp_all (b := 3) (ε := 3/4) unitary (by decide) (by norm_num) (by norm_num)
      4 (by decide)).1,
    (Price.exact_all (b := 3) (n := 4) unitary (by decide) (by decide) (by decide)).1⟩

theorem all_promises :
    Slice.Identities target (Known.noise target ε) ∧
    Slice.Identities target (Known.gates target ε) :=
  Slice.all_promises unitary (by decide) (by norm_num [ε])


end QuantumLearning.PaperWitness.Certification
end

end Papers.quantum_learning_and_measurement
