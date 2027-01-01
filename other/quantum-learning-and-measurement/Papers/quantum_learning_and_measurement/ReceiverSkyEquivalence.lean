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

public import Papers.quantum_learning_and_measurement.ReceiverSkyDistinct
public import Papers.quantum_learning_and_measurement.ReceiverSkySize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equivalence of records and dust histories for the same incident field
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- `History` is given by `Trajectory vacuum (solar (last-finish) p).incident finish x v ∧ x 0 = b
∧ v 0 = 0`. -/
def History (last p : ℝ) (b : ℂ) (x v : ℝ → ℂ) :=
  Trajectory vacuum (solar (last-finish) p).incident finish x v ∧ x 0 = b ∧ v 0 = 0

theorem equivalence {last p q : ℝ} {b : ℂ} (hb : ‖b‖ = diameter)
    {x v y w : ℝ → ℂ} (hx : History last p b x v) (hy : History last q b y w) :
    EqOn x y (Icc 0 finish) ↔
      observed (middle (last-finish) p) = observed (middle (last-finish) q) := by
  rw [record_eq_iff]
  constructor
  · intro he
    have h0 : x 0 ≠ 0 := by rw [hx.2.1,← norm_pos_iff,hb]; exact diameter_pos
    exact path_imp_record (F:=0) (B:=vacuum) (v:=v) (u:=w) (by norm_num [finish]) h0
      (by rw [zero_add]; exact hx.1) (by rw [zero_add]; exact hy.1) he
  intro h
  obtain ⟨_,_,_,z,u,_,_,_,hz,_⟩ := solar_history last p b hb
  have hg := hy.1
  rw [← record_imp_wave h] at hg
  exact (hz x v hx.1 hx.2.1 hx.2.2).1.symm.trans (hz y w hg hy.2.1 hy.2.2).1

theorem one_experiment (last p : ℝ) (b : ℂ) (hb : ‖b‖ = diameter) :
    let e := last-finish
    let φ := middle e p
    let E := (solar e p).incident
    Radiates (solar e p).source E ∧
    (∀ i, received last p i = (inertia/(2*reduced)*duration i.1) • E (sampleTime i)) ∧
    (∃ x v, History last p b x v ∧
      (∀ y w, Trajectory vacuum absent finish y w → y 0 = b → w 0 = 0 →
        (∀ t ∈ Ioc 0 finish, x t ≠ y t) ∧
        3/10^41 ≤ ‖x finish-y finish‖ ∧ ‖x finish-y finish‖ ≤ 228/10^42) ∧
      (∀ q y w, History last q b y w → EqOn x y (Icc 0 finish) →
        ∀ d t, predict (record φ) d t = pattern e q d t)) ∧
    (∃ A B : Sensor (Tape Times) Bool, Lab A ∧ Lab B ∧
      ∀ z ∈ constantSky, tagged (A.law (z+received last p)) (B.law (z+received last p)) =
        observed φ) ∧
    Rate (fun x y => roots (observed x) (observed y)) φ (phaseInfo φ) ∧
    400012/10^73 ≤ phaseInfo φ ∧ phaseInfo φ ≤ 400050/10^73 := by
  intro e φ E
  obtain ⟨h,_,_,x,v,hx,hi,hv,_,hd⟩ := solar_history last p b hb
  obtain ⟨u,hu,hu'⟩ := diagonals
  have hx' : History last p b x v := ⟨hx,hi,hv⟩
  refine ⟨h,fun i => rfl,⟨x,v,hx',hd,?_⟩,
    ⟨signedReading (norm_one (α:=ℂ)).le,signedReading hu.le,
      .fixed (prescribed _ balanced),.fixed (prescribed _ balanced),
      fun _ hz => readout_from_receiver hu.le hu' hz _ _⟩,record_rate φ,phase_enclosure φ⟩
  intro q y w hy he d t
  have hr := (record_eq_iff _ _).mp ((equivalence hb hx' hy).mp he)
  exact (congrArg (fun r => predict r d t) hr).trans (angular_recovery _ _ _ _)

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
