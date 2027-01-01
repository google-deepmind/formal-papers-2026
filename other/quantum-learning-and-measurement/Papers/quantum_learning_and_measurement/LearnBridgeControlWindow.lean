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

public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackCalibration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Continuous calibration for any policy family between spin tests and general feedback
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {U V W : Device.{u} a} {M : X → Device.{u} a}
open Device
variable {D : Device.{u} a → Device.{u} a → ℝ}

namespace Feedback
open Policy

variable {P : Rule.{_, 0} X}

/-- `Subprotocol` is given by `∀ {Y : Type} [MeasurableSpace Y] {μ : X → Measure Y}, P μ →
Interactive T M μ`. -/
def Subprotocol (T : ℝ) (M : X → Device.{u} a) (P : Rule.{_, 0} X) : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] {μ : X → Measure Y}, P μ → Interactive T M μ

theorem Subprotocol.covered (h : Subprotocol T M P)
    (hd : Operational T D)
    (hg : UniformCalibration P (fun x y => D (M x) (M y))) :
    Covered (fun x y => D (M x) (M y)) := by
  apply necessary (T := T) (M := M) (d := fun x y => D (M x) (M y)) _ (fun _ _ => hd.symm _ _) (fun
      _ _ _ => hd.triangle _ _ _)
  intro ε he
  obtain ⟨Y,mY,μ,f,hp,hp',he'⟩ := hg ε he
  exact ⟨Y,mY,μ,f,hp,h hp',he'⟩

theorem subprotocol [Nonempty X] (ha : 0 < a) (hT : 0 < T)
    (hd : Operational T D) (hp : Includes P (binary T M)) (hq : Subprotocol T M P) :
    EquivalentConditions ha hT M D P := by
  obtain ⟨_,h₁,h₂,h₃⟩ := Operational.continuous ha hT hd
    (experiments_include T M) (experiments_regular ha hT.le M)
  exact ⟨⟨hq.covered hd,fun hc => hp.sufficient (h₃.mp (h₂.mp (h₁.mp hc)))⟩,h₁,h₂,h₃⟩

theorem control_window [Nonempty X] (ha : 0 < a) (hT : 0 < T)
    (hs : ∀ U V, D U V = D V U) (ht : ∀ U V W, D U W ≤ D U V + D V W)
    (hl : ∀ U V, bitDist T U V ≤ D U V) (hu : ∀ U V, D U V ≤ metric T U V)
    (hp : Includes P (binary T M)) (hq : Subprotocol T M P) :
    EquivalentConditions ha hT M D P ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ U V, bitDist T U V ≤ δ →
        bitDist T U V ≤ D U V ∧ D U V ≤ modulus δ := by
  have hd : Operational T D :=
    ⟨hs,ht,hl,fun U V => (hu U V).trans ((metric_operational ha hT.le).upper U V)⟩
  refine ⟨subprotocol ha hT hd hp hq,?_⟩
  filter_upwards [metric_inverse.{u} ha hT] with δ hi
  exact fun U V h => ⟨hl U V,(hu U V).trans (hi U V h).2⟩


end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
