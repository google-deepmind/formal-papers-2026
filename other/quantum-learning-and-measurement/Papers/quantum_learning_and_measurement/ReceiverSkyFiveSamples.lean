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

public import Papers.quantum_learning_and_measurement.ReceiverSkyTimeBounds
public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriftInteger

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Five of the actual pulse times can reject a quadratic and a competing template
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- These slots all carry the same action per unit of tidal field. -/
def slots : Fin 5 → Times :=
  ![((99,2),false),((50,0),false),((0,0),true),((50,0),true),((99,2),true)]

theorem equal_samples (i : Fin 5) :
    mult (slots i).1 = 1 ∧ sampleTime (slots i) = 25000 * i.val := by
  fin_cases i <;> norm_num [slots,mult,delay,sampleTime]

/-- Abbreviation for `Fin 5 → ℂ`. -/
abbrev ClockTrace := Fin 5 → ℂ

/-- `front` is given by `f 3 - 3*f 2 + 3*f 1 - f 0`. -/
def front (f : ClockTrace) := f 3 - 3*f 2 + 3*f 1 - f 0
/-- `back` is given by `f 4 - 3*f 3 + 3*f 2 - f 1`. -/
def back (f : ClockTrace) := f 4 - 3*f 3 + 3*f 2 - f 1
/-- `detPair` is given by `front f * back g - back f * front g`. -/
def detPair (f g : ClockTrace) := front f * back g - back f * front g
/-- `fiveRead` is given by `fun i => v (slots i)`. -/
def fiveRead (v : Tape Times) : ClockTrace := fun i => v (slots i)

/-- `rejectedBy` in five of the actual pulse times can reject a quadratic and a competing
template. -/
def rejectedBy (g : ClockTrace) : Submodule ℝ (Tape Times) where
  carrier := {v | detPair (fiveRead v) g = 0}
  zero_mem' := by simp [detPair,front,back,fiveRead]
  add_mem' := by
    intro x y hx hy
    change detPair (fiveRead x) g = 0 at hx
    change detPair (fiveRead y) g = 0 at hy
    change detPair (fiveRead (x+y)) g = 0
    unfold detPair front back fiveRead at *
    simp only [PiLp.add_apply]
    linear_combination hx + hy
  smul_mem' := by
    intro c v hv
    change detPair (fiveRead v) g = 0 at hv
    change detPair (fiveRead (c • v)) g = 0
    unfold detPair front back fiveRead at *
    simp only [PiLp.smul_apply,Complex.real_smul]
    linear_combination (c:ℂ) * hv

theorem removes (g : ClockTrace) (a b c z : ℂ) (v : Tape Times)
    (hv : ∀ i : Fin 5, v (slots i) = a+b*i.val+c*(i.val:ℂ)^2+z*g i) :
    v ∈ rejectedBy g := by
  change detPair (fiveRead v) g = 0
  unfold detPair front back fiveRead
  simp only [hv]
  norm_num
  ring

theorem signal_five (f g : ClockTrace) (hf : detPair f g ≠ 0) {q : ℂ} (hq : q ≠ 0)
    (e : Tape Times) (he : ∀ i, e (slots i) = q * f i) :
    e ∉ rejectedBy g := by
  change ¬detPair (fiveRead e) g = 0
  have h : detPair (fiveRead e) g = q * detPair f g := by
    unfold detPair front back fiveRead
    simp only [he]
    ring
  rw [h]
  exact mul_ne_zero hq hf

theorem real_series (F : Times → ℂ) (i : Fin 5) :
    historyAction F (slots i) = ((unitAction * 10^70 : ℝ) : ℂ) * F (slots i) := by
  rw [sample_scaled,pulseScale,(equal_samples i).1,Nat.cast_one,mul_one,Complex.real_smul]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
