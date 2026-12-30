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

public import Papers.quantum_learning_and_measurement.LearnBridgeJet

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Qubit preparations and selecting a side of the environment state
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}
variable {u v : ℕ → Op E} {D D' : Op E}

/-- `quadrature` is given by `mean (phase Complex.I (sandwich (reflected u) u)) (phase
(-Complex.I) (sandwich u (reflected u)))`. -/
def quadrature (u : ℕ → Op E) :=
  mean (phase Complex.I (sandwich (reflected u) u))
    (phase (-Complex.I) (sandwich u (reflected u)))

/-- `weightZ` is given by `if side then Complex.I else -Complex.I`. -/
def weightZ (side : Bool) := if side then Complex.I else -Complex.I

/-- `instrument` is given by `mean (phase (weightZ side) (sandwich u u)) (quadrature u)`. -/
def instrument (side : Bool) (u : ℕ → Op E) :=
  mean (phase (weightZ side) (sandwich u u)) (quadrature u)

/-- `selected` is given by `mean (instrument side u) (phase (-1) (instrument side (reflected
u)))`. -/
def selected (side : Bool) (u : ℕ → Op E) :=
  mean (instrument side u) (phase (-1) (instrument side (reflected u)))

theorem weightZ_norm (s : Bool) : ‖weightZ s‖ = 1 := by
  cases s <;> simp [weightZ]

theorem quadrature_controlled (hu : Controlled u R) :
    Controlled (quadrature u) (R+R) :=
  ((sandwich_controlled (reflected_controlled hu) hu).phase Complex.norm_I.le).mean
    ((sandwich_controlled hu (reflected_controlled hu)).phase
      (by rw [norm_neg, Complex.norm_I]))

theorem instrument_controlled (s : Bool) (hu : Controlled u R) :
    Controlled (instrument s u) (R+R) :=
  ((sandwich_controlled hu hu).phase (weightZ_norm s).le).mean (quadrature_controlled hu)

theorem selected_controlled (s : Bool) (hu : Controlled u R) :
    Controlled (selected s u) (R+R) :=
  (instrument_controlled s hu).mean
    ((instrument_controlled s (reflected_controlled hu)).phase (by simp))

omit [CompleteSpace E] in
theorem mean_apply (U V : ℕ → Action E) (n : ℕ) (X : Op E) :
    mean U V n X = (2:ℂ)⁻¹ • (U n X + V n X) := rfl

omit [CompleteSpace E] in
theorem phase_apply (c : ℂ) (U : ℕ → Action E) (n : ℕ) (X : Op E) :
    phase c U n X = c • U n X := rfl

theorem zero_instrument (s : Bool) (hu : u 0 = 1) (X : Op E) :
    instrument s u 0 X = (2:ℂ)⁻¹ • weightZ s • X := by
  have hv : reflected u 0 = 1 := by simp [reflected, hu]
  rw [instrument, mean_apply, phase_apply, sandwich_zero hu hu, quadrature, mean_apply,
    phase_apply, phase_apply, sandwich_zero hu hv, sandwich_zero hv hu]
  simp

theorem zero_selected (s : Bool) (hu : u 0 = 1) : selected s u 0 = 0 := by
  have hv : reflected u 0 = 1 := by simp [reflected, hu]
  apply ContinuousLinearMap.ext
  intro X
  rw [selected, mean_apply, phase_apply, zero_instrument s hu, zero_instrument s hv]
  simp


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
