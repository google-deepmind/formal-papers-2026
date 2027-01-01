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

public import Papers.quantum_learning_and_measurement.UnitaryGram
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local unitary sensor and centered estimator data

The derivative of each estimate is taken by varying the sensor only.
All reported values stay fixed. Each entry of G is an actual derivative
of the corresponding finite expectation.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped Matrix.Norms.L2Operator

variable {p r : ℕ} {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω]

/-- Fields of `Sensor` for local unitary sensor and centered estimator data: `nominal`, `unitary`,
`diff`. -/
structure Sensor (f : (Fin p → ℝ) → Matrix n n ℂ)
    (A : Option (Fin p) → Matrix n n ℂ) : Prop where
  /-- `Sensor.nominal` has type `f 0 = A none`. -/
  nominal : f 0 = A none
  /-- `Sensor.unitary` has type `∀ θ, (f θ)ᴴ * f θ = 1`. -/
  unitary : ∀ θ, (f θ)ᴴ * f θ = 1
  /-- `Sensor.diff` has type `∀ i, HasDerivAt (fun t : ℝ => f (Pi.single i t)) (A (some i)) 0`.
  -/
  diff : ∀ i, HasDerivAt (fun t : ℝ => f (Pi.single i t)) (A (some i)) 0

/-- Fields of `Estimates` for local unitary sensor and centered estimator data: `centered`,
`covariance`, `response`. -/
structure Estimates (P : (Fin p → ℝ) → Ω → ℝ) (Y : Fin r → Ω → ℝ)
    (G : Matrix (Fin r) (Fin p) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) : Prop where
  /-- `Estimates.centered` has type `∀ a, ∑ y, P 0 y * Y a y = 0`. -/
  centered : ∀ a, ∑ y, P 0 y * Y a y = 0
  /-- `Estimates.covariance` has type `∀ a b, ∑ y, P 0 y * Y a y * Y b y = V a b`. -/
  covariance : ∀ a b, ∑ y, P 0 y * Y a y * Y b y = V a b
  /-- `Estimates.response` has type `∀ a i, HasDerivAt (fun t : ℝ => ∑ y, P (Pi.single i t) y *
  Y a y) (G a i) 0`. -/
  response : ∀ a i, HasDerivAt (fun t : ℝ => ∑ y, P (Pi.single i t) y * Y a y) (G a i) 0

theorem Sensor.nominal_unitary {f : (Fin p → ℝ) → Matrix n n ℂ}
    {A : Option (Fin p) → Matrix n n ℂ} (h : Sensor f A) : (A none)ᴴ * A none = 1 := by
  rw [← h.nominal, h.unitary]

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
