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

public import Papers.quantum_learning_and_measurement.PhaseMatrix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Single-input Gram program for unitary sensing

The distinguished index `none` denotes the nominal unitary. Each `some i`
denotes its derivative in coordinate i. The upper-left block is a real
covariance matrix embedded entrywise into the complex field.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {n : Type} [Fintype n] {p r : ℕ}

/-- Gram matrix of the sensor outputs from a purification of ρ. -/
def Q (A : Option (Fin p) → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    Matrix (Option (Fin p)) (Option (Fin p)) ℂ :=
  Matrix.of fun i j => (ρ * (A i)ᴴ * A j).trace

@[simp] lemma Q_apply (A : Option (Fin p) → Matrix n n ℂ) (ρ : Matrix n n ℂ)
    (i j : Option (Fin p)) : Q A ρ i j = (ρ * (A i)ᴴ * A j).trace := rfl

/-- Feasibility at m calls with prescribed real response G and covariance V. -/
structure Feasible (m : ℕ) (A : Option (Fin p) → Matrix n n ℂ)
    (G : Matrix (Fin r) (Fin p) ℝ) (V : Matrix (Fin r) (Fin r) ℝ)
    (ρ : Matrix n n ℂ) (L : Matrix (Fin r) (Option (Fin p)) ℂ) : Prop where
  /-- `Feasible.rho_psd` has type `ρ.PosSemidef`. -/
  rho_psd : ρ.PosSemidef
  /-- `Feasible.rho_trace` has type `ρ.trace = 1`. -/
  rho_trace : ρ.trace = 1
  /-- `Feasible.gram` has type `(fromBlocks (V.map Complex.ofReal) L Lᴴ (Q A ρ)).PosSemidef`. -/
  gram : (fromBlocks (V.map Complex.ofReal) L Lᴴ (Q A ρ)).PosSemidef
  /-- `Feasible.zero` has type `∀ a, L a none = 0`. -/
  zero : ∀ a, L a none = 0
  /-- `Feasible.gain` has type `∀ a i, 2 * (m : ℝ) * (L a (some i)).re = G a i`. -/
  gain : ∀ a i, 2 * (m : ℝ) * (L a (some i)).re = G a i

variable {m : ℕ} {A : Option (Fin p) → Matrix n n ℂ}
    {G : Matrix (Fin r) (Fin p) ℝ} {V : Matrix (Fin r) (Fin r) ℝ}
    {ρ : Matrix n n ℂ} {L : Matrix (Fin r) (Option (Fin p)) ℂ}

theorem Feasible.symm (h : Feasible m A G V ρ L) : V.IsSymm := by
  have he := (show (V.map Complex.ofReal).PosSemidef from h.gram.submatrix Sum.inl).isHermitian.eq
  ext i j
  have hh := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => (M i j).re) he
  simpa using hh

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
