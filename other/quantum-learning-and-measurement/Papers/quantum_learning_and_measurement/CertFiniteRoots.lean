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

public import Papers.quantum_learning_and_measurement.CertLowerDesign
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Four phases and the independent coordinate rotations
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker


/-- Abbreviation for `Fin 4`. -/
abbrev Colour := Fin 4
/-- Abbreviation for `D → Colour`. -/
abbrev Draw (D : Type) := D → Colour

/-- `phase` is given by `![1,Complex.I,-1,-Complex.I] j`. -/
def phase (j : Colour) : ℂ := ![1,Complex.I,-1,-Complex.I] j

theorem phase_norm (j : Colour) : ‖phase j‖ = 1 := by
  fin_cases j <;> simp [phase]

theorem phase_unit (j : Colour) : phase j * conj (phase j) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm]; norm_num

theorem phase_next (j : Colour) : phase (j+1) = Complex.I * phase j := by
  have h1 : (1:Colour)+1=2 := rfl
  have h2 : (2:Colour)+1=3 := rfl
  have h3 : (3:Colour)+1=0 := rfl
  fin_cases j <;> norm_num [phase,h1,h2,h3,Complex.I_mul_I]

variable {D : Type} [DecidableEq D]

/-- `turn` has type `Equiv.Perm (Draw D)` in four phases and the independent coordinate rotations.
-/
def turn (i : D) : Equiv.Perm (Draw D) :=
  Equiv.piCongrRight (β₁ := fun _ : D => Colour) (β₂ := fun _ : D => Colour)
    (fun j => if j = i then Equiv.addRight 1 else Equiv.refl _)

theorem turn_at (i : D) (x : Draw D) : phase (turn i x i) = Complex.I * phase (x i) := by
  simp [turn,Pi.map,phase_next]

theorem turn_off {i j : D} (h : j ≠ i) (x : Draw D) :
    phase (turn i x j) = phase (x j) := by
  simp [turn,Pi.map,h]

variable [Fintype D]

theorem cancel_turn (f : Draw D → ℂ) {c : ℂ} (hc : c ≠ 1) (i : D)
    (h : ∀ x, f (turn i x) = c * f x) : ∑ x, f x = 0 := by
  have he := Equiv.sum_comp (turn i) f
  simp only [h,← Finset.mul_sum] at he
  apply (mul_eq_zero.mp (show (c-1) * ∑ x, f x = 0 by rw [sub_mul,he,one_mul,
      sub_self])).resolve_left
  exact sub_ne_zero.mpr hc

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
