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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructSine

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real
open Precision
open scoped Kronecker
variable {L : Set (List ℕ)} {l : List ℕ} {U : Ω → Mat n → ℝ}
variable {ι' ζ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ζ]
variable {f g : Word k → ℝ} {a₀ : Fin k → ℝ}

/-- Fields of `Rotor` for the companion construction: `witness`. -/
structure Rotor (V : Submodule ℝ (Mat n)) (F : ℝ → Mat n) : Prop extends Harmonic V F where
  /-- `Rotor.witness` has type `∃ Z, cross V Z ∧ ∀ t, (F t * Z).trace = Complex.exp (t *
  Complex.I)`. -/
  witness : ∃ Z, cross V Z ∧ ∀ t, (F t * Z).trace = Complex.exp (t * Complex.I)

lemma imaginary_read (t : ℝ) (m : ℕ) :
    (-Complex.I * Complex.exp (t * Complex.I) ^ m).re = sin (m * t) := by
  rw [← Complex.exp_natCast_mul,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    neg_mul,Complex.neg_re,Complex.I_mul_re,Complex.exp_ofReal_mul_I_im,neg_neg]

omit [Nonempty n] in
theorem Rotor.paired (h : Rotor V F) (m : ℕ) (θ : ℝ) :
    Paired V (F 0) (F θ) m (1/2) ((1 + sin (m * θ))/2) := by
  obtain ⟨Z,⟨H,K,hh,hk,hz⟩,he⟩ := h.witness
  have hu : -Complex.I * conj (-Complex.I) = 1 := by simp
  refine paired_joint (quadrature_joint m hh hk hz hu) (h.physical 0) (h.physical θ) ?_ ?_
  · rw [quadrature_probability m hh hk (h.physical _),he,imaginary_read,mul_zero,sin_zero,add_zero]
  · rw [quadrature_probability m hh hk (h.physical _),he,imaginary_read]

/-- `durations` is given by `(l.get i : ℝ)`. -/
def durations (l : List ℕ) (i : Fin l.length) := (l.get i : ℝ)

/-- `squares` is given by `Declared.cost (fun m : ℕ => (m:ℝ)^2) l`. -/
def squares (l : List ℕ) := Declared.cost (fun m : ℕ => (m:ℝ)^2) l

lemma durations_energy (l : List ℕ) : energy (durations l) = squares l := by
  induction l with
  | nil => simp [energy,squares,Declared.cost]
  | cons m l ih =>
    rw [energy_step,show rest (durations (m::l)) = durations l from rfl,ih]
    rfl

lemma squares_nonneg (l : List ℕ) : 0 ≤ squares l := by
  rw [← durations_energy]
  exact energy_nonneg _

omit [Nonempty n] in
theorem Rotor.gain (h : Rotor V F) (hl : l ∈ L) (θ : ℝ) :
    Compete.gain (signal (durations l) θ) ≤ distance V L (F 0) (F θ) :=
  gain_bound (d := fun m => sin (m*θ)) (fun m _ => h.paired m θ) hl
    (h.physical _) (h.physical _)

omit [Nonempty n] in
theorem Rotor.gap (h : Rotor V F) (hl : l ∈ L) (ht : squares l * θ ^ 2 ≤ 1 / 128) :
    √(squares l) * |θ| / 10 ≤ distance V L (F 0) (F θ) := by
  rw [← durations_energy] at ht ⊢
  exact (gain_sine ht).trans (h.gain hl θ)

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
