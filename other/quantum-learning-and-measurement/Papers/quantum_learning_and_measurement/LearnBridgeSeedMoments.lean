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

public import Papers.quantum_learning_and_measurement.LearnBridgeNormalRecursion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Moments of the shared Gaussian label for all line alternatives
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

/-- `cross` is given by `g.1^m * g.2^n`. -/
def cross (m n : ℕ) (g : Seed) := g.1^m * g.2^n

theorem cross_int (m n : ℕ) : Integrable (cross m n) seeds :=
  (normal_power m).mul_prod (normal_power n)

theorem cross_mean (m n : ℕ) :
    (∫ g, cross m n g ∂seeds) = (∫ x, x^m ∂normal) * (∫ y, y^n ∂normal) :=
  integral_prod_mul _ _

theorem phase_eq (g : Seed) : phase g = (g.1 : ℂ) + (g.2 : ℂ)*Complex.I :=
  (Complex.re_add_im (phase g)).symm

theorem phase_cont : Continuous phase := by
  have h : phase = fun g => (g.1 : ℂ) + (g.2 : ℂ)*Complex.I := funext phase_eq
  rw [h]
  fun_prop

theorem phase_int : Integrable phase seeds := by
  have h : Integrable (fun x => x) normal := by simpa using normal_power 1
  convert (h.comp_fst normal).ofReal (𝕜 := ℂ) |>.add
    (((h.comp_snd normal).ofReal (𝕜 := ℂ)).mul_const Complex.I) using 1
  exact funext phase_eq

theorem phase_zero : (∫ g, phase g ∂seeds) = 0 := by
  have h : Integrable (fun x => x) normal := by simpa using normal_power 1
  simp_rw [phase_eq]
  erw [integral_add ((h.comp_fst normal).ofReal (𝕜 := ℂ))
    (((h.comp_snd normal).ofReal (𝕜 := ℂ)).mul_const Complex.I),
    integral_mul_const,integral_complex_ofReal,integral_complex_ofReal]
  simp [integral_prod (f := fun g : Seed => g.1) (h.comp_fst normal),
    integral_prod (f := fun g : Seed => g.2) (h.comp_snd normal),normal]

theorem phase_second (g : Seed) :
    ‖phase g‖^2 = cross 2 0 g + cross 0 2 g := by
  simp [cross,phase_sq]

theorem phase_fourth (g : Seed) :
    ‖phase g‖^4 = cross 4 0 g + 2*cross 2 2 g + cross 0 4 g := by
  rw [show ‖phase g‖^4 = (‖phase g‖^2)^2 by ring,phase_sq]
  unfold cross
  ring

theorem phase_sixth (g : Seed) :
    ‖phase g‖^6 = cross 6 0 g + 3*cross 4 2 g + 3*cross 2 4 g + cross 0 6 g := by
  rw [show ‖phase g‖^6 = (‖phase g‖^2)^3 by ring,phase_sq]
  unfold cross
  ring

theorem phase_two_int : Integrable (fun g => ‖phase g‖^2) seeds := by
  simp_rw [phase_second]
  exact (cross_int _ _).add (cross_int _ _)

theorem phase_four_int : Integrable (fun g => ‖phase g‖^4) seeds := by
  simp_rw [phase_fourth]
  exact ((cross_int _ _).add ((cross_int _ _).const_mul 2)).add (cross_int _ _)

theorem phase_six_int : Integrable (fun g => ‖phase g‖^6) seeds := by
  simp_rw [phase_sixth]
  exact (((cross_int _ _).add ((cross_int _ _).const_mul 3)).add
    ((cross_int _ _).const_mul 3)).add (cross_int _ _)

theorem phase_two : (∫ g, ‖phase g‖^2 ∂seeds) = 2 := by
  simp_rw [phase_second]
  rw [integral_add (cross_int _ _) (cross_int _ _)]
  norm_num [cross_mean,normal_two]

theorem phase_four : (∫ g, ‖phase g‖^4 ∂seeds) = 8 := by
  simp_rw [phase_fourth]
  have h : Integrable (fun g => cross 4 0 g + 2*cross 2 2 g) seeds :=
    (cross_int _ _).add ((cross_int _ _).const_mul 2)
  rw [integral_add h (cross_int _ _),integral_add (cross_int _ _) ((cross_int _ _).const_mul 2),
    integral_const_mul]
  norm_num [cross_mean,normal_two,normal_four]

theorem phase_six : (∫ g, ‖phase g‖^6 ∂seeds) = 48 := by
  simp_rw [phase_sixth]
  have h : Integrable (fun g => cross 6 0 g + 3*cross 4 2 g) seeds :=
    (cross_int _ _).add ((cross_int _ _).const_mul 3)
  have h' : Integrable (fun g => cross 6 0 g + 3*cross 4 2 g + 3*cross 2 4 g) seeds :=
    h.add ((cross_int _ _).const_mul 3)
  rw [integral_add h' (cross_int _ _),integral_add h ((cross_int _ _).const_mul 3),
    integral_add (cross_int _ _) ((cross_int _ _).const_mul 3)]
  simp_rw [integral_const_mul]
  norm_num [cross_mean,normal_two,normal_four,normal_six]


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
