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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionChoose

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A real isometry from a qubit and two amplitudes for each outcome
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {A : Type*} [Fintype A]

/-- `intensity` is given by `(a*x+b*y)^2 + (c*x+d*y)^2`. -/
def intensity (a b c d : ℝ) (x y : ℝ) :=
  (a*x+b*y)^2 + (c*x+d*y)^2

/-- Fields of `Readout` for A real isometry from a qubit and two amplitudes for each outcome: `a`,
`b`, `c`, `d`, `complete`. -/
structure Readout (A : Type*) [Fintype A] where
  /-- `Readout.a` has type `A → ℝ`. -/
  a : A → ℝ
  /-- `Readout.b` has type `A → ℝ`. -/
  b : A → ℝ
  /-- `Readout.c` has type `A → ℝ`. -/
  c : A → ℝ
  /-- `Readout.d` has type `A → ℝ`. -/
  d : A → ℝ
  /-- `Readout.complete` has type `∀ x y : ℝ, (∑ k, intensity (a k) (b k) (c k) (d k) x y) = x^2
  + y^2`. -/
  complete : ∀ x y : ℝ, (∑ k, intensity (a k) (b k) (c k) (d k) x y) = x^2 + y^2

/-- `prob` is given by `intensity (M.a k) (M.b k) (M.c k) (M.d k) (Real.cos t) (Real.sin t)`. -/
def prob (M : Readout A) (t : ℝ) (k : A) :=
  intensity (M.a k) (M.b k) (M.c k) (M.d k) (Real.cos t) (Real.sin t)

theorem normalized (M : Readout A) (t : ℝ) : Law (prob M t) := by
  refine ⟨fun a => add_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  rw [show (∑ k, prob M t k) = _ from M.complete (Real.cos t) (Real.sin t)]
  exact Real.cos_sq_add_sin_sq t

/-- `complexMass` is given by `‖a*x+b*y‖^2 + ‖c*x+d*y‖^2`. -/
def complexMass (a b c d : ℝ) (x y : ℂ) : ℝ :=
  ‖a*x+b*y‖^2 + ‖c*x+d*y‖^2

theorem split_complex (a b c d : ℝ) (x y : ℂ) :
    complexMass a b c d x y =
      intensity a b c d x.re y.re + intensity a b c d x.im y.im := by
  simp only [complexMass,intensity,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem complex_complete (M : Readout A) (x y : ℂ) :
    (∑ k, complexMass (M.a k) (M.b k) (M.c k) (M.d k) x y) = ‖x‖^2 + ‖y‖^2 := by
  simp only [split_complex,Finset.sum_add_distrib,M.complete,Complex.sq_norm,Complex.normSq_apply]
  ring

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
