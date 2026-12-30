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

public import Papers.quantum_learning_and_measurement.LearnBridgeConservation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Measurable scalar modulation of a bath field
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x a : ℝ} {m n k : ℕ}
variable {M : Bath E a} {f : ℝ → ℝ} {j : Fin 3} {l r T : ℝ}

/-- `Envelope` is given by `Measurable f ∧ ∀ t, |f t| ≤ 1`. -/
def Envelope (f : ℝ → ℝ) := Measurable f ∧ ∀ t, |f t| ≤ 1

/-- `weighted` is given by `(f t : ℂ) • M.field j t`. -/
def weighted (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) (t : ℝ) :=
  (f t : ℂ) • M.field j t

/-- `generator` is given by `(-Complex.I) • weighted M j f t`. -/
def generator (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) (t : ℝ) :=
  (-Complex.I) • weighted M j f t

omit [CompleteSpace E] in
theorem weighted_generator (M : Bath E a) (j : Fin 3) (hf : Envelope f) :
    Generator (weighted M j f) a := by
  constructor
  · exact (Complex.continuous_ofReal.comp_stronglyMeasurable hf.1.stronglyMeasurable).smul
      (M.bochner j)
  intro t
  rw [weighted, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf.2 t)).trans (M.bound _ _)

omit [CompleteSpace E] in
theorem generator_limited (M : Bath E a) (j : Fin 3) (hf : Envelope f) :
    Generator (generator M j f) a := by
  have h := weighted_generator M j hf
  constructor
  · exact (stronglyMeasurable_const (b := -Complex.I)).smul h.measurable
  intro t
  rw [generator, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact h.limited t

theorem field_star (M : Bath E a) (j : Fin 3) (t : ℝ) : star (M.field j t) = M.field j t := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, M.hermitian]

theorem weighted_star (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) (t : ℝ) :
    star (weighted M j f t) = weighted M j f t := by
  rw [weighted, star_smul, field_star, Complex.star_def, Complex.conj_ofReal]

theorem generator_skew (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) :
    Skew (generator M j f) := by
  intro t
  rw [generator, star_smul, weighted_star, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
    neg_smul, neg_neg]


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
