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

public import Papers.quantum_learning_and_measurement.LearnBridgeEvolution

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Accessible control operators, acceptance maps, and the measurable test weight

The control path is specified in the interaction picture. An accepted
measurement can retain all of its Kraus labels in the output space.
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {M : Bath E a} {N : Bath F a} {K : Letters q} {J : Letters p}
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Fields of `Setting` for accessible control operators, acceptance maps, and the measurable test
weight: `system`, `accept`, `small`. -/
structure Setting (H G : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  /-- `Setting.system` has type `Bath H 1`. -/
  system : Bath H 1
  /-- `Setting.accept` has type `H →L[ℂ] G`. -/
  accept : H →L[ℂ] G
  /-- `Setting.small` has type `‖accept‖ ≤ 1`. -/
  small : ‖accept‖ ≤ 1

namespace Setting

variable (S : Setting H G)

/-- `output` is given by `((-Complex.I)^n) • S.accept (S.system.evolve J t)`. -/
def output (J : Letters n) (t : Times n) : G :=
  ((-Complex.I)^n) • S.accept (S.system.evolve J t)

theorem output_strong (J : Letters n) : StronglyMeasurable (S.output J) :=
  (S.accept.continuous.comp_stronglyMeasurable (S.system.evolve_strong J)).const_smul _

theorem output_bound (J : Letters n) (t : Times n) : ‖S.output J t‖ ≤ 1 := by
  rw [output, norm_smul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  refine (S.accept.le_of_opNorm_le S.small _).trans ?_
  rw [one_mul]
  exact (S.system.evolve_bound zero_le_one _ _).trans_eq (one_pow _)

/-- `weight` in accessible control operators, acceptance maps, and the measurable test weight. -/
def weight : Weight where
  eval := fun K J x => inner ℂ (S.output K x.1) (S.output J x.2)
  measurable := by
    intro q p K J
    have hc : Continuous (fun x : G × G => inner ℂ x.1 x.2) :=
      continuous_fst.inner continuous_snd
    exact (hc.comp_stronglyMeasurable
      (((S.output_strong K).comp_measurable measurable_fst).prodMk
        ((S.output_strong J).comp_measurable measurable_snd))).measurable
  bounded := by
    intro q p K J x
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul (S.output_bound K _)
      (S.output_bound J _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem weight_value (K : Letters q) (J : Letters p) (x : Times q × Times p) :
    S.weight.eval K J x = inner ℂ (S.output K x.1) (S.output J x.2) := rfl

end Setting


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
