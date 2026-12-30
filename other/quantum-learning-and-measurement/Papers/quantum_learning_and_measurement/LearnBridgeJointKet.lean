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

public import Papers.quantum_learning_and_measurement.LearnBridgeAccessible
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Actual accepted joint kets in the completed Hilbert tensor product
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

open UniformSpace
open scoped TensorProduct ComplexConjugate

/-- Abbreviation for `Completion (E ⊗[ℂ] G)`. -/
abbrev Joint (E G : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] :=
  Completion (E ⊗[ℂ] G)

namespace Setting
variable (S : Setting H G)

/-- `ket` is given by `↑(M.evolve J t ⊗ₜ[ℂ] S.output J t)`. -/
def ket (M : Bath E a) (J : Letters n) (t : Times n) : Joint E G :=
  ↑(M.evolve J t ⊗ₜ[ℂ] S.output J t)

theorem ket_pair (M : Bath E a) (K : Letters q) (J : Letters p) (x : Times q × Times p) :
    inner ℂ (S.ket M K x.1) (S.ket M J x.2) =
      M.moment K J x * S.weight.eval K J x := by
  rw [ket, ket, Completion.inner_coe, TensorProduct.inner_tmul]
  rfl

theorem ket_bound (ha : 0 ≤ a) (M : Bath E a) (J : Letters n) (t : Times n) :
    ‖S.ket M J t‖ ≤ a^n := by
  rw [ket, Completion.norm_coe, TensorProduct.norm_tmul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (S.output_bound _ _)).trans
    (M.evolve_bound ha J t)

theorem ket_strong (M : Bath E a) (J : Letters n) : StronglyMeasurable (S.ket M J) :=
  (Completion.continuous_coe _).comp_stronglyMeasurable
    (TensorProduct.continuous_tmul.comp_stronglyMeasurable
      ((M.evolve_strong J).prodMk (S.output_strong J)))

theorem ket_integrable (ha : 0 ≤ a) (T : ℝ) (M : Bath E a) (J : Letters n) :
    IntegrableOn (S.ket M J) (simplex T n) volume := by
  have hi : IntegrableOn (fun _ => a^n) (simplex T n) volume :=
    integrableOn_const (simplex_finite T n)
  exact hi.mono' (S.ket_strong M J).aestronglyMeasurable
    (Filter.Eventually.of_forall (S.ket_bound ha M J))

/-- `word` is given by `∫ t in simplex T n, S.ket M J t`. -/
def word (T : ℝ) (M : Bath E a) (J : Letters n) :=
  ∫ t in simplex T n, S.ket M J t

theorem word_bound (ha : 0 ≤ a) (hT : 0 ≤ T) (M : Bath E a) (J : Letters n) :
    ‖S.word T M J‖ ≤ (a*T)^n / n.factorial := by
  have hi : IntegrableOn (fun _ => a^n) (simplex T n) volume :=
    integrableOn_const (simplex_finite T n)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (S.ket_integrable ha T M J).norm hi (S.ket_bound ha M J)).trans ?_)
  rw [setIntegral_const, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (simplex_volume hT n) (by positivity)).trans_eq
    (by rw [mul_pow]; ring)

end Setting


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
