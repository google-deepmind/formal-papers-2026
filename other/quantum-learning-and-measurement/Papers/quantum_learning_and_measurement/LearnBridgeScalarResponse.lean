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

public import Papers.quantum_learning_and_measurement.LearnBridgeSimplexVolume
public import Papers.quantum_learning_and_measurement.LearnBridgeOperationalRate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ordered Dyson responses to arbitrary bounded measurable accessible coefficients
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
variable {m : ℕ}

/-- Fields of `Weight` for ordered Dyson responses to arbitrary bounded measurable accessible
coefficients: `eval`, `measurable`, `bounded`. -/
structure Weight where
  /-- `Weight.eval` has type `∀ {q p : ℕ}, Letters q → Letters p → Times q × Times p → ℂ`. -/
  eval : ∀ {q p : ℕ}, Letters q → Letters p → Times q × Times p → ℂ
  /-- `Weight.measurable` has type `∀ {q p} (K : Letters q) (J : Letters p), Measurable (eval K
  J)`. -/
  measurable : ∀ {q p} (K : Letters q) (J : Letters p), Measurable (eval K J)
  /-- `Weight.bounded` has type `∀ {q p} (K : Letters q) (J : Letters p) x, ‖eval K J x‖ ≤ 1`.
  -/
  bounded : ∀ {q p} (K : Letters q) (J : Letters p) x, ‖eval K J x‖ ≤ 1

namespace Weight

/-- `term` is given by `∫ x in simplex T q ×ˢ simplex T p, M.moment K J x * W.eval K J x`. -/
def term (W : Weight) (T : ℝ) (M : Bath E a) (K : Letters q) (J : Letters p) :=
  ∫ x in simplex T q ×ˢ simplex T p, M.moment K J x * W.eval K J x

/-- `entries` is given by `∑ K : Letters q, ∑ J : Letters p, W.term T M K J`. -/
def entries (W : Weight) (T : ℝ) (M : Bath E a) (q p : ℕ) :=
  ∑ K : Letters q, ∑ J : Letters p, W.term T M K J

/-- `layer` is given by `∑ q ∈ range (n+1), W.entries T M q (n-q)`. -/
def layer (W : Weight) (T : ℝ) (M : Bath E a) (n : ℕ) :=
  ∑ q ∈ range (n+1), W.entries T M q (n-q)

/-- `response` is given by `∑' n, W.layer T M n`. -/
def response (W : Weight) (T : ℝ) (M : Bath E a) :=
  ∑' n, W.layer T M n

variable (W : Weight)

theorem term_pointwise (ha : 0 ≤ a) (M : Bath E a) (K : Letters q) (J : Letters p)
    (x : Times q × Times p) :
    ‖M.moment K J x * W.eval K J x‖ ≤ a^(q+p) := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (W.bounded K J x)).trans (M.moment_norm K J ha x)

theorem term_integrable (ha : 0 < a) (M : Bath E a) (K : Letters q) (J : Letters p) (T : ℝ) :
    IntegrableOn (fun x => M.moment K J x * W.eval K J x)
      (simplex T q ×ˢ simplex T p) volume := by
  have hi : IntegrableOn (fun _ => a^(q+p)) (simplex T q ×ˢ simplex T p) volume :=
    integrableOn_const (double_finite T q p)
  exact hi.mono' ((M.moment_measurable K J ha).mul (W.measurable K J)).aestronglyMeasurable
    (Filter.Eventually.of_forall (W.term_pointwise ha.le M K J))

theorem term_bound (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a)
    (K : Letters q) (J : Letters p) :
    ‖W.term T M K J‖ ≤ (a*T)^(q+p) / ((q.factorial : ℝ) * p.factorial) := by
  have hh : IntegrableOn (fun _ => a^(q+p)) (simplex T q ×ˢ simplex T p) volume :=
    integrableOn_const (double_finite T q p)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (W.term_integrable ha M K J T).norm hh (W.term_pointwise ha.le M K J)).trans ?_)
  rw [setIntegral_const, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (double_volume hT q p) (by positivity)).trans_eq
    (by rw [mul_pow, pow_add T]; ring)

theorem moment_integrable (ha : 0 < a) (M : Bath E a) (K : Letters q) (J : Letters p)
    (T : ℝ) : IntegrableOn (M.moment K J) (simplex T q ×ˢ simplex T p) volume := by
  have hi : IntegrableOn (fun _ => a^(q+p)) (simplex T q ×ˢ simplex T p) volume :=
    integrableOn_const (double_finite T q p)
  exact hi.mono' (M.moment_measurable K J ha).aestronglyMeasurable
    (Filter.Eventually.of_forall (M.moment_norm K J ha.le))

theorem term_difference (ha : 0 < a) (M : Bath E a) (N : Bath F a)
    (K : Letters q) (J : Letters p) (T : ℝ) :
    ‖W.term T M K J - W.term T N K J‖ ≤ gap T M N K J := by
  rw [term, term, ← integral_sub (W.term_integrable ha M K J T)
    (W.term_integrable ha N K J T)]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (((moment_integrable ha M K J T).sub (moment_integrable ha N K J T)).norm) ?_)
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only [Pi.sub_apply]
  rw [← sub_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (W.bounded K J x)

end Weight


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
