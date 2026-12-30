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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineHeat

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Gaussian expectation of the classical response with a summable majorant
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : ℝ → Op H} {G : ℝ}

theorem exponential_abs (a : ℝ) : Integrable (fun x => Real.exp (a*|x|)) normal := by
  have h₁ : Integrable (fun x => Real.exp (a*x)) normal :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal _
  have h₂ : Integrable (fun x => Real.exp (-a*x)) normal :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal _
  refine (h₁.add h₂).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Pi.add_apply]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos h,mul_neg,← neg_mul]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem exponential_int (a b : ℝ) :
    Integrable (fun x : Seed => ∑' n, bound (2*(|x.1| * a + |x.2| * b)) n) seeds := by
  refine ((exponential_abs (2*a)).mul_prod (exponential_abs (2*b))).congr
    (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [(bound_sum _).tsum_eq,← Real.exp_add]
  congr 1
  ring

theorem coefficient_monomial (i : ι) (c d : ℝ → ℝ) (f : List (Stamp ι) → ℂ) (k : ℕ)
    (l : List (Stamp ι)) (x : Seed) : coefficient i (mix c d x) 1 f k l =
      monomial i c d f k 0 0 l x / (k.factorial:ℂ) := by
  simp [coefficient,monomial,cross]

theorem mean_coefficient (i : ι) (c d : ℝ → ℝ) (f : List (Stamp ι) → ℂ) (k : ℕ)
    (l : List (Stamp ι)) :
    (∫ x, coefficient i (mix c d x) 1 f k l ∂seeds) = mean i c d f k l := by
  simp_rw [coefficient_monomial,integral_div]
  rfl

variable [Fintype ι] (R : Receiver ι H G)

theorem integrated (i : ι) (hc : Envelope c a) (hd : Envelope d b) :
    HasSum (fun k => mean i c d R.word k [])
      (∫ x, face R (directed R i (mix c d x)) 1 [] ∂seeds) := by
  have hh (x : Seed) :=
    classical_series R i (mixed hc hd x)
      (show Ahead 1 ([] : List (Stamp ι)) by simp [Ahead]) one_in
  have hi (k : ℕ) : Integrable (fun x => coefficient i (mix c d x) 1 R.word k []) seeds :=
    ((monomial_int i hc hd R.word_tested k 0 0 []).div_const _).congr
      (Eventually.of_forall fun x => (coefficient_monomial i c d _ _ _ x).symm)
  have he := hasSum_integral_of_dominated_convergence
    (F := fun k x => coefficient i (mix c d x) 1 R.word k [])
    (fun k x => bound (2*(|x.1| * a + |x.2| * b)) k)
    (fun k => (hi k).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun x =>
      (layer_majorant i (mixed hc hd x) R.word_tested one_in [] k).trans_eq (mul_one _))
    (Eventually.of_forall fun x => (bound_sum _).summable)
    (exponential_int a b) (Eventually.of_forall hh)
  simp_rw [mean_coefficient] at he
  exact he


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
