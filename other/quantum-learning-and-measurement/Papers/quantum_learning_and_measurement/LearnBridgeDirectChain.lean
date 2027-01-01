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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectDecision

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Entropy costs under private randomization and conditional trial choice
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct

open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

variable {a b : ℝ}

open scoped Classical in
theorem Bound.mix [IsProbabilityMeasure μ] {p q : Ω → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ) (h : ∀ x, Bound (p x) (q x) a) :
    Bound (∫ x, p x ∂μ) (∫ x, q x ∂μ) a := by
  intro t s
  have hh := integrable_const (μ := μ) (1:ℝ)
  have hr : Integrable (fun x => reward (p x) t s) μ :=
    (hp.mul_const t).add ((hh.sub hp).mul_const s)
  have hf : Integrable (fun x => fee (q x) t s) μ :=
    (hq.mul_const _).add ((hh.sub hq).mul_const _)
  have hu : Integrable (fun x => reward (p x) t s + 1) μ := hr.add hh
  have hi := integral_mono (hu.sub hf) (integrable_const a) (fun x => h x t s)
  simp only [Pi.sub_apply,integral_sub hu hf,integral_add hr hh] at hi
  have he (u v : ℝ) (f : Ω → ℝ) (hi : Integrable f μ) :
      (∫ x, f x*u+(1-f x)*v ∂μ) = (∫ x,f x ∂μ)*u+(1-∫ x,f x ∂μ)*v := by
    have hu : Integrable (fun x => 1 - f x) μ := hh.sub hi
    rw [integral_add (hi.mul_const u) (hu.mul_const v),
      integral_mul_const,integral_mul_const,integral_sub hh hi]
    simp
  unfold reward fee at hi ⊢
  rw [he _ _ p hp,he _ _ q hq] at hi
  simpa using hi

variable [Fintype X] {P Q : Law X}

open scoped Classical in
theorem Bound.chain {p q : X → ℝ}
    (h₀ : Paid P Q a) (hq : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) (h : ∀ x, Bound (p x) (q x) b) :
    Bound (P.avg p) (Q.avg q) (a+b) := by
  intro t s
  have hi := sum_le_sum (s := univ) fun x _ =>
    (h x).branch (hq x) (P.pos x) (Q.pos x) (h₀.ac x) t s
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,P.total,one_mul] at hi
  have he (u v : ℝ) (f : X → ℝ) (P : Law X) :
      (∑ x, P.p x * (f x*u + (1-f x)*v)) = P.avg f*u+(1-P.avg f)*v := by
    simp only [mul_add,← mul_assoc,mul_sub,mul_one,sum_add_distrib,← sum_mul,sum_sub_distrib,
      P.total,Law.avg]
  have hr : ∑ x, P.p x * (reward (p x) t s + 1) = reward (P.avg p) t s + 1 := by
    simp only [reward,mul_add (P.p _) _ 1,mul_one,sum_add_distrib,he,P.total]
  rw [hr] at hi
  unfold fee at hi ⊢
  rw [he] at hi
  exact hi.trans (add_le_add h₀.upper le_rfl)


end Direct
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
