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

public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackBatches

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Expected directed loss of a single adaptive step
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Info
open ProductTest Samples

variable {X Y I T : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype T]
    {a b c p q δ ε h : ℝ} {r k N : ℕ} {U : T → Type} [∀ i, Fintype (U i)]

variable {Z O : Type}

variable {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}

theorem first_gain (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hu : h ∈ Set.Icc (0 : ℝ) 1) :
    t*(a*h - b*h) ≤ Law.wedge a b + a*t^2 := by
  rw [← sub_mul]
  refine (mul_le_mul_of_nonneg_left (Law.wedge_gain ha hb hu) ht).trans ?_
  have hh := sq_nonneg (max (√a-√b) 0 - t*√a)
  rw [sub_sq,mul_pow,Real.sq_sqrt ha] at hh
  unfold Law.wedge
  linarith

theorem across {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    {u v : I → ℝ} {F G : Y → I → ℝ}
    (hi : ∀ i, Integrable (fun y => F y i) μ) (hj : ∀ i, Integrable (fun y => G y i) μ)
    (h : ∀ y, ∑ i, (u i * F y i - v i * G y i) ≤ c) :
    ∑ i, (u i * (∫ y, F y i ∂μ) - v i * (∫ y, G y i ∂μ)) ≤ c := by
  have h₁ (i) : Integrable (fun y => u i * F y i - v i * G y i) μ :=
    ((hi i).const_mul _).sub ((hj i).const_mul _)
  refine le_trans (b := ∫ y, ∑ i, (u i * F y i - v i * G y i) ∂μ) (le_of_eq ?_)
    ((integral_mono (integrable_finsetSum _ fun i _ => h₁ i)
      (integrable_const c) h).trans_eq (by simp))
  rw [integral_finsetSum _ fun i _ => h₁ i]
  exact sum_congr rfl fun i _ => by
    rw [integral_sub ((hi i).const_mul _) ((hj i).const_mul _),integral_const_mul,
        integral_const_mul]

theorem charge (P : Law X) (Q : I → Law X) {b : I → ℝ} {F G : X → I → ℝ}
    (ha : 0 ≤ a) (hb : ∀ i, 0 ≤ b i) (t : ℝ)
    (hd : ∑ i, P.distance (Q i) ≤ c)
    (h : ∀ x, ∑ i, t * (a * P.p x * F x i - b i * (Q i).p x * G x i) ≤
      ∑ i, Law.wedge (a * P.p x) (b i * (Q i).p x) + a * P.p x * δ) :
    ∑ i, t * (a * P.avg (fun x => F x i) - b i * (Q i).avg (fun x => G x i)) ≤
      ∑ i, Law.wedge a (b i) + a*(δ+c) := by
  unfold Law.avg
  simp only [mul_sum,← sum_sub_distrib,← mul_assoc a,← mul_assoc (b _)]
  rw [sum_comm]
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [sum_add_distrib,sum_comm,← sum_mul,← mul_sum,P.total,mul_one]
  refine (add_le_add (sum_le_sum fun i _ => P.join (Q i) ha (hb i)) le_rfl).trans ?_
  rw [sum_add_distrib,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hd ha]


end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
