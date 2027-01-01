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

public import Papers.quantum_learning_and_measurement.LearnBridgeLawPotential

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform lower bound under a common null with arbitrary adaptation between trials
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

/-- `Priced` is given by `∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P → ∑ i, w i * (P (x
i)).distance (P (y i)) ≤ c`. -/
def Priced (S : Menu Z) (x y : I → Z) (w : I → ℝ) (c : ℝ) :=
  ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P →
    ∑ i, w i * (P (x i)).distance (P (y i)) ≤ c

namespace Policy

theorem directed {x : Z} {y : I → Z} {b : I → ℝ}
    (P : Policy S f r N K) (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 ≤ c) (h : Priced S (fun _ => x) y (fun _ => 1) c)
    (ha : 0 ≤ a) (hb : ∀ i, 0 ≤ b i) (ht : 0 ≤ t) :
    ∑ i, t * (a*K x i - b i*K (y i) i) ≤
      ∑ i, Law.wedge a (b i) + a * (Fintype.card I * t^2 + N*c) := by
  induction P generalizing a b with
  | finish o =>
    refine (sum_le_sum fun i _ => first_gain ha (hb i) ht (hf i o)).trans_eq ?_
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_zero]
    ring
  | lottery μ K hi _ ih =>
    simp only [mul_sub,← mul_assoc t]
    refine across μ (u := fun _ => t*a) (v := fun i => t*b i)
      (F := fun w i => K w x i) (G := fun w i => K w (y i) i)
      (fun i => hi x i) (fun i => hi (y i) i) ?_
    intro w
    simpa only [mul_sub,← mul_assoc t] using ih w ha hb
  | @step r N k D K _ ih =>
    have hd := D.distance_sum (fun _ => zero_le_one) h
    simp only [one_mul] at hd
    refine (charge (D.run x) (fun i => D.run (y i))
      (F := fun w i => K w x i) (G := fun w i => K w (y i) i)
      (δ := Fintype.card I * t^2 + N*c)
      ha hb t hd (fun w => ih w (mul_nonneg ha ((D.run x).pos w))
        (fun i => mul_nonneg (hb i) ((D.run (y i)).pos w)))).trans_eq ?_
    rw [Nat.cast_add]
    ring
  | cap _ hn _ ih =>
    exact (ih ha hb).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hc)) ha))

theorem adaptive {x : Z} {y : I → Z}
    (P : Policy S f r N K) (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 ≤ c) (h : Priced S (fun _ => x) y (fun _ => 1) c)
    (hδ : 0 ≤ δ) (gap : ∀ i, δ ≤ K x i - K (y i) i) :
    Fintype.card I * δ^2 / 4 ≤ N*c := by
  have hh := P.directed hf hc h zero_le_one (b := fun _ => 1) (fun _ => zero_le_one)
    (show 0 ≤ δ/2 by positivity)
  simp only [one_mul,Law.wedge_self,sum_const_zero,zero_add] at hh
  have ht := (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (gap i) (show 0 ≤ δ/2 by positivity)).trans hh
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  linarith


end Policy
end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
