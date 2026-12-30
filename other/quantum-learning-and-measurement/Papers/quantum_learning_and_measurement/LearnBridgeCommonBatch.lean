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

public import Papers.quantum_learning_and_measurement.LearnBridgeAdaptiveCharge

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous lower bounds for different nulls in a single batch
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

namespace Policy

omit [Fintype I] in
theorem inert (P : Policy S f r N K) (hr : r = 0) :
    ∀ x y i, K x i = K y i := by
  induction P with
  | finish => exact fun _ _ _ => rfl
  | lottery _ _ _ _ ih =>
    intro x y i
    exact integral_congr_ae (Eventually.of_forall fun w => ih w hr x y i)
  | step => contradiction
  | cap h _ _ ih => exact ih (by omega)

theorem compare (P Q : Law X) {d : X → ℝ}
    (hd : ∀ x, d x ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    t*(P.avg d - Q.avg d) ≤ P.distance Q + t^2 := by
  refine (mul_le_mul_of_nonneg_left (P.advantage Q hd) ht).trans ?_
  have hp : 0 ≤ P.defect Q := sum_nonneg (fun _ _ => sq_nonneg _)
  have hh := sq_nonneg (√(P.defect Q)-t)
  rw [sub_sq,Real.sq_sqrt hp] at hh
  linarith [P.defect_le Q]

theorem together {x y : I → Z} {w : I → ℝ}
    (P : Policy S f r N K) (hr : r ≤ 1)
    (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ i, 0 ≤ w i)
    (hc : 0 ≤ c) (h : Priced S x y w c)
    (ht : 0 ≤ t) :
    ∑ i, w i * (t * (K (x i) i - K (y i) i)) ≤ N*c + (∑ i, w i)*t^2 := by
  induction P with
  | finish o =>
    simp only [sub_self,mul_zero,sum_const_zero,Nat.cast_zero,zero_mul,zero_add]
    exact mul_nonneg (sum_nonneg fun i _ => hw i) (sq_nonneg _)
  | lottery μ K hi _ ih =>
    simp only [← mul_assoc,mul_sub]
    refine across μ (u := fun i => w i*t) (v := fun i => w i*t)
      (F := fun s i => K s (x i) i) (G := fun s i => K s (y i) i)
      (fun i => hi _ _) (fun i => hi _ _) ?_
    intro s
    simpa only [← mul_assoc,mul_sub] using ih s hr
  | @step r N k D K tail _ =>
    have h₁ (i : I) : t * ((D.run (x i)).avg (fun s => K s (x i) i) -
        (D.run (y i)).avg (fun s => K s (y i) i)) ≤
        (D.run (x i)).distance (D.run (y i)) + t^2 := by
      simp_rw [fun s => (tail s).inert (by omega) (x i) (y i) i]
      exact compare _ _ (fun s => (tail s).unit hf (y i) i) ht
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (hw i)).trans ?_
    simp only [mul_add,sum_add_distrib,← sum_mul]
    exact add_le_add ((D.distance_sum hw h).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right _ _)) hc)) le_rfl
  | cap hr' hn _ ih =>
    exact (ih (hr'.trans hr)).trans
      (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hc) le_rfl)

theorem fixed {x y : I → Z} {w : I → ℝ}
    (P : Policy S f r N K) (hr : r ≤ 1)
    (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ i, 0 ≤ w i)
    (hc : 0 ≤ c) (h : Priced S x y w c)
    (hδ : 0 ≤ δ) (gap : ∀ i, δ ≤ K (x i) i - K (y i) i) :
    (∑ i, w i) * δ^2 / 4 ≤ N*c := by
  have ht : 0 ≤ δ/2 := by positivity
  have hh := (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (gap i) ht) (hw i)).trans (P.together hr hf hw hc h ht)
  rw [← sum_mul] at hh
  linarith


end Policy
end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
