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

public import Papers.quantum_learning_and_measurement.LearnBridgeForwardPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Identification by finite batches with arbitrary randomized adaptive settings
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

open Real
variable {j : ℕ} {A : ℝ}

/-- `Positive` is given by `∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P → ∀ z, full (P z)`. -/
def Positive (S : Menu Z) :=
  ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P → ∀ z, full (P z)

/-- `Forward` is given by `∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P → ∑ i, divergence (P (y
i)) (P x) ≤ c`. -/
def Forward (S : Menu Z) (x : Z) (y : I → Z) (c : ℝ) :=
  ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P →
    ∑ i, divergence (P (y i)) (P x) ≤ c

/-- Fields of `Decoding` for identification by finite batches with arbitrary randomized adaptive
settings: `valid`, `unique`. -/
structure Decoding (f : I → O → ℝ) : Prop where
  /-- `Decoding.valid` has type `∀ i o, f i o ∈ Set.Icc (0:ℝ) 1`. -/
  valid : ∀ i o, f i o ∈ Set.Icc (0:ℝ) 1
  /-- `Decoding.unique` has type `∀ o, ∑ i, f i o ≤ 1`. -/
  unique : ∀ o, ∑ i, f i o ≤ 1

namespace Policy

theorem identification {x : Z} {y : I → Z}
    (P : Policy S f r N K) (hf : Decoding f)
    (hp : Positive S) (h : Forward S x y c) (hc : 0 ≤ c) (ha : 0 ≤ A)
    (hn : N * c ≤ A * Fintype.card I) (j : ℕ) :
    exp (barrier A j) * ∑ i, K (y i) i ≤
      exp (barrier A (j+r)) + Fintype.card I / (4*2^j) := by
  induction P generalizing j with
  | finish o =>
    exact (mul_le_of_le_one_right (exp_pos _).le (hf.unique o)).trans
      (le_add_of_nonneg_right (by positivity))
  | lottery μ K hi _ ih =>
    rw [← integral_finsetSum _ fun i _ => hi (y i) i,← integral_const_mul]
    refine (integral_mono
      ((integrable_finsetSum _ (fun i _ => hi (y i) i)).const_mul _)
      (integrable_const _) (fun w => ih w hn j)).trans_eq (by simp)
  | @step r N k D K tail ih =>
    have hd := (D.entropy_sum (x := y) (y := fun _ => x) hp h).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right k N)) hc).trans hn)
    have ht := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_left N k)) hc).trans hn
    refine (forwards (P := fun i => D.run (y i)) (Q := D.run x)
      (fun i => D.full_run hp _) (D.full_run hp _)
      (d := fun i w => K w (y i) i) (fun i w => (tail w).unit hf.valid _ _) ha hd j).trans ?_
    refine (add_le_add ((D.run x).upper fun w => ih w ht (j+1)) le_rfl).trans_eq ?_
    rw [show j+1+r=j+(r+1) by omega,pow_succ]
    ring
  | cap hr hN _ ih =>
    exact (ih ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hc).trans hn) j).trans
      (add_le_add (Real.exp_le_exp.mpr (barrier_mono ha (Nat.add_le_add_left hr j))) le_rfl)

theorem crosses {x : Z} {y : I → Z}
    (P : Policy S f r N K) (hf : Decoding f)
    (hp : Positive S) (h : Forward S x y c) (hc : 0 ≤ c) (ha : 0 ≤ A)
    (hn : N * c ≤ A * Fintype.card I) (success : ∀ i, 1 / 2 ≤ K (y i) i) :
    Fintype.card I / 4 ≤ exp (barrier A r) := by
  have hh := P.identification hf hp h hc ha hn 0
  rw [show barrier A 0 = 0 by rfl,exp_zero,one_mul,pow_zero,mul_one,Nat.zero_add] at hh
  have hl := (sum_le_sum (s := univ) fun i _ => success i).trans hh
  rw [sum_const,card_univ,nsmul_eq_mul] at hl
  linarith


end Policy
end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
