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

public import Papers.quantum_learning_and_measurement.LearnBridgeInformationTensor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent batches, randomization, adaptive choices and a deterministic pathwise cap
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

/-- Abbreviation for `∀ (X : Type) [Fintype X], (Z → Law X) → Prop`. -/
abbrev Menu (Z : Type) := ∀ (X : Type) [Fintype X], (Z → Law X) → Prop

/-- Fields of `Batch` for independent batches, randomization, adaptive choices and a deterministic
pathwise cap: `Ω`, `finite`, `law`, `allowed`. -/
structure Batch (S : Menu Z) (k : ℕ) where
  /-- `Batch.Ω` has type `Fin k → Type`. -/
  Ω : Fin k → Type
  /-- `Batch.finite` has type `∀ j, Fintype (Ω j)`. -/
  finite : ∀ j, Fintype (Ω j)
  /-- `Batch.law` has type `letI := finite; ∀ j, Z → Law (Ω j)`. -/
  law : letI := finite; ∀ j, Z → Law (Ω j)
  /-- `Batch.allowed` has type `letI := finite; ∀ j, S _ (law j)`. -/
  allowed : letI := finite; ∀ j, S _ (law j)

attribute [instance] Batch.finite

variable {S : Menu Z}

namespace Batch

variable (D : Batch S k)
/-- Abbreviation for `∀ j, D.Ω j`. -/
abbrev Record := ∀ j, D.Ω j

/-- `run` is given by `independent fun j => D.law j z`. -/
def run (z : Z) : Law D.Record := independent fun j => D.law j z

theorem distance (x y : Z) :
    (D.run x).distance (D.run y) ≤ ∑ j, (D.law j x).distance (D.law j y) :=
  independent_distance _ _

theorem distance_sum {x y : I → Z} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P →
      ∑ i, w i * (P (x i)).distance (P (y i)) ≤ c) :
    ∑ i, w i * (D.run (x i)).distance (D.run (y i)) ≤ k*c := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (D.distance (x i) (y i)) (hw i)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum fun j _ => h _ _ (D.allowed j)).trans_eq (by simp)

theorem full_run (h : ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P →
    ∀ z, full (P z)) (z : Z) :
    full (D.run z) :=
  product_full _ (fun j => h _ _ (D.allowed j) z)

theorem entropy (h : ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P →
    ∀ z, full (P z)) (x y : Z) :
    divergence (D.run x) (D.run y) = ∑ j, divergence (D.law j x) (D.law j y) :=
  independent_entropy _ _ (fun j => h _ _ (D.allowed j) x) (fun j => h _ _ (D.allowed j) y)

theorem entropy_sum {x y : I → Z}
    (hf : ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P → ∀ z, full (P z))
    (h : ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P →
      ∑ i, divergence (P (x i)) (P (y i)) ≤ c) :
    ∑ i, divergence (D.run (x i)) (D.run (y i)) ≤ k*c := by
  simp_rw [D.entropy hf]
  rw [sum_comm]
  exact (sum_le_sum fun j _ => h _ _ (D.allowed j)).trans_eq (by simp)

end Batch

/-- Policy in independent batches, randomization, adaptive choices and a deterministic pathwise
cap. -/
inductive Policy (S : Menu Z) (f : I → O → ℝ) :
    ℕ → ℕ → (Z → I → ℝ) → Prop where
  | finish (o : O) : Policy S f 0 0 (fun _ i => f i o)
  | lottery {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
      {r N : ℕ} (K : Y → Z → I → ℝ)
      (meas : ∀ z i, Integrable (fun y => K y z i) μ)
      (tail : ∀ y, Policy S f r N (K y)) :
      Policy S f r N (fun z i => ∫ y, K y z i ∂μ)
  | step {r N k : ℕ} (D : Batch S k) (K : D.Record → Z → I → ℝ)
      (tail : ∀ y, Policy S f r N (K y)) :
      Policy S f (r+1) (k+N) (fun z i => (D.run z).avg (fun y => K y z i))
  | cap {r N r' N' : ℕ} {K : Z → I → ℝ} (hr : r ≤ r') (hn : N ≤ N')
      (prior : Policy S f r N K) : Policy S f r' N' K

variable {f : I → O → ℝ} {K : Z → I → ℝ}

omit [Fintype I] in
theorem Policy.unit (P : Policy S f r N K) (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1) :
    ∀ z i, K z i ∈ Set.Icc (0:ℝ) 1 := by
  induction P with
  | finish o => exact fun _ i => hf i o
  | lottery μ K hi _ ih =>
    intro z i
    refine ⟨integral_nonneg fun y => (ih y z i).1,?_⟩
    exact (integral_mono (hi z i) (integrable_const (1:ℝ)) (fun y => (ih y z i).2)).trans_eq
      (by simp)
  | step D K _ ih =>
    exact fun z i => ⟨Law.nonneg _ (fun y => (ih y z i).1),Law.upper _ fun y => (ih y z i).2⟩
  | cap _ _ _ ih => exact ih


end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
