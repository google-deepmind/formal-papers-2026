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

public import Papers.quantum_learning_and_measurement.StopBridgeCampaign

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Sequential
variable {a : ℝ}


theorem charge_limit (T : Horizon) :
    Tendsto (fun n => ENNReal.ofReal (T.consumed n)) atTop (𝓝 T.expected) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (ENNReal.tendsto_nat_tsum (fun i => ENNReal.ofReal (i*T.mass i))) tendsto_const_nhds
    (fun n => ?_) T.expected_bound
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _)
    (T.mass_nonneg i))]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ ((T.consumed_summable n).sum_le_tsum (range n)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (T.mass_nonneg i)))
  exact (sum_congr rfl fun i hi => by rw [min_eq_left (mem_range.mp hi).le]).le

theorem price_finite (T : Horizon) (h : T.expected ≠ ∞) : T.finite := by
  have h₀ (i : ℕ) := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (T.mass_nonneg i)
  simpa only [Horizon.finite,ENNReal.toReal_ofReal (h₀ _)] using ENNReal.summable_toReal h

namespace Loop.Campaign

variable {H : Type} (U : Campaign D H cap S)

/-- `approval` is given by `(U.stream.book J n true).1`. -/
def approval (J : Mat (D × D)) (n : ℕ) := (U.stream.book J n true).1

/-- `rejected` is given by `(U.stream.book J n false).1`. -/
def rejected (J : Mat (D × D)) (n : ℕ) := (U.stream.book J n false).1

/-- `cost` is given by `(U.stream.book (choiOp 1) n true).2`. -/
def cost (n : ℕ) := (U.stream.book (choiOp 1) n true).2

theorem acceptance_limit :
    Tendsto (U.approval (choiOp 1)) atTop (𝓝 U.law.target.approval) := by
  have he : U.approval (choiOp 1) = U.law.target.accepted :=
    funext fun n => (U.stream.approval n _).symm
  rw [he]
  exact U.law.target.accepted_limit

theorem rejection_limit (hj : Channel J) :
    Tendsto (U.rejected J) atTop (𝓝 (U.law.rejection J)) := U.stream.rejection hj

theorem cost_eq (n : ℕ) : U.cost n = U.law.target.consumed n :=
  (U.stream.charge n (unitary_channel (1:Mat D) (by simp))).symm.trans (U.law.target_charge n)

theorem cost_limit :
    Tendsto (fun n => ENNReal.ofReal (U.cost n)) atTop (𝓝 U.law.target.expected) := by
  simp only [cost_eq]
  exact charge_limit _

end Loop.Campaign
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
