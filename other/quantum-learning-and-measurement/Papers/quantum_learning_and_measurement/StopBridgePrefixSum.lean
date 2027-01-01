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

public import Papers.quantum_learning_and_measurement.StopBridgePrefixDelta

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
variable {f : ℕ → Ledger}

namespace Coherent

variable (h : Coherent f)
include h

theorem summable : Summable (ending f) := summable_of_sum_range_le h.ending_pos h.bounded

theorem subprob : ∑' i, ending f i ≤ 1 := h.summable.tsum_le_of_sum_range_le h.bounded

theorem certain (hc : Tendsto (done f) atTop (𝓝 1)) : HasSum (ending f) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg h.ending_pos,← tendsto_add_atTop_iff_nat 1]
  simpa only [ending,sum_delta] using hc

theorem sum_cost (n : ℕ) :
    (∑ i ∈ range (n+1), i * ending f i) + n * (1 - (∑ i ∈ range (n+1), ending f i)) =
      (f n true).2 := by
  simp only [ending,sum_delta]
  induction n with
  | zero => simp [h.free]
  | succ n ih =>
    rw [sum_range_succ,delta]
    push_cast
    have he := (h.next n).2.2
    change _ + done f n = _ at he
    linarith only [he,ih]

theorem reject_sum :
    HasSum (fun i => ending f i - permitted f i) (∑' i, (ending f i - permitted f i)) :=
  (h.summable.sub (Summable.of_nonneg_of_le h.nonnegative h.included h.summable)).hasSum

theorem reject_limit :
    Tendsto (fun i => (f i false).1) atTop (𝓝 (∑' i, (ending f i - permitted f i))) := by
  have he := (tendsto_add_atTop_iff_nat 1).mpr h.reject_sum.tendsto_sum_nat
  simpa only [sum_sub_distrib,ending,permitted,sum_delta,done,add_sub_cancel_left] using he

end Coherent
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
