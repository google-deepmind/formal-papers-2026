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

public import Papers.quantum_learning_and_measurement.StopBridgeRunCost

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

/-- Adaptive in the companion construction. -/
inductive Adaptive (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) (S : ℝ) :
    {Y : Type} → [Fintype Y] → Run D Y → Prop
  | start {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y]
      {F : Flow D B Y} {a : Col B} (hf : Tree D cap true S F) (ha : weight a = 1) :
      Adaptive D cap S (Run.start F a)
  | join {Y : Type} [Fintype Y] {Z : Y → Type} [∀ y, Fintype (Z y)]
      {L : Run D Y} {G : ∀ y, Run D (Z y)} (h : Adaptive D cap S L)
      (hg : ∀ y, Adaptive D cap S (G y)) :
      Adaptive D cap S (L.thenDo G)

namespace Adaptive

variable (h : Adaptive D cap S L)
include h

theorem valid : L.Valid := by
  induction h with
  | start hf ha => exact Run.valid_start hf ha
  | join _ _ ih ig => exact ih.thenDo ig

theorem nonneg : 0 ≤ S := by
  induction h with
  | start hf _ => exact hf.nonneg
  | join _ _ ih _ => exact ih

theorem mono {S' : ℝ} (hs : S ≤ S') : Adaptive D cap S' L := by
  induction h with
  | start hf ha => exact .start (hf.mono hs) ha
  | join _ _ ih ig => exact .join ih ig

theorem trim (hn : ∀ y, L.length y ≤ n) :
    Adaptive D cap (min S (((n-1:ℕ):ℝ) * cap)) L := by
  induction h with
  | start hf ha => exact .start (hf.budget hn) ha
  | join _ hg ih ig =>
    exact .join (ih (Run.length_first (fun y => (hg y).valid) hn))
      (fun y => ig y (Run.length_next hn y))

theorem process (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) :
    Noise.Process L.amplitude L.length L.output T := h.valid.process ht

theorem test (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) :
    PathTest L.amplitude L.length T := (h.process ht).test

end Adaptive
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
