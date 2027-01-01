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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineOrder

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




namespace Sequential
variable {f : ℕ → Ledger} {H : Type} {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Loop.Campaign
open Engine
variable {U : Campaign D H cap S}

open Build
variable {b k L : ℕ} {Q : ℝ} {perfect : Bool} {M : Set ℝ}


theorem qubit (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : allowed perfect η) (hs : 0 ≤ S) (k : ℕ) :
    Build.Product.costOrder (Arc.cost ε η) 363 1 (fixed perfect (UnitFault D ε) k S η) ∧
    Build.Product.costOrder (Arc.cost ε η) 363 1 (costs perfect (UnitFault D ε) k S η) :=
  ⟨qubit_between hd he he' hr hs (Set.Subset.refl _) fixed_subset,
    qubit_between hd he he' hr hs fixed_subset (Set.Subset.refl _)⟩

theorem every_two (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε < 1)
    (hs : 0 ≤ S) (k n : ℕ) :
    0 < sInf (misses (UnitFault D ε) k n S) ∧
    n * Arc.rate ε ≤ -log (sInf (misses (UnitFault D ε) k n S)) ∧
    -log (sInf (misses (UnitFault D ε) k n S)) ≤ 60 * Arc.rate ε * n := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  rw [misses_eq physical_gates]
  exact Build.every_qubit (b:=1) hd he he' (le_refl 1) hs
    (fun _ h => Build.subset physical_gates ⟨0,h⟩) (Set.Subset.refl _)

theorem exact_two (hd : Fintype.card D = 2) (hn : 0 < n)
    (hs : 0 ≤ S) (k : ℕ) :
    0 ∈ misses (UnitFault D 1) k n S ∧ sInf (misses (UnitFault D 1) k n S) = 0 := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  rw [misses_eq physical_gates]
  exact Build.every_perfect (b:=1) hd hn (le_refl 1) hs
    (fun _ h => Build.subset physical_gates ⟨0,h⟩) (Set.Subset.refl _)

end Loop.Campaign
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
