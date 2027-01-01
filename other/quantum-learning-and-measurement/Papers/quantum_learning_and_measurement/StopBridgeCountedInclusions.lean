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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedSets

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

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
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

open QuantumLearning.Reset.Reuse

namespace Sequential
namespace Instruments

variable {I : Type} {B : Register} {C : I → Register}

open Engine Engine.Machine Loop Loop.Known Build Phase.Certification.Finite Transfer Board
namespace Price
variable {A B : Mat (D × D) → Prop} {P₀ C₀ : Mat (D × D) → ℝ}
  {l : Limit} {T : Mat D} {k b : ℕ} {perfect : Bool} {M : Set ℝ} {w₀ : Option ℕ}

variable (ht : Tᴴ * T = 1) (ha : Physical A)
include ht ha

theorem miss_in : misses T A l n ⊆ Known.misses T A l n := by
  rintro η ⟨R,hl,hn,hc⟩
  exact hn.capped ht ha hl hc

theorem fixed_in : fixed T perfect A l η ⊆ Known.fixed T perfect A l η := by
  rintro c ⟨R,n,p,hl,hn,hp,hq,hc⟩
  exact ⟨_,R.test ht,n,p,hl,hn,(R.correct_iff ht ha).mp hp,hq,hc⟩

theorem costs_in : costs T perfect A l η ⊆ Known.costs T perfect A l η := by
  rw [Known.costs_iff ht]
  rintro c ⟨hc,R,p,hl,hp,hq,he⟩
  rw [R.expected_eq ht] at he
  exact ⟨hc,_,R.test ht,p,hl,(R.correct_iff ht ha).mp hp,hq,he⟩

theorem budgets_in : budgets T perfect A η w₀ ⊆ Known.budgets T perfect A η w₀ := by
  rintro c ⟨R,n,p,hl,hn,hp,hq,hc⟩
  exact ⟨_,R.test ht,n,p,hl,hn,(R.correct_iff ht ha).mp hp,hq,hc⟩

theorem average_in : average T perfect A η w₀ ⊆ Known.average T perfect A η w₀ := by
  rintro c ⟨hc,R,p,hl,hp,hq,he⟩
  rw [R.expected_eq ht] at he
  exact ⟨hc,_,R.test ht,p,hl,(R.correct_iff ht ha).mp hp,hq,he⟩

theorem errors_in : errors T A n w₀ ⊆ Known.errors T A n w₀ := by
  rintro η ⟨R,hw,hn,hc⟩
  exact hn.free ht ha hw hc

end Price
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
