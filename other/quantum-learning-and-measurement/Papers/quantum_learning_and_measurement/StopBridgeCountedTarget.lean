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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedOffers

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

/-- Fields of `Target` for the companion construction: `unit`, `physical`, `pair`. -/
structure Target (T : Mat D) (A B : Mat (D × D) → Prop) : Prop where
  /-- `Target.unit` has type `Tᴴ * T = 1`. -/
  unit : Tᴴ * T = 1
  /-- `Target.physical` has type `Physical A`. -/
  physical : Physical A
  /-- `Target.pair` has type `Pair T A B`. -/
  pair : Pair T A B

theorem all_channels (ht : Tᴴ * T = 1) (ε : ℝ) :
    Target T (noise T ε) (ChannelFault D ε) :=
  ⟨ht,fun _ h => h.1,noise_pair ht ε⟩

theorem all_unitaries (ht : Tᴴ * T = 1) (ε : ℝ) :
    Target T (gates T ε) (UnitFault D ε) :=
  ⟨ht,fun _ h => (Minimax.gate_noise h).1,gates_pair ht ε⟩

namespace Target
variable (h₀ : Target T A B)
include h₀

theorem error : misses T A l n ⊆ Experiment.misses B l n := by
  apply (miss_in h₀.unit h₀.physical).trans
  rw [h₀.pair.miss_eq]
  exact Experiment.Path.subset

theorem cost : costs T perfect A l η ⊆ Experiment.costs perfect B l η := by
  apply (costs_in h₀.unit h₀.physical).trans
  rw [h₀.pair.costs_eq]
  exact Experiment.Path.costs_subset

theorem realize [Nonempty D] (hv : l.Valid)
    (h : Rigid.Plan (l.size D) (l.room D) n P₀)
    (ht : P₀ (choiOp 1) = 1) (hf : ∀ J, B J → P₀ J ≤ η) :
    η ∈ misses T A l n := by
  obtain ⟨C,hc⟩ := h.execute
  obtain ⟨Z,hl,he⟩ := Transfer.compile hc hv
  exact ⟨Z.aimed h₀.unit,hl.aimed h₀.unit,Z.aimed_by h₀.unit,
    he.aimed h₀.unit h₀.physical h₀.pair ht hf⟩

theorem perform [Nonempty D] (hv : l.Valid) (ha : ∀ J, B J → ChannelFault D ε J)
    (h : Finite.Laboratory D n l.lifetime (l.size D) (l.room D) P₀)
    (ht : P₀ (choiOp 1) = 1) (hf : ∀ J, ChannelFault D ε J → P₀ J ≤ η) :
    η ∈ misses T A l n :=
  h₀.realize hv (Rigid.compile h) ht (fun J hj => hf _ (ha J hj))

theorem possible [Nonempty D] (hv : l.Valid) (ha : ∀ J, B J → ChannelFault D ε J)
    (hp : Performance D n l.lifetime (l.size D) (l.room D) ε c) :
    exp (-c) ∈ misses T A l n := by
  obtain ⟨P,hP,ht,hh⟩ := hp
  exact h₀.perform hv ha hP ht (fun J hj => hh _ hj.1 hj.2)

end Target
end Price
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
