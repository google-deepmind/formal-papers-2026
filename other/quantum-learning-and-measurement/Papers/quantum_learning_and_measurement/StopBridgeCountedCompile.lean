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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedDelivery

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

open Engine Engine.Machine Loop
namespace Transfer
variable {G : Graph D} {h : G.H} {x : (G.gate h).X} {P : Mat (G.slots h).cell.X}
  {U : Mat D} {b : Bool}

variable {A B : Mat (D × D) → Prop} {P₀ C₀ : Mat (D × D) → ℝ}
  {l : Limit} {T : Mat D} {k : ℕ}


theorem produce (h : Ticket k S n (System.target P₀ C₀)) :
    ∃ Z : Source D k n S, Z.Gives P₀ C₀ := by
  obtain ⟨M,g,hM,hg,he⟩ := h
  let N := M.attach g
  let P := project (1:Col Unit)
  have hm : N.Good k S := hM.attach hg
  have hp : P.PosSemidef := Finite.outer_pos _
  have ht : P.trace = 1 := by simp [P,project]
  let Z : Source D k n S := {
    graph := N.timer n
    circuit := ⟨hm.timer n,(Fin.last n,none),()⟩
    root := (Fin.last n,none)
    fresh := rfl
    initial := P
    positive := hp
    unit := ht
    ends := N.timer_ends (Fin.last n) none }
  exact ⟨Z,fun J hj => (N.timer_last n none P J).trans (he n le_rfl J hj true)⟩

theorem compile (h : Rigid.Closed (l.size D) (l.room D) n (System.target P₀ C₀))
    (hv : l.Valid) :
    ∃ Z : Source D (l.size D) n (l.room D), Z.Fits l ∧ Z.Gives P₀ C₀ := by
  obtain ⟨M,g,hu,hM,hg,he⟩ := h
  let N := M.attach g
  let P := project (1:Col Unit)
  have hm : N.Good (l.size D) (l.room D) := hM.attach hg
  have hp : P.PosSemidef := Finite.outer_pos _
  have ht : P.trace = 1 := by simp [P,project]
  have hn : N.Pinned (l.size D) := hu.attach Gate.blank_pinned
  let W := N.bounded hm none rfl le_rfl P hp ht n
  have hu₀ : W.loop.Uniform (l.size D) := (hn.timer n).uniform
  have hl := (hu₀.respects hv W).literal (N.timer n).full
  let Z : Source D (l.size D) n (l.room D) := {
    graph := N.timer n
    circuit := ⟨hm.timer n,(Fin.last n,none),()⟩
    root := (Fin.last n,none)
    fresh := rfl
    initial := P
    positive := hp
    unit := ht
    ends := N.timer_ends (Fin.last n) none }
  exact ⟨Z,hl,fun J hj => (N.timer_last n none P J).trans (he n le_rfl J hj true)⟩

theorem laboratory [Nonempty D] (hv : l.Valid)
    (h : Finite.Laboratory D n l.lifetime (l.size D) (l.room D) P₀) :
    ∃ (Z : Source D (l.size D) n (l.room D)) (C : Mat (D × D) → ℝ), Z.Fits l ∧ Z.Gives P₀ C := by
  obtain ⟨C,hc⟩ := (Rigid.compile h).execute
  obtain ⟨Z,hl,he⟩ := compile hc hv
  exact ⟨Z,C,hl,he⟩

end Transfer
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
