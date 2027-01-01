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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedPath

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


theorem halt {Z : Type} {L : Loop D Z} {j : Z} {Q : L.State j} (hb : L.Bound j cap)
    (hf : L.fresh j = true) (hp : Q.PosSemidef) (ht : Q.trace = 1)
    (he : L.Ends j n) (hj : Channel J) :
    Tendsto (done (L.logbook j Q J)) atTop (𝓝 1) := by
  have hh := hb.coherent hf hp ht hj
  have heq := he.matching Q J
  have hu := (hh.next n).2.2
  rw [← heq] at hu
  have h₀ : done (L.logbook j Q J) n = 1 := add_left_cancel hu
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono
    fun _ hm => (hh.stable h₀ hm).1.symm)

namespace Wiring
variable (W : Wiring G cap S)

theorem book (h : G.H) (P : Mat (G.slots h).cell.X) (J : Mat (D × D)) :
    W.board.book (W.up h) P J = G.process.logbook h P J := by
  funext n b
  exact W.agrees J b n h P

/-- `trial` in the companion construction. -/
def trial (hu : Uᴴ * U = 1) (hf : (G.slots h).fresh = true)
    (hp : P.PosSemidef) (ht : P.trace = 1) (he : G.process.Ends h n) : Board.Trial U where
  board := W.board
  valid := W.lawful
  root := W.up h
  fresh := hf
  initial := P
  positive := hp
  unit := ht
  halt := by
    rw [W.book]
    have hb : G.process.Bound h cap :=
      ⟨(Graph.legal W.good).core,G.measured,fun j _ i hi hg =>
        ((Graph.legal W.good).allowed j i hi hg).2.1⟩
    exact halt hb hf hp ht he (unitary_channel _ hu)

theorem runs (hu : Uᴴ * U = 1) (hf : (G.slots h).fresh = true)
    (hp : P.PosSemidef) (ht : P.trace = 1) (he : G.process.Ends h n) :
    (W.trial hu hf hp ht he).By n ∧
    ∀ J, (W.trial hu hf hp ht he).record J = G.process.logbook h P J :=
  ⟨ends he,W.book h P⟩

end Wiring
end Transfer
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
