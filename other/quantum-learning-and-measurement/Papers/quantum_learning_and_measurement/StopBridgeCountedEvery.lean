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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedOptimal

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

/-- `Each` in the companion construction. -/
def Each (T : Mat D) (A : Mat (D × D) → Prop) (n : ℕ) (ε : ℝ) :=
  let x := Short.scale (Fintype.card D) n ε
  Product.range x (sInf (errors T A n (some (Fintype.card D + 1)))) ∧
  Product.range x (sInf (errors T A n none)) ∧
  Product.range x (sInf (risk T A n))

theorem Target.every_rate [Nonempty D] (h₀ : Target T A B)
    (ha : ∀ J, B J → ChannelFault D ε J)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (h : Known.Each T A n ε) : Each T A n ε := by
  have hl := h₀.unrestricted ha hn he he'
  have hu := errors_in (n:=n) (w₀:=none) h₀.unit h₀.physical
  exact ⟨Experiment.Path.sandwich hl (error_le.trans hu) h.2.1.1 h.2.1.2.2,
    Experiment.Path.sandwich (error_le hl) hu h.2.1.1 h.2.1.2.2,h.2.2⟩

theorem channel_rate (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    Each T (noise T ε) n ε := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  exact (all_channels ht ε).every_rate (fun _ h => h) hn he he'
    (Known.channel_rate ht hd hn he he')

theorem unitary_rate (ht : Tᴴ * T = 1) (ho : ordinary D ε) (hn : 0 < n) :
    Each T (gates T ε) n ε := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := ho.1;omega)
  exact (all_unitaries ht ε).every_rate Build.unit_fault hn ho.2.1 ho.2.2.1
    (Known.unitary_rate ht ho hn)

end Price
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
