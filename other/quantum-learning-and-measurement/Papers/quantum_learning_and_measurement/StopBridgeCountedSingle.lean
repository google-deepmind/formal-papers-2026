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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedSpecial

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

open Experiment.Path (configured configured_size configured_room)


variable {L : ℕ}

namespace Target
variable (h₀ : Target T A B)
include h₀

theorem consume [Nonempty D] (ha : ∀ J, B J → ChannelFault D ε J)
    (hl : 0 < L) (hk : k ≤ Fintype.card D) (hs : 0 ≤ S) (hh : S ≤ ((L - 1 : ℕ) : ℝ) * k)
    (hp : Finite.Achieved D n L k S ε η) :
    η ∈ misses T A (configured k L S) n := by
  obtain ⟨P,hP,ht,hf⟩ := hp
  have hv : (configured k L S).Valid := ⟨Nat.succ_pos _,hl,hs⟩
  refine h₀.perform hv ha (P₀:=P) ?_ ht (fun J hj => hf J hj.1 hj.2)
  rw [configured_size hk,configured_room hk hh]
  exact hP

theorem one_qubit (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (ha : ∀ J, B J → ChannelFault D ε J) (hr : allowed perfect η) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 1752195 * (dim D / ε * log (1/η)) ∧
      (n:ℝ) ∈ budgets T perfect A η (some 2) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨n,hn,hm,h⟩ := Finite.one_qubit hd he he' hr.1 hr.half
  have hs : dim D / ε ≤ (((1+⌈dim D / ε⌉₊-1:ℕ):ℝ) * (1:ℕ)) := by
    simpa using Nat.le_ceil (dim D / ε)
  have hf := h₀.consume ha (by omega : 0 < 1 + ⌈dim D / ε⌉₊)
    (by omega : 1 ≤ Fintype.card D) (div_nonneg dim_pos.le he.le) hs h
  exact ⟨n,hn,hm,budgets_of_literal (offer hf hr)⟩

theorem unrestricted [Nonempty D] (ha : ∀ J, B J → ChannelFault D ε J)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    exp (-(Short.scale (Fintype.card D) n ε / 1752193)) ∈
      errors T A n (some (Fintype.card D+1)) := by
  let l := configured (Fintype.card D) n (Build.Coin.full D n)
  have hv : l.Valid := ⟨Nat.succ_pos _,hn,by
    change 0 ≤ Build.Coin.full D n
    unfold Build.Coin.full dim
    positivity⟩
  refine errors_of_literal (l:=l) (h₀.possible hv ha ?_)
  rw [Short.scale,Short.linear,Short.quadratic,mul_pow]
  unfold l
  rw [configured_size le_rfl,configured_room le_rfl (show Build.Coin.full D n ≤ _ from le_rfl)]
  exact Finite.unconstrained hn he he'

end Target
end Price
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
