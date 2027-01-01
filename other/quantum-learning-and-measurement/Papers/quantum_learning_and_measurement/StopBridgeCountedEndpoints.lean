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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedEvery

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

theorem sharp_all (ht : Tᴴ * T = 1) (hd : Fintype.card D = 2) (he : 1 / 2 < ε)
    (he' : ε < 1) (n : ℕ) (hb : 0 < b) :
    Sharp n ε (errors T (gates T ε) n (some b)) ∧
    Sharp n ε (errors T (gates T ε) n none) ∧ Sharp n ε (risk T (gates T ε) n) := by
  have hv : (⟨b,1,false,0⟩:Limit).Valid := ⟨hb,Nat.one_pos,le_rfl⟩
  have h₀ : 0 ≤ ε := by linarith
  have hl : exp (-(n * Arc.rate ε)) ∈ errors T (gates T ε) n (some b) := by
    rw [Build.qubit_rate h₀ he']
    exact errors_of_literal (qubit_possible ht hv hd h₀ n)
  have hu := errors_in (n:=n) (w₀:=none) ht (all_unitaries ht ε).physical
  obtain ⟨_,hh,hr⟩ := Known.sharp_all ht hd he he' n hb
  exact ⟨Experiment.Path.sandwich hl (error_le.trans hu) hh.1 hh.2.2,
    Experiment.Path.sandwich (error_le hl) hu hh.1 hh.2.2,hr⟩

theorem exact_all (ht : Tᴴ * T = 1) (hd : Fintype.card D = 2) (hn : 0 < n) (hb : 0 < b) :
    Known.Exact (errors T (gates T 1) n (some b)) ∧
    Known.Exact (errors T (gates T 1) n none) ∧ Known.Exact (risk T (gates T 1) n) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hv : (⟨b,1,false,0⟩:Limit).Valid := ⟨hb,Nat.one_pos,le_rfl⟩
  have hl : 0 ∈ errors T (gates T 1) n (some b) :=
    errors_of_literal (endpoint ht hv hd hn).1
  have hu := (errors_in (n:=n) ht (all_unitaries ht 1).physical).trans
    (Known.unitary_inclusions ht 1 n b).2
  rw [gates_risk ht] at hu
  have hi : ∀ c ∈ errors T (gates T 1) n none, 0 ≤ c := by
    obtain ⟨i⟩ := hD
    have hs := shift_qualifies (ε:=1) hd.ge i (show ‖(-1:ℂ)‖ = 1 by simp)
      (by rw [show (-1:ℂ)-1 = -(2:ℂ) by ring,norm_neg,Complex.norm_ofNat,mul_one])
    intro c hc
    obtain ⟨F,hF,_,hh⟩ := hu hc
    exact (law_nonneg hF _ true).trans (hh _ hs)
  exact ⟨⟨hl,IsLeast.csInf_eq ⟨hl,fun _ hx => hi _ (error_le hx)⟩⟩,
    ⟨error_le hl,IsLeast.csInf_eq ⟨error_le hl,fun _ hx => hi _ hx⟩⟩,
    (Known.exact_all ht hd hn hb).2.2⟩

end Price
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
