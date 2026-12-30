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

public import Papers.quantum_learning_and_measurement.StopBridgePathScale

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

namespace Loop
variable {M : Loop D H} {root h : H} {x : (M.choice h).X}
  {y : (M.record h x).X} {P : M.State h} {cuts : List ℕ} {b k L : ℕ} {Q : ℝ}

namespace Experiment
open Build
variable {U : Experiment D H} {perfect : Bool} {R₀ : ℝ≥0∞}

variable {l : Limit} {M : Set ℝ}

open Phase.Certification.Finite
open Engine.Machine

namespace Path

variable {P : Family D}


theorem exceptional_scale (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε < 1)
    (n : ℕ) (hb : 0 < b)
    (hl : errors (UnitFault D ε) n (registers D b) ⊆ M)
    (hu : M ⊆ Short.misses D n ε) :
    0 < sInf M ∧ n * Arc.rate ε ≤ -log (sInf M) ∧ -log (sInf M) ≤ 60 * Arc.rate ε * n := by
  have ht := Build.Product.every_qubit hd he he' n
  have hv : (⟨b,1,false,0⟩:Limit).Valid := ⟨hb,Nat.one_pos,le_rfl⟩
  have h₀ : 0 ≤ ε := by linarith
  apply sandwich _ hu ht.1 ht.2.2
  rw [Build.qubit_rate h₀ he']
  exact hl (errors_of_literal (qubit_possible hv hd h₀ n))

theorem exceptional_endpoint (hd : Fintype.card D = 2) (hn : 0 < n) (hb : 0 < b)
    (hl : errors (UnitFault D 1) n (registers D b) ⊆ M)
    (hu : M ⊆ Short.misses D n 1) : 0 ∈ M ∧ sInf M = 0 := by
  have hv : (⟨b,1,false,0⟩:Limit).Valid := ⟨hb,Nat.one_pos,le_rfl⟩
  have hp := hl (errors_of_literal (every_one hv hd hn).1)
  refine ⟨hp,IsLeast.csInf_eq ⟨hp,?_⟩⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  have hv₀ := shift_qualifies (ε:=1) hd.ge i (show ‖(-1:ℂ)‖ = 1 by simp)
    (by rw [show (-1:ℂ)-1 = -(2:ℂ) by ring,norm_neg,Complex.norm_ofNat,mul_one])
  intro η hη
  obtain ⟨F,hF,_,hh⟩ := hu hη
  exact (law_nonneg hF _ true).trans (hh _ hv₀)

end Path
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
