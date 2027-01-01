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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedDiscrete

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

namespace Wiring
variable (W : Wiring G cap S)


theorem output_fold (hg : (G.gate h).go x = true) (P : Mat (D × ((G.gate h).extra x).X))
    (F : ∀ j : G.H, Mat (cells G j).X → ℝ × ℝ)
    (hf : ∀ j (c : ℝ) R, F j (c • R) = c • F j R) :
    (W.decode h x).value (fun y => F ((W.decode h x).tag y)) P =
      ∑ z, F ((G.gate h).next x z) (push ((G.gate h).decode x z) P) := by
  rw [W.on_call hg]
  exact Atomic.fold (X:=(G.gate h).Y x) (B:=joint G ⟨h,x⟩) (C:=cells G)
    (label:=(G.gate h).next x) (W₀:=(G.gate h).decode x) ((W.good h).decode x hg)
    P (fun z => F ((G.gate h).next x z)) (fun _ => hf _)

theorem input_fold (h : G.H) (P : Mat (cells G h).X)
    (F : (W.encode h).Values) (Q : ∀ x : (G.gate h).X, Mat (D × ((G.gate h).extra x).X) → ℝ × ℝ)
    (hr : ∀ x (c : ℝ) R, Q x (c • R) = c • Q x R)
    (hf : ∀ x R, F ⟨x,()⟩ R = Q x R) :
    (W.encode h).value F P = ∑ x, Q x (push ((G.gate h).encode x) P) :=
  Atomic.fold_congr (X:=(G.gate h).X) (B:=cells G h) (C:=joint G)
    (label:=fun x => ⟨h,x⟩) (W₀:=(G.gate h).encode) (W.good h).encode P F Q hr hf

theorem initial_smul (G : Graph D) (h : G.H) (x : (G.gate h).X)
    (c : ℝ) (P : Mat (D × ((G.gate h).extra x).X)) (b : Bool) :
    G.initial h x (c • P) b = c • G.initial h x P b := by
  simp only [Graph.initial,trace_smul,Complex.smul_re,smul_assoc]

theorem future_smul (G : Graph D) (h : G.H) (x : (G.gate h).X)
    (c : ℝ) (P : Mat (D × ((G.gate h).extra x).X)) (J : Mat (D × D)) (b : Bool) (n : ℕ) :
    G.future n h x (c • P) J b = c • G.future n h x P J b := by
  simp only [Graph.future,Graph.push_smul,Graph.send_smul,Graph.eval_smul,
    trace_smul,Complex.smul_re,smul_assoc]
  split
  · rw [smul_add,smul_sum]
  rfl

end Wiring
end Transfer
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
