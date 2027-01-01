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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceScaling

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

open Loop
namespace Slice

variable {H : Type} {M : Loop D H} {h : H} {x : (M.choice h).X}
  {P : M.State h} {Q : Mat (M.Output h x)} {b : Bool}
  {T : Mat D} {A : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}
  {U : Known.Test T H} {R : Board.Trial T} {w₀ : Option ℕ}

theorem zero_smul (Q : Mat (M.Output h x)) (c : ℝ) (K : Fin 0 → Mat (D × D)) :
    M.action b 0 h x (c • Q) K = c • M.action b 0 h x Q K := by
  simp only [Loop.action,Loop.initial,Reply.finish,trace_smul,Complex.smul_re,smul_assoc]

theorem truncated_smul (M : Loop D H) (b : Bool) (n : ℕ) (h : H)
    (P : M.State h) (c : ℝ) (K : Fin n → Mat (D × D)) :
    M.truncated b n h (c • P) K = c • M.truncated b n h P K := by
  induction n generalizing h c with
  | zero =>
    rw [Loop.run_action]
    exact run_smul _ (fun _ R a => zero_smul R a K) _ _
  | succ n ih =>
    rw [Loop.run_action]
    exact run_smul _ (fun _ R a => step_smul (fun j Q r => ih j Q r (Fin.tail K)) R a) _ _

theorem action_smul (M : Loop D H) (b : Bool) (n : ℕ) (h : H) (x : (M.choice h).X)
    (Q : Mat (M.Output h x)) (c : ℝ) (K : Fin n → Mat (D × D)) :
    M.action b n h x (c • Q) K = c • M.action b n h x Q K := by
  cases n with
  | zero => exact zero_smul Q c K
  | succ n =>
    exact step_smul (fun j R a => truncated_smul M b n j R a _) Q c

end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
