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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedPrice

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

namespace Board
variable {M : Board D} {h : M.History} {x : M.Choice h} {y : M.Result h x}
  {P : M.State h} {Q : M.Output h x}


/-- Abbreviation for `∀ h : M.History, M.State h → (Fin n → Mat (D × D)) → ℝ × ℝ`. -/
abbrev Rule (M : Board D) (n : ℕ) :=
  ∀ h : M.History, M.State h → (Fin n → Mat (D × D)) → ℝ × ℝ

/-- `endingValue` is given by `Q.trace.re • (reward (M.payment h x) b,(0:ℝ))`. -/
def endingValue (b : Bool) (x : M.Choice h) (Q : M.Output h x) : ℝ × ℝ :=
  Q.trace.re • (reward (M.payment h x) b,(0:ℝ))

/-- `zeroValue` is given by `if M.go h x then 0 else endingValue (M:=M) b x Q`. -/
def zeroValue (b : Bool) (x : M.Choice h) (Q : M.Output h x) : ℝ × ℝ :=
  if M.go h x then 0 else endingValue (M:=M) b x Q

/-- `futureValue` is given by `(M.after h x).value (fun y P => F (M.step h x y) P K) Q`. -/
def futureValue (F : M.Rule n) (x : M.Choice h) (Q : M.Output h x)
    (K : Fin n → Mat (D × D)) : ℝ × ℝ :=
  (M.after h x).value (fun y P => F (M.step h x y) P K) Q

/-- `nextValue` is given by `if M.go h x then futureValue F x (send (K 0) Q) (Fin.tail K) +
Q.trace.re • ((0,1):ℝ × ℝ) else endingValue (M:=M) b x Q`. -/
def nextValue (F : M.Rule n) (b : Bool) (x : M.Choice h) (Q : M.Output h x)
    (K : Fin (n + 1) → Mat (D × D)) : ℝ × ℝ :=
  if M.go h x then futureValue F x (send (K 0) Q) (Fin.tail K) + Q.trace.re • ((0,1):ℝ × ℝ)
  else endingValue (M:=M) b x Q

/-- `run` in the companion construction. -/
def run (M : Board D) (b : Bool) : ∀ n, M.Rule n
  | 0 => fun h P _ => (M.before h).value (zeroValue (M:=M) b) P
  | n+1 => fun h P K => (M.before h).value (fun x Q => nextValue (M.run b n) b x Q K) P

/-- `Matches` is given by `∀ (h : M.History) (P : M.State h), P.PosSemidef → ∀ K, (∀ i, Channel (K
i)) → F h P K = M.loop.truncated b n h P K`. -/
def Matches (F : M.Rule n) (b : Bool) :=
  ∀ (h : M.History) (P : M.State h), P.PosSemidef → ∀ K, (∀ i, Channel (K i)) →
    F h P K = M.loop.truncated b n h P K

theorem zero_value (b : Bool) (x : M.Choice h) (Q : M.Output h x)
    (K : Fin 0 → Mat (D × D)) :
    zeroValue (M:=M) b x Q = M.loop.action b 0 h x Q K := by
  change (if M.go h x then 0 else _) = Q.trace.re •
    ((if M.go h x then 0 else reward (M.payment h x) b),(0:ℝ))
  split
  · exact (smul_zero Q.trace.re).symm
  rfl

theorem Lawful.initial (hv : M.Lawful) (b : Bool) : Matches (M.run b 0) b := by
  intro h P hp K hk
  rw [Loop.run_action]
  exact (M.before h).matched _ _ (hv.prepare b hp hk) (fun x _ => zero_value b x _ K)

end Board
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
