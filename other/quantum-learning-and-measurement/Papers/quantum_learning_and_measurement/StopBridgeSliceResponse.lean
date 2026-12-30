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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceOutput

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


namespace Program
variable (W : Program M b)
variable {j : Point H} {i : W.Input j}

/-- `Delivers` is given by `∀ h (P : M.State h), P.PosSemidef → ∀ K, (∀ r, Channel (K r)) →
W.board.run b n (W.up (n,h)) P K = M.truncated b n h P K`. -/
def Delivers (n : ℕ) :=
  ∀ h (P : M.State h), P.PosSemidef → ∀ K, (∀ r, Channel (K r)) →
    W.board.run b n (W.up (n,h)) P K = M.truncated b n h P K

theorem initial : W.Delivers 0 := by
  intro h P hp K hk
  refine W.input_value (0,h) hp hk
    (Board.zeroValue (M:=W.board) (h:=W.up (0,h)) b) ?_
  intro i Q _
  change Q.trace.re • (reward (W.payment (0,h) i) b,(0:ℝ)) =
    Q.trace.re • ((if W.active (0,h) i then 0
      else reward (M.approve h (W.choose (0,h) i)) b),(0:ℝ))
  rw [W.stopped]

theorem next_value (he : W.Delivers n) (h : H)
    (i : W.Input (n + 1, h)) (Q : Mat (M.Output h (W.choose (n + 1, h) i)))
    (hq : Q.PosSemidef) (K : Fin (n + 1) → Mat (D × D)) (hk : ∀ r, Channel (K r)) :
    Board.nextValue (W.board.run b n) (h:=W.up (n+1,h)) b ⟨i,()⟩ Q K =
      M.action b (n+1) h (W.choose (n+1,h) i) Q K := by
  rw [Board.action_expr]
  change (if W.active (n+1,h) i then
      Board.futureValue (W.board.run b n) (h:=W.up (n+1,h)) ⟨i,()⟩ (send (K 0) Q) (Fin.tail K) +
        Q.trace.re • ((0,1):ℝ × ℝ)
    else Q.trace.re • (reward (W.payment (n+1,h) i) b,(0:ℝ))) =
    (if W.active (n+1,h) i then _ else _)
  rw [W.stopped]
  split <;> rename_i hg
  · refine congrArg (· + Q.trace.re • ((0,1):ℝ × ℝ)) ?_
    exact W.output_value hg (send_psd (hk 0).1 hq) (K:=Fin.tail K) (fun r => hk r.succ)
      (fun t R => W.board.run b n (W.up t) R (Fin.tail K))
      (fun j R hr => he j R hr _ (fun r => hk r.succ))
  rfl

theorem delivers (n : ℕ) : W.Delivers n := by
  induction n with
  | zero => exact W.initial
  | succ n ih =>
    intro h P hp K hk
    exact W.input_value (n+1,h) hp hk
      (fun u Q => Board.nextValue (W.board.run b n) (h:=W.up (n+1,h)) b u Q K)
      (fun i Q hq => W.next_value ih h i Q hq K hk)

end Program
end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
