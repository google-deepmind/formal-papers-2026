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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedRecursion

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

variable {F : M.Rule n} {b : Bool}


theorem Lawful.future (hv : M.Lawful) (hf : Matches F b)
    (hx : (M.before h).events.good x) (hg : M.go h x = true)
    (hp : Q.PosSemidef) (hk : ∀ i, Channel (K i)) :
    futureValue F x Q K = M.loop.observe (M.loop.truncated b n) h x Q K :=
  (M.after h x).matched _ _ (hv.retrieve b hx hg hp hk) fun y _ =>
    hf (M.step h x y) _ ((M.after h x).transfer_pos hp y) _ hk

theorem action_expr {H' : Type} (R : Loop D H') (b : Bool) (j : H')
    (x : (R.choice j).X) (Q : Mat (R.Output j x)) (K : Fin (n + 1) → Mat (D × D)) :
    R.action b (n+1) j x Q K =
      if R.go j x then R.observe (R.truncated b n) j x (send (K 0) Q) (Fin.tail K) +
        Q.trace.re • ((0,1):ℝ × ℝ) else Q.trace.re • (reward (R.approve j x) b,(0:ℝ)) := by
  change R.choose (R.truncated b n) b j x Q K = _
  rw [Loop.choose]
  split
  · rw [Reply.next,show push (1:Mat (R.Output j x)) Q = Q by simp [push]]
  rfl

theorem Lawful.action (hv : M.Lawful) (hf : Matches F b)
    (hx : (M.before h).events.good x)
    (hp : Q.PosSemidef) {K : Fin (n + 1) → Mat (D × D)} (hk : ∀ i, Channel (K i)) :
    nextValue F b x Q K = M.loop.action b (n+1) h x Q K := by
  refine Eq.trans ?_ (action_expr M.loop b h x Q K).symm
  rw [nextValue]
  change (if M.go h x then _ else _) = (if M.go h x then _ else _)
  split <;> rename_i hg
  · exact congrArg (· + Q.trace.re • ((0,1):ℝ × ℝ))
      (hv.future hf hx hg (send_psd (hk 0).1 hp) (K:=Fin.tail K) fun i => hk i.succ)
  rfl

theorem Lawful.matches (hv : M.Lawful) (b : Bool) (n : ℕ) : Matches (M.run b n) b := by
  induction n with
  | zero => exact hv.initial b
  | succ n ih =>
    intro h P hp K hk
    rw [Loop.run_action]
    exact (M.before h).matched (K:=K) (P:=P)
      (fun x Q => nextValue (M.run b n) b x Q K) (M.loop.action b (n+1) h)
      (hv.prepare b hp hk) fun x hx =>
        hv.action (x:=x) ih hx ((M.before h).transfer_pos hp x) hk

theorem Lawful.value (hv : M.Lawful) (b : Bool) (hp : P.PosSemidef)
    (hk : ∀ i, Channel (K i)) :
    M.run b n h P K = M.loop.truncated b n h P K :=
  hv.matches b n h P hp K hk

end Board
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
