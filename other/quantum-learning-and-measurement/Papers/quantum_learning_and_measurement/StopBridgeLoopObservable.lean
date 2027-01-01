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

public import Papers.quantum_learning_and_measurement.StopBridgePacket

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

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Sequential
variable {a : ℝ}

variable {H : Type}

namespace Loop
variable {M : Loop D H} {h : H} {x : (M.choice h).X} {P : M.State h}

variable [MeasurableSpace (Entry M)] [MeasurableSpace (Packet M)]


namespace Observable
variable (hs : Observable M)
include hs

theorem output (b : Bool) {R : M.Strategy n} {K : Fin (n + 1) → Mat (D × D)}
    (hj : Channel (K 0)) (hr : Measurable (eval R (Fin.tail K))) :
    Measurable (evaluate (M.choose R b) K) := by
  let Z := fun p : Packet M =>
    ∫ y, eval R (Fin.tail K) (second p y) ∂(M.record p.history p.choice).mass
  have hz : Measurable Z := hs.after.average hr
  have he : evaluate (M.choose R b) K = fun p : Packet M =>
      if M.go p.history p.choice then
        Z (device (K 0) p) + p.state.trace.re • ((0,1) : ℝ × ℝ) else Loop.score b p := by
    funext p
    simp only [evaluate,choose]
    split
    · rw [Reply.next,show push (1:Mat (M.Output _ _)) p.state = p.state by simp [push]]
      rfl
    · rfl
  rw [he]
  exact Measurable.ite hs.go ((hz.comp (hs.send _ hj)).add (hs.trace.smul measurable_const))
    (hs.score b)

theorem both (b : Bool) {K : Fin n → Mat (D × D)} (hk : ∀ i, Channel (K i)) :
    Measurable (evaluate (M.action b n) K) ∧ Measurable (eval (M.truncated b n) K) := by
  have go (k : ℕ) (K : Fin k → Mat (D × D)) (he : Measurable (evaluate (M.action b k) K)) :
      Measurable (eval (M.truncated b k) K) := by
    unfold eval
    simp only [run_action]
    exact hs.before.average he
  induction n with
  | zero => exact ⟨hs.input b K,go _ K (hs.input b K)⟩
  | succ n ih =>
    have hh := hs.output b (hk 0) (ih (K := Fin.tail K) (fun i => hk i.succ)).2
    exact ⟨hh,go _ _ hh⟩

theorem measured : Measured M where
  before b _ h := fun P _ _ hk =>
    hs.before.observe (hs.both b hk).1 ⟨h,P⟩
  after b _ h x _ _ := fun Q _ _ hk =>
    hs.after.observe (hs.both b hk).2 ⟨h,x,Q⟩

end Observable
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
