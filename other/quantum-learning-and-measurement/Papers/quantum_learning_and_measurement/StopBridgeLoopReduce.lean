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

public import Papers.quantum_learning_and_measurement.StopBridgeLoopLegal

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

namespace Legal
variable (l : Legal cap S M) (obs : Measured M)
include l


theorem initial (b : Bool) (hx : (M.choice h).good x) :
    Prepare.Works cap S (M.fresh h) (M.credit h) ((M.before h).factors x)
      (M.initial b h x) := by
  refine .finish (l.credit h) ?_ _
  split
  · exact Set.left_mem_Icc.mpr zero_le_one
  · exact reward_valid (l.reward _ _ hx (Bool.eq_false_iff.mpr (by assumption))) _

include obs

theorem observes (b : Bool) (hr : At cap S M (M.truncated b n))
    (hx : (M.choice h).good x) (hg : M.go h x = true) :
    Reduced cap S false (M.balance h) (M.observe (M.truncated b n) h x) :=
  (l.after h x hx hg).keep (l.allowed h x hx hg).2.2 (obs.after b n h x hx hg)
    (l.propagate hr hx hg)

theorem action_succ (b : Bool) (hr : At cap S M (M.truncated b n))
    (hx : (M.choice h).good x) :
    Prepare.Works cap S (M.fresh h) (M.credit h) ((M.before h).factors x)
      (M.action b (n+1) h x) := by
  rw [action,choose]
  split <;> rename_i hg
  · have hB := (l.ready _ _ hx hg).1
    exact .call _ (l.ready _ _ hx hg).2 (l.allowed _ _ hx hg).1 (l.allowed _ _ hx hg).2.1
      (l.observes obs b hr hx hg)
  · exact .finish (l.credit h)
      (reward_valid (l.reward _ _ hx (Bool.eq_false_iff.mpr hg)) _) _

theorem reduced (b : Bool) (n : ℕ) : At cap S M (M.truncated b n) := by
  induction n with
  | zero =>
    intro h
    rw [run_action]
    exact (l.before h).prepare (l.credit h) (obs.before b 0 h) (fun _ hx => l.initial b hx)
  | succ n ih =>
    intro h
    rw [run_action]
    exact (l.before h).prepare (l.credit h) (obs.before b (n+1) h)
      (fun _ hx => l.action_succ obs b ih hx)

theorem works (b : Bool) (n : ℕ) (hx : (M.choice h).good x) :
    Prepare.Works cap S (M.fresh h) (M.credit h) ((M.before h).factors x)
      (M.action b n h x) := by
  cases n with
  | zero => exact l.initial b hx
  | succ n => exact l.action_succ obs b (l.reduced obs b n) hx

end Legal
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
