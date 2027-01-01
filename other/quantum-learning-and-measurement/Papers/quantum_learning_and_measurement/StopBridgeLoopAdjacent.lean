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

public import Papers.quantum_learning_and_measurement.StopBridgeLoopLedger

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


/-- `Step` is given by `∀ h (P : M.State h), P.PosSemidef → ∀ J, Channel J → Adjacent P.trace.re
(M.logbook h P J n) (M.logbook h P J (n+1))`. -/
def Step (M : Loop D H) (n : ℕ) :=
  ∀ h (P : M.State h), P.PosSemidef → ∀ J, Channel J →
    Adjacent P.trace.re (M.logbook h P J n) (M.logbook h P J (n+1))

/-- `Each` is given by `∀ h x, (M.choice h).good x → ∀ Q : Mat (M.Output h x), Q.PosSemidef → ∀ J,
Channel J → Adjacent Q.trace.re (M.conditional h x Q J n) (M.conditional h x Q J (n+1))`. -/
def Each (M : Loop D H) (n : ℕ) :=
  ∀ h x, (M.choice h).good x → ∀ Q : Mat (M.Output h x), Q.PosSemidef → ∀ J, Channel J →
    Adjacent Q.trace.re (M.conditional h x Q J n) (M.conditional h x Q J (n+1))

namespace Legal
variable (l : Legal cap S M) (obs : Measured M)
include l obs

theorem step (he : M.Each n) : M.Step n := by
  intro h P hp J hj
  unfold logbook
  simp only [run_action]
  exact (l.before h).adjacent (U := fun b => M.action b n h) (V := fun b => M.action b (n+1) h)
    (fun b => (l.before h).evaluates_prepare (obs.before b n h) (fun _ hx => l.works obs b n hx))
    (fun b => (l.before h).evaluates_prepare (obs.before b (n+1) h)
      (fun _ hx => l.works obs b (n+1) hx)) hp hj
    (fun x hx => he h x hx _ ((M.before h).part_pos hp x) _ hj)

theorem first : M.Each 0 := by
  intro h x hx Q hq J hj
  cases hg : M.go h x with
  | false => rw [stop_eq hg,stop_eq hg];exact Adjacent.stop
  | true =>
    rw [go_zero hg,go_succ hg]
    have h₁ b := l.observes obs b (l.reduced obs b 0) hx hg
    have h₂ := send_psd hj.1 hq
    exact Adjacent.start (Finitary.mass_pos hq)
      (fun b => ((h₁ b).in_range h₂ (fun _ => hj)).1.1) ((h₁ true).zero h₂ hj)

theorem future_step (he : M.Step n) (hx : (M.choice h).good x) (hg : M.go h x = true)
    {Q : Mat (M.Output h x)} (hq : Q.PosSemidef) (hj : Channel J) :
    Adjacent Q.trace.re (M.future h x Q J n) (M.future h x Q J (n+1)) :=
  (l.after h x hx hg).adjacent
    (U := fun b y => M.truncated b n (M.step h x y))
    (V := fun b y => M.truncated b (n+1) (M.step h x y))
    (fun b => (l.after h x hx hg).evaluates_keep (obs.after b n h x hx hg)
      (l.propagate (l.reduced obs b n) hx hg))
    (fun b => (l.after h x hx hg).evaluates_keep (obs.after b (n+1) h x hx hg)
      (l.propagate (l.reduced obs b (n+1)) hx hg)) hq hj
    (fun y _ => he _ _ ((M.after h x).part_pos hq y) _ hj)

theorem succ (he : M.Step n) : M.Each (n+1) := by
  intro h x hx Q hq J hj
  cases hg : M.go h x with
  | false => rw [stop_eq hg,stop_eq hg];exact Adjacent.stop
  | true =>
    rw [go_succ hg,go_succ hg]
    have h₁ := l.future_step obs he hx hg (send_psd hj.1 hq) hj
    rw [send_trace hj] at h₁
    exact h₁.call

theorem adjacent (n : ℕ) : M.Step n := by
  induction n with
  | zero => exact l.step obs (l.first obs)
  | succ _ ih => exact l.step obs (l.succ obs ih)

end Legal
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
