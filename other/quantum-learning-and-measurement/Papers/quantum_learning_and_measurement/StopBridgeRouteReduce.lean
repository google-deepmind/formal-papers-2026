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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteNext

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

namespace Route

variable (l : M.Route root k S)
include l


theorem supported (b : Bool) (n : ℕ) : M.Supported root k S (M.truncated b n) := by
  induction n with
  | zero =>
    intro h s hs
    rw [run_action]
    exact (l.core.before h).prepare hs.cover.nonneg (l.measured.before b 0 h)
      (fun _ hx => l.initial b hs hx)
  | succ n ih =>
    intro h s hs
    rw [run_action]
    exact (l.core.before h).prepare hs.cover.nonneg (l.measured.before b (n+1) h)
      (fun _ hx => l.action_succ b ih hs hx)

theorem works (b : Bool) (n : ℕ) (hs : M.Stage root k S h s) (hx : (M.choice h).good x) :
    Prepare.Works k S (M.clear h) s ((M.before h).factors x) (M.action b n h x) := by
  cases n with
  | zero => exact l.initial b hs hx
  | succ n => exact l.action_succ b (l.supported b n) hs hx

theorem reduced (hf : M.fresh root = true) (b : Bool) (n : ℕ) :
    Reduced k S true S (M.truncated b n root) := by
  have hh := l.supported b n _ _ (l.cap.initial hf)
  rw [clear_fresh hf] at hh
  exact hh

/-- `Across` is given by `∀ h s, M.Stage root k S h s → ∀ P : M.State h, P.PosSemidef → ∀ J,
Channel J → Adjacent P.trace.re (M.logbook h P J n) (M.logbook h P J (n+1))`. -/
def Across (M : Loop D H) (root : H) (k : ℕ) (S : ℝ) (n : ℕ) :=
  ∀ h s, M.Stage root k S h s → ∀ P : M.State h, P.PosSemidef → ∀ J, Channel J →
    Adjacent P.trace.re (M.logbook h P J n) (M.logbook h P J (n+1))

/-- `Local` is given by `∀ h s, M.Stage root k S h s → ∀ x, (M.choice h).good x → ∀ Q : Mat
(M.Output h x), Q.PosSemidef → ∀ J, Channel J → Adjacent Q.trace.re (M.conditional h x Q J n)
(M.conditional h x Q J (n+1))`. -/
def Local (M : Loop D H) (root : H) (k : ℕ) (S : ℝ) (n : ℕ) :=
  ∀ h s, M.Stage root k S h s → ∀ x, (M.choice h).good x →
    ∀ Q : Mat (M.Output h x), Q.PosSemidef → ∀ J, Channel J →
    Adjacent Q.trace.re (M.conditional h x Q J n) (M.conditional h x Q J (n+1))

theorem step (he : Local M root k S n) : Across M root k S n := by
  intro h s hs P hp J hj
  unfold logbook
  simp only [run_action]
  exact (l.core.before h).adjacent (U := fun b => M.action b n h) (V := fun b => M.action b (n+1) h)
    (fun b => (l.core.before h).evaluates_prepare (l.measured.before b n h)
      (fun _ hx => l.works b n hs hx))
    (fun b => (l.core.before h).evaluates_prepare (l.measured.before b (n+1) h)
      (fun _ hx => l.works b (n+1) hs hx)) hp hj
    (fun x hx => he h s hs x hx _ ((M.before h).part_pos hp x) _ hj)

end Route
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
