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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteDepth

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

namespace Bound
variable (l : M.Bound root k)
include l


/-- `Across` is given by `∀ h, M.Live root h → ∀ P : M.State h, P.PosSemidef → ∀ J, Channel J →
Adjacent P.trace.re (M.logbook h P J n) (M.logbook h P J (n+1))`. -/
def Across (M : Loop D H) (root : H) (n : ℕ) :=
  ∀ h, M.Live root h → ∀ P : M.State h, P.PosSemidef → ∀ J, Channel J →
    Adjacent P.trace.re (M.logbook h P J n) (M.logbook h P J (n+1))

/-- `Local` is given by `∀ h, M.Live root h → ∀ x, (M.choice h).good x → ∀ Q : Mat (M.Output h x),
Q.PosSemidef → ∀ J, Channel J → Adjacent Q.trace.re (M.conditional h x Q J n) (M.conditional h x Q
J (n+1))`. -/
def Local (M : Loop D H) (root : H) (n : ℕ) :=
  ∀ h, M.Live root h → ∀ x, (M.choice h).good x →
    ∀ Q : Mat (M.Output h x), Q.PosSemidef → ∀ J, Channel J →
    Adjacent Q.trace.re (M.conditional h x Q J n) (M.conditional h x Q J (n+1))

theorem step (he : Local M root n) : Across M root n := by
  intro h hs P hp J hj
  unfold logbook
  simp only [run_action]
  exact (l.core.before h).adjacent (U := fun b => M.action b n h) (V := fun b => M.action b (n+1) h)
    (fun b => (l.core.before h).evaluates_prepare (l.measured.before b n h)
      (fun _ hx => l.works b n hs hx))
    (fun b => (l.core.before h).evaluates_prepare (l.measured.before b (n+1) h)
      (fun _ hx => l.works b (n+1) hs hx)) hp hj
    (fun x hx => he h hs x hx _ ((M.before h).part_pos hp x) _ hj)

theorem first : Local M root 0 := by
  intro h hs x hx Q hq J hj
  cases hg : M.go h x with
  | false => rw [stop_eq hg,stop_eq hg];exact Adjacent.stop
  | true =>
    rw [go_zero hg,go_succ hg]
    have h₁ b := l.observes b (l.depth b (le_refl (span k 0))) le_rfl hs hx hg
    have h₂ := send_psd hj.1 hq
    exact Adjacent.start (Finitary.mass_pos hq)
      (fun b => ((h₁ b).in_range h₂ (fun _ => hj)).1.1) ((h₁ true).zero h₂ hj)

theorem future_step (he : Across M root n) (hs : M.Live root h)
    (hx : (M.choice h).good x) (hg : M.go h x = true)
    {Q : Mat (M.Output h x)} (hq : Q.PosSemidef) (hj : Channel J) :
    Adjacent Q.trace.re (M.future h x Q J n) (M.future h x Q J (n+1)) :=
  (l.core.after h x hx hg).adjacent
    (U := fun b y => M.truncated b n (M.step h x y))
    (V := fun b y => M.truncated b (n+1) (M.step h x y))
    (fun b => (l.core.after h x hx hg).evaluates_keep (l.measured.after b n h x hx hg)
      (l.propagate (l.depth b (le_refl (span k n))) le_rfl hs hx hg))
    (fun b => (l.core.after h x hx hg).evaluates_keep (l.measured.after b (n+1) h x hx hg)
      (l.propagate (l.depth b (le_refl (span k (n+1)))) le_rfl hs hx hg)) hq hj
    (fun y hy => he _ (hs.step hx hg hy) _ ((M.after h x).part_pos hq y) _ hj)

theorem succ (he : Across M root n) : Local M root (n+1) := by
  intro h hs x hx Q hq J hj
  cases hg : M.go h x with
  | false => rw [stop_eq hg,stop_eq hg];exact Adjacent.stop
  | true =>
    rw [go_succ hg,go_succ hg]
    have h₁ := l.future_step he hs hx hg (send_psd hj.1 hq) hj
    rw [send_trace hj] at h₁
    exact h₁.call

theorem adjacent (n : ℕ) : Across M root n := by
  induction n with
  | zero => exact l.step l.first
  | succ _ ih => exact l.step (l.succ ih)

theorem coherent (hf : M.fresh root = true) {ρ : M.State root} (hp : ρ.PosSemidef)
    (ht : ρ.trace = 1) (hj : Channel J) : Coherent (M.logbook root ρ J) where
  first b := ((l.reduced hf b 0).in_range hp (fun _ => hj)).1.1
  free := (l.reduced hf true 0).zero hp hj
  next n := by
    simpa only [ht,Complex.one_re] using l.adjacent n _ .start ρ hp _ hj

end Bound
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
