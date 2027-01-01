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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteSpan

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


theorem initial (b : Bool) (hx : (M.choice h).good x) :
    Prepare.Works k S (M.clear h) (span k 0) ((M.before h).factors x) (M.initial b h x) := by
  refine .finish (span_nonneg _ _) ?_ _
  split
  · exact Set.left_mem_Icc.mpr zero_le_one
  exact reward_valid (l.core.reward _ _ hx (Bool.eq_false_iff.mpr (by assumption))) _

theorem action_succ (b : Bool) (hr : Depth M root k S (M.truncated b n))
    (hs : span k n ≤ S) (hl : M.Live root h) (hx : (M.choice h).good x) :
    Prepare.Works k S (M.clear h) (span k (n+1)) ((M.before h).factors x) (M.action b (n+1) h x) :=
        by
  rw [action,choose]
  split <;> rename_i hg
  · have hB := (l.core.ready _ _ hx hg).1
    exact .call _ (l.core.ready _ _ hx hg).2 (l.core.clear_allowed hx hg)
      (by rw [clear_fee]; exact l.fee h hl x hx hg)
      (by rw [clear_fee]; exact l.observes b hr hs hl hx hg)
  exact .finish (span_nonneg _ _)
    (reward_valid (l.core.reward _ _ hx (Bool.eq_false_iff.mpr hg)) _) _

omit l in
theorem previous (hs : span k (n + 1) ≤ S) : span k n ≤ S := by
  rw [span_succ] at hs
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hs

theorem depth (b : Bool) (hs : span k n ≤ S) : Depth M root k S (M.truncated b n) := by
  induction n with
  | zero =>
    intro h _
    rw [run_action]
    exact (l.core.before h).prepare (span_nonneg _ _) (l.measured.before b 0 h)
      (fun _ hx => l.initial b hx)
  | succ n ih =>
    intro h hl
    rw [run_action]
    exact (l.core.before h).prepare (span_nonneg _ _) (l.measured.before b (n+1) h)
      (fun _ hx => l.action_succ b (ih (previous hs)) (previous hs) hl hx)

theorem works (b : Bool) (n : ℕ) (hl : M.Live root h) (hx : (M.choice h).good x) :
    Prepare.Works k (span k n) (M.clear h) (span k n) ((M.before h).factors x)
      (M.action b n h x) := by
  cases n with
  | zero => exact l.initial b hx
  | succ n =>
    have hs := previous (le_refl (span k (n+1)))
    exact l.action_succ b (l.depth b hs) hs hl hx

theorem reduced (hf : M.fresh root = true) (b : Bool) (n : ℕ) :
    Reduced k (span k n) true (span k n) (M.truncated b n root) := by
  have hh := l.depth b (le_refl (span k n)) _ .start
  rw [clear_fresh hf] at hh
  exact hh

end Bound
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
