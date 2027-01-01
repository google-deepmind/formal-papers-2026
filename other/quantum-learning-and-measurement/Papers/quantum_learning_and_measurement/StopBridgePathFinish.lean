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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteJoint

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

variable {l : Limit} {U : Experiment D H}


/-- Calls in the companion construction. -/
inductive Calls (M : Loop D H) : H → ℕ → Prop
  | zero (h : H) : Calls M h 0
  | one {h : H} {x : (M.choice h).X} (hg : M.go h x = true) : Calls M h 1
  | next {h : H} {x : (M.choice h).X} (hg : M.go h x = true)
      (y : (M.record h x).X) {n : ℕ} (hc : Calls M (M.step h x y) n) : Calls M h (n+1)

/-- `Ends` is given by `∀ r, M.Calls h r → r ≤ n`. -/
def Ends (M : Loop D H) (h : H) (n : ℕ) := ∀ r, M.Calls h r → r ≤ n

theorem Ends.zero (he : M.Ends h 0) (x : (M.choice h).X) : M.go h x = false :=
  Bool.eq_false_iff.mpr fun hg => Nat.not_succ_le_zero _ (he _ (.one hg))

theorem Ends.tail (he : M.Ends h (n + 1)) (hg : M.go h x = true) (y : (M.record h x).X) :
    M.Ends (M.step h x y) n := fun _ hc => Nat.le_of_succ_le_succ (he _ (.next hg y hc))

theorem Ends.first (he : ∀ x, M.go h x = false) : M.Ends h 0 := by
  intro r hr
  cases hr with
  | zero => exact le_rfl
  | one hg => exact (Bool.false_ne_true ((he _).symm.trans hg)).elim
  | next hg => exact (Bool.false_ne_true ((he _).symm.trans hg)).elim

theorem Ends.next (he : ∀ x, M.go h x = true → ∀ y, M.Ends (M.step h x y) n) :
    M.Ends h (n+1) := by
  intro r hr
  cases hr with
  | zero => exact Nat.zero_le _
  | one hg => omega
  | next hg y hc => exact Nat.succ_le_succ (he _ hg y _ hc)

theorem match_action
    (he : ∀ x Q, M.conditional h x Q J n = M.conditional h x Q J m) (P : M.State h) :
    M.logbook h P J n = M.logbook h P J m := by
  funext b
  unfold logbook
  rw [run_action,run_action]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    congrFun (he x (Operation.pass ((M.before h).factors x) P)) b)

theorem match_future
    (he : ∀ y Q, M.logbook (M.step h x y) Q J n = M.logbook (M.step h x y) Q J m)
    (Q : Mat (M.Output h x)) : M.future h x Q J n = M.future h x Q J m := by
  funext b
  exact integral_congr_ae (Eventually.of_forall fun y =>
    congrFun (he y (Operation.pass ((M.after h x).factors y) Q)) b)

end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
