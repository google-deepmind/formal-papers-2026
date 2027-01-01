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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownLoop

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

open Phase.Certification.Finite
variable {T₁ V₁ : Mat D} {T₂ : Mat B} {K₁ : Fin n → Mat (D × D)}

open Operation
variable {B₁ : Register} {Y₁ : Events} {C₁ : Y₁.X → Register}
  {M₁ : Instrument B₁ Y₁ C₁} {V₂ : Mat B₁.X}


theorem run_targets {G G' : ∀ x, Reply D (C₁ x).X n}
    (he : ∀ x P K, G x P K = G' x P (targets V₁ K))
    (P : Mat B₁.X) (K : Fin n → Mat (D × D)) :
    M₁.run G P K = M₁.run G' P (targets V₁ K) :=
  integral_congr_ae (Eventually.of_forall fun x => he x (pass (M₁.factors x) P) K)

theorem follows (M : Loop D H) (V : Mat D) (b : Bool) (n : ℕ) : M.Follows V b n := by
  induction n with
  | zero => intro h P K; rfl
  | succ n ih =>
    intro h P K
    rw [run_action,run_action]
    exact run_targets (M₁:=M.before h)
      (G:=(M.post V).action b (n+1) h) (G':=M.action b (n+1) h) (V₁:=V) (ih.choose h) P K

theorem action_post (M : Loop D H) (V : Mat D) (b : Bool) (n : ℕ)
    (h : H) (x : (M.choice h).X) (P : Mat (M.Output h x)) (K : Fin n → Mat (D × D)) :
    (M.post V).action b n h x P K = M.action b n h x P (targets V K) := by
  cases n with
  | zero => rfl
  | succ n => exact (M.follows V b n).choose h x P K

theorem post_logbook (M : Loop D H) (V : Mat D) (h : H) (P : M.State h) (J : Mat (D × D)) :
    (M.post V).logbook h P J = M.logbook h P (channelTarget V J) :=
  funext fun n => funext fun b => M.follows V b n h P (fun _ => J)

end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
