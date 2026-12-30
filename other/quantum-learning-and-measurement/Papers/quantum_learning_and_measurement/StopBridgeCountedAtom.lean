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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedRank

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

namespace Atomic
variable {Y Z : Type} [Fintype Y] [Fintype Z]
  [DecidableEq Y] [DecidableEq Z]

variable {V : Matrix Z Y ℂ} {P : Mat Y} {S₀ : Mat Z → ℝ × ℝ}


theorem collapse (V : Matrix Z Y ℂ) (P : Mat Y) :
    (sector V).mass.real Set.univ • Records.forward P ((sector V).density ()) = push V P := by
  have hx := (sector V).output_event MeasurableSet.univ P
  rw [setIntegral_univ,univ,forward] at hx
  have he : (fun x => pass ((sector V).kraus x) P) =
      (fun _ : Unit => Records.forward P ((sector V).density ())) := by
    funext x
    cases x
    exact (sector V).pass_eq _ _
  rwa [he,integral_const] at hx

theorem collapse_value (V : Matrix Z Y ℂ) (P : Mat Y) (S : Mat Z → ℝ × ℝ)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ Q : Mat Z, S (c • Q) = c • S Q) :
    (∫ x, S (Records.forward P ((sector V).density x)) ∂(sector V).mass) =
      S (push V P) := by
  have he : (fun x => S (Records.forward P ((sector V).density x))) =
      (fun _ : Unit => S (Records.forward P ((sector V).density ()))) := by
    funext x
    cases x
    rfl
  rw [he,integral_const,← hs _ measureReal_nonneg,collapse]

theorem constant (V : Matrix Z Y ℂ) (P : Mat Y) (S : Mat Z → ℝ × ℝ)
    (hl : IsLinearMap ℝ S) :
    (∫ x, S (Records.forward P ((sector V).density x)) ∂(sector V).mass) = S (push V P) :=
  collapse_value V P S fun c _ Q => hl.map_smul c Q

end Atomic
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
