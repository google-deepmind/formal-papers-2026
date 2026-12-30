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

public import Papers.quantum_learning_and_measurement.StopBridgeLifetimeWalls
public import Papers.quantum_learning_and_measurement.CertFiniteSingle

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

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}

variable {A' : Mat (D × D) → Prop} {M : Set ℝ} {v₀ u₀ : ℝ}

variable {perfect : Bool}


theorem Schedule.trim (h : Schedule D b k L S Q U) (hn : ∀ y, U.length y ≤ n) :
    Schedule D b k n (Risk.trimmed S n k) Q U := by
  induction h with
  | start hf hw hp _ ha => exact .start (hf.budget hn) hw hp hn ha
  | join _ hg ih ig =>
    exact .join (ih (Run.length_first (fun y => (hg y).adaptive.valid) hn))
      (fun y => ig y (Run.length_next hn y))

theorem Plan.trim (h : Plan b k L S Q n P) :
    Plan b k n (((n-1:ℕ):ℝ) * k) Q n P := by
  obtain ⟨Y,iy,U,T,hU,hn,ht,hf⟩ := h
  exact ⟨Y,iy,U,T,(hU.trim hn).raise le_rfl le_rfl (min_le_right _ _) le_rfl,hn,ht,hf⟩

theorem single_register (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (ha : ∀ J, A' J → ChannelFault D ε J) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 1752195 * (dim D / ε * log (1/η)) ∧
      η ∈ levels A' 2 1 n ((n-1:ℕ):ℝ) n := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨n,hn,hm,P,hP,hp,hh⟩ := one_qubit hd he he' hη hη'
  refine ⟨n,hn,hm,bitCost 1 (1+⌈dim D / ε⌉₊),P,?_,hp,fun J hj => hh J (ha J hj).1 (ha J hj).2⟩
  simpa only [Nat.cast_one,mul_one] using (compile hP).trim

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
