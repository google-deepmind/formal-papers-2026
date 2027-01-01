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

public import Papers.quantum_learning_and_measurement.StopBridgeProductEffect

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

namespace Product
open QuantumLearning.StopBridge
variable {J : Mat (D × D)} {X₀ : Mat B} {G₀ : Mat C} {D₀ E₀ : Type}
  {W₀ : Matrix C B ℂ} {u₀ : Col B} {R : ℕ → Mat (D × D)}

variable {B' Y' : I → Type} [∀ i, Fintype (B' i)] [∀ i, DecidableEq (B' i)]
  [∀ i, Fintype (Y' i)] {R' : ∀ i, Matrix (B' i) B ℂ} {G' : ∀ i, Flow D (B' i) (Y' i)}
  {F' : Flow D (D × E) Y} {M' : Matrix Y B ℂ}

variable {P P₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}


/-- `certified` is given by `∃ H : Bool → Mat (Slots n D), JointTester H ∧ ∀ J, Channel J → rp (H
true) (copies n J) = P J`. -/
def certified (n : ℕ) (P : Mat (D × D) → ℝ) :=
  ∃ H : Bool → Mat (Slots n D), JointTester H ∧
    ∀ J, Channel J → rp (H true) (copies n J) = P J

theorem padded [Nonempty D] (hu : Adaptive D cap S U) (hl : ∀ y, U.length y ≤ n)
    (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) : certified n (fun J => accept (U.output J) T) := by
  choose Z iz V hV hv using fun y =>
    Coin.pad (D:=D) Nat.one_pos hu.nonneg (le_refl (0:ℝ)) 1 cap (n - U.length y)
  have had : Adaptive D cap S (U.thenDo V) := .join hu fun y => (hV y).adaptive
  have hn : ∀ z, (U.thenDo V).length z = n := fun z =>
    (congrArg (U.length z.1 + ·) (hv z.1 z.2)).trans (Nat.add_sub_of_le (hl z.1))
  obtain ⟨H,h,he⟩ := adaptive_effect had hn (T:=fun z => T z.1) (fun z => ht z.1)
  refine ⟨H,h,fun J hJ => ?_⟩
  dsimp only
  rw [he J hJ,accept,accept,Fintype.sum_sigma]
  refine sum_congr rfl fun y _ => ?_
  change ∑ z, U.output J y * (V y).output J z * T y = _
  rw [← Finset.sum_mul,← Finset.mul_sum,((hV y).adaptive.valid.law J hJ).total,mul_one]

theorem realized [Nonempty D] (h : Realized cap S n P P₀) : certified n P := by
  obtain ⟨Y,_,U,T,hU,ht,hn,hf⟩ := h
  obtain ⟨H,hh,he⟩ := padded hU hn ht
  exact ⟨H,hh,fun J hj => (he J hj).trans (hf J hj).1⟩

theorem plan [Nonempty D] (h : Plan b k L S Q n P) : certified n P := by
  obtain ⟨_,hr⟩ := h.realized
  exact realized hr

theorem laboratory [Nonempty D] (h : Finite.Laboratory D n L k S P) : certified n P :=
  plan (compile h)

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
