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

public import Papers.quantum_learning_and_measurement.StopBridgeSingleMix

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


/-- `Trial` is given by `∃ φ : Mat (D × D) → Mat Unit → ℝ, Single b k true S Q n φ ∧ ∀ J, Channel
J → φ J (project (1:Col Unit)) = P J`. -/
def Trial (b k : ℕ) (S Q : ℝ) (n : ℕ) (P : Mat (D × D) → ℝ) :=
  ∃ φ : Mat (D × D) → Mat Unit → ℝ, Single b k true S Q n φ ∧
    ∀ J, Channel J → φ J (project (1:Col Unit)) = P J

theorem Single.trial (hs : 0 ≤ S) (hq : 0 ≤ Q) {X : Mat B}
    (hp : X.PosSemidef) (ht : X.trace = 1) (h : Single b k true S Q n P₁)
    (he : ∀ J, Channel J → P₁ J X = P J) : Trial b k S Q n P := by
  refine ⟨_,Single.prepare hs hq hp ht h,fun J hj => ?_⟩
  rw [Prepare.ensemble hp,he _ hj]

namespace Trial

theorem uniform [Nonempty I] (hs : 0 ≤ S) (hq : 0 ≤ Q)
    {G : I → Mat (D × D) → ℝ} (hg : ∀ i, Trial b k S Q n (G i)) :
    Trial b k S Q n (fun J => (∑ i, G i J) / dim I) := by
  unfold Trial at hg
  choose φ hφ he using hg
  refine ⟨_,Single.uniform hs hq hφ,fun J hj => ?_⟩
  dsimp only
  simp only [he _ J hj]

theorem raise (h : Trial b k S Q n P) (hb : b ≤ j) (hs : S ≤ s)
    (hq : Q ≤ d) (hn : n ≤ m) : Trial j k s d m P := by
  obtain ⟨φ,hφ,he⟩ := h
  exact ⟨φ,hφ.raise hb hs hq hn,he⟩

theorem congr (h : Trial b k S Q n P) (he : ∀ J, Channel J → P J = R J) :
    Trial b k S Q n R := by
  obtain ⟨φ,hφ,h₀⟩ := h
  exact ⟨φ,hφ,fun J hj => (h₀ J hj).trans (he J hj)⟩

end Trial
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
