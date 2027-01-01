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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownEndpoints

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

namespace Known
variable {T V W : Mat D} {A B : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}

open Build
variable {w₀ : Option ℕ}

variable {M : Set ℝ}

variable {U : Test T H} {R₀ : ℝ≥0∞}


/-- `Test.Charged` is given by `∀ h, U.loop.Hit U.root h → U.loop.fresh h = true → ∀ cuts,
U.loop.Walk h cuts → spend (level D) cuts ≤ S`. -/
def Test.Charged (U : Test T H) (S : ℝ) :=
  ∀ h, U.loop.Hit U.root h → U.loop.fresh h = true →
    ∀ cuts, U.loop.Walk h cuts → spend (level D) cuts ≤ S

/-- `Test.expected` is given by `∑' n : ℕ, ENNReal.ofReal ((n:ℝ) * ending (U.book (choiOp T)) n)`.
-/
def Test.expected (U : Test T H) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((n:ℝ) * ending (U.book (choiOp T)) n)

theorem Test.Literal.charged (h : U.Literal l) : U.Charged (l.room D) := by
  intro j hj hf cuts hs
  apply (h j hj hf cuts hs).room
  cases hs with
  | nil => exact Or.inl rfl
  | last hg => exact Or.inr ⟨[],by rw [width,hf]; rfl⟩
  | next hg _ _ => exact Or.inr ⟨_,by rw [width,hf]; rfl⟩

theorem Reduction.charged (h₀ : Reduction T W V A B) {U : Test W H}
    (h : U.Charged S) : (h₀.pull U).Charged S :=
  fun j hj hf cuts hs => h j (post_hit hj) hf cuts (post_walk hs)

theorem Reduction.expected (h₀ : Reduction T W V A B) (U : Test W H) :
    (h₀.pull U).expected = U.expected := by
  rw [Test.expected,Test.expected,h₀.target_book]

theorem Test.Charged.capped {U : Test (1 : Mat D) H} (h : U.Charged S) :
    (experiment U).Capped (Fintype.card D) S :=
  fun j hj hf cuts hs => ⟨h j hj.hit hf cuts hs.walk,fun _ _ => min_le_right _ _⟩

end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
