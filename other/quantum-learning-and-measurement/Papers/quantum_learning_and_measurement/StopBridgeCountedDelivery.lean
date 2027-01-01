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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedSource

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

open Engine Engine.Machine Loop
namespace Transfer
variable {G : Graph D} {h : G.H} {x : (G.gate h).X} {P : Mat (G.slots h).cell.X}
  {U : Mat D} {b : Bool}

variable {A B : Mat (D × D) → Prop} {P₀ C₀ : Mat (D × D) → ℝ}
  {l : Limit} {T : Mat D} {k : ℕ}

namespace Source
open Known
variable {A₀ : Source D k n S}


theorem Gives.rotated (he : A₀.Gives P₀ C₀) (u : Uᴴ * U = 1) :
    (A₀.rotated u).Gives (fun J => P₀ (channelTarget U J)) (fun J => C₀ (channelTarget U J)) := by
  intro J hj
  exact (congrFun (rotate_value A₀.graph U n A₀.root A₀.initial J) true).trans
    (he _ (Finite.post_channel hj u))

theorem Gives.value (he : A₀.Gives P₀ C₀) (ht : Tᴴ * T = 1) (hj : Channel J) :
    (A₀.test ht).record J n true = (P₀ J,C₀ J) := by
  rw [A₀.delivered ht]
  exact he J hj

theorem Gives.correct (he : A₀.Gives P₀ C₀) (ht : Tᴴ * T = 1) (ha : Physical A)
    (hp : P₀ (choiOp T) = p) (hf : ∀ J, A J → P₀ J ≤ η) :
    (A₀.test ht).Correct A p η := by
  rw [(A₀.by_limit ht).miss ht ha]
  exact ⟨(congrArg Prod.fst (he.value ht (unitary_channel T ht))).trans hp,
    fun J hj => (congrArg Prod.fst (he.value ht (ha J hj))).trans_le (hf J hj)⟩

theorem Gives.cost (he : A₀.Gives P₀ C₀) (ht : Tᴴ * T = 1) :
    (A₀.test ht).expected = ENNReal.ofReal (C₀ (choiOp T)) := by
  rw [((A₀.by_limit ht).cost ht).1,he.value ht (unitary_channel T ht)]

/-- `aimed` is given by `(A₀.rotated (adjoint ht)).test ht`. -/
def aimed (A₀ : Source D k n S) (ht : Tᴴ * T = 1) :=
  (A₀.rotated (adjoint ht)).test ht

theorem aimed_by (A₀ : Source D k n S) (ht : Tᴴ * T = 1) : (A₀.aimed ht).By n :=
  (A₀.rotated (adjoint ht)).by_limit ht

theorem Fits.aimed (hl : A₀.Fits l) (ht : Tᴴ * T = 1) : (A₀.aimed ht).Literal l :=
  (A₀.rotated (adjoint ht)).literal ht (A₀.rotated_fits _ hl)

theorem Gives.aimed (he : A₀.Gives P₀ C₀) (ht : Tᴴ * T = 1) (ha : Physical A)
    (h₀ : Pair T A B) (hp : P₀ (choiOp 1) = p) (hf : ∀ J, B J → P₀ J ≤ η) :
    (A₀.aimed ht).Correct A p η :=
  (he.rotated (adjoint ht)).correct ht ha
    ((congrArg P₀ h₀.forward.target).trans hp)
    (fun J hj => hf _ (h₀.forward.fault J hj))

end Source
end Transfer
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
