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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceLimit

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

open Loop
namespace Slice

variable {H : Type} {M : Loop D H} {h : H} {x : (M.choice h).X}
  {P : M.State h} {Q : Mat (M.Output h x)} {b : Bool}
  {T : Mat D} {A : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}
  {U : Known.Test T H} {R : Board.Trial T} {w₀ : Option ℕ}

/-- `finite` is given by `truncate ht (R.test ht) b n`. -/
def finite (ht : Tᴴ * T = 1) (R : Board.Trial T) (b : Bool) (n : ℕ) : Board.Trial T :=
  truncate ht (R.test ht) b n

theorem reduction (ht : Tᴴ * T = 1) (R : Board.Trial T) (b : Bool) (n : ℕ) :
    let Y := finite ht R b n
    FiniteTree Y ∧ Y.By n ∧ (∀ l, R.Literal l → Y.Literal l) ∧
    (∀ S, R.Charged S → Y.Charged S) ∧ (∀ k, R.Width k → Y.Width k) ∧
    ∀ P : R.board.State R.root, P.PosSemidef → ∀ K, (∀ i, Channel (K i)) →
      (finite ht R b n).board.run b n (finite ht R b n).root P K =
        R.board.run b n R.root P K := by
  let U := R.test ht
  refine ⟨finite_tree ht U b n,hard ht U b n,fun _ => literal ht b n (U:=U),
    fun _ => charged ht b n (U:=U),fun _ => preserves ht b n (U:=U),?_⟩
  intro P hp K hk
  exact ((design U b).delivers n U.root P hp K hk).trans
    (R.valid.value b hp hk).symm

theorem fixed (ht : Tᴴ * T = 1) (ha : Physical A) (hc : R.Correct A p η) (hn : R.By n) :
    let Y := finite ht R true n
    Y.Correct A p η ∧ Y.expected = R.expected := by
  have h : (R.test ht).By n := hn
  exact ⟨(correct ht ha h).mpr ((R.correct_iff ht ha).mp hc),
    (same_cost ht h).trans (R.expected_eq ht).symm⟩

theorem limit (ht : Tᴴ * T = 1) (ha : Physical A) (hc : R.Correct A p η) :
    ∃ (Y : ℕ → Board.Trial T) (p₀ : ℕ → ℝ),
      Tendsto p₀ atTop (𝓝 p) ∧ Tendsto (fun n => (Y n).expected) atTop (𝓝 R.expected) ∧
      ∀ n, FiniteTree (Y n) ∧ (Y n).By n ∧
        (Y n).Correct A (p₀ n) η ∧ (Y n).expected ≤ R.expected ∧
        (∀ l, R.Literal l → (Y n).Literal l) ∧
        (∀ S, R.Charged S → (Y n).Charged S) ∧
        (∀ k, R.Width k → (Y n).Width k) ∧
        ∀ J, Channel J → (Y n).record J n true = R.record J n true := by
  rw [R.expected_eq ht]
  obtain ⟨Y,P,hp,hc',hy⟩ := finite_limits ht ha ((R.correct_iff ht ha).mp hc)
  refine ⟨Y,P,hp,hc',fun n => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hy n
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,fun J hj => (R.record_eq ht hj).symm ▸ h₈ J hj⟩

end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
