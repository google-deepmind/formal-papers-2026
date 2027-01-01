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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceCorrect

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

open Known

theorem bounded_cost (ht : Tᴴ * T = 1) (U : Test T H) (n : ℕ) :
    (truncate ht U true n).expected ≤ U.expected := by
  have hv := coherent U (unitary_channel T ht)
  have hm : Monotone U.cost := monotone_nat_of_le_succ (fun r => (hv.next r).2.1)
  rw [expected]
  exact ge_of_tendsto (Free.TestLimit ht U) ((eventually_ge_atTop n).mono
    fun _ h => ENNReal.ofReal_le_ofReal (hm h))

theorem tendsto_cost (ht : Tᴴ * T = 1) (U : Test T H) :
    Tendsto (fun n => (truncate ht U true n).expected) atTop (𝓝 U.expected) := by
  simp only [expected]
  exact Free.TestLimit ht U

theorem finite_limits (ht : Tᴴ * T = 1) (ha : Physical A) (hc : U.Correct A p η) :
    ∃ (Y : ℕ → Board.Trial T) (p₀ : ℕ → ℝ),
      Tendsto p₀ atTop (𝓝 p) ∧ Tendsto (fun n => (Y n).expected) atTop (𝓝 U.expected) ∧
      ∀ n, FiniteTree (Y n) ∧ (Y n).By n ∧
        (Y n).Correct A (p₀ n) η ∧ (Y n).expected ≤ U.expected ∧
        (∀ l, U.Literal l → (Y n).Literal l) ∧
        (∀ S, U.Charged S → (Y n).Charged S) ∧
        (∀ k, U.Width k → (Y n).Width k) ∧
        ∀ J, Channel J → (Y n).record J n true = U.book J n true := by
  refine ⟨truncate ht U true,U.approval (choiOp T),hc.1,tendsto_cost ht U,fun n =>
    ⟨finite_tree ht U _ n,hard ht U _ n,(prefix_test ht U n ha).mpr ⟨rfl,?_⟩,
      bounded_cost ht U n,fun _ => literal ht true n,fun _ => charged ht true n,
      fun _ => preserves ht true n,fun _ => record ht U true n⟩⟩
  exact fun _ hJ => faulty ha hc n hJ

end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
