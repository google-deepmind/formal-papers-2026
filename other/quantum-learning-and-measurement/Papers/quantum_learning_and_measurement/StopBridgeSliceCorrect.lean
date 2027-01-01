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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceCaps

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

theorem prefix_test (ht : Tᴴ * T = 1) (U : Test T H) (n : ℕ) (ha : Physical A) :
    (truncate ht U true n).Correct A p η ↔
      U.approval (choiOp T) n = p ∧ ∀ J, A J → U.approval J n ≤ η := by
  rw [(hard ht U true n).miss ht ha,record ht U true n (unitary_channel T ht)]
  refine and_congr Iff.rfl (forall_congr' fun J => forall_congr' fun hj => ?_)
  rw [record ht U true n (ha J hj)]
  rfl

theorem correct (ht : Tᴴ * T = 1) (ha : Physical A) (hn : U.By n) :
    (truncate ht U true n).Correct A p η ↔ U.Correct A p η :=
  (prefix_test ht U n ha).trans (hn.correct ht ha).symm

theorem expected (ht : Tᴴ * T = 1) (U : Test T H) (n : ℕ) :
    (truncate ht U true n).expected = ENNReal.ofReal (U.cost n) := by
  rw [((hard ht U true n).cost ht).1,record ht U true n (unitary_channel T ht)]
  rfl

theorem same_cost (ht : Tᴴ * T = 1) (hn : U.By n) :
    (truncate ht U true n).expected = U.expected :=
  (expected ht U n).trans (Free.stopping ht hn).1.symm

theorem coherent (U : Test T H) (hj : Channel J) : Coherent (U.book J) :=
  (Ready.universal ⟨U.core,U.measured⟩ U.root).coherent U.fresh U.positive U.unit hj

theorem faulty (ha : Physical A) (hc : U.Correct A p η) (n : ℕ) (hj : A J) :
    U.approval J n ≤ η := by
  obtain ⟨q,hq,hh⟩ := hc.2 J hj
  have hv := coherent U (ha J hj)
  have hm : Monotone (U.approval J) := monotone_nat_of_le_succ (fun r => (hv.next r).1 true)
  have he : q ≤ 1 - U.approval J n := by
    apply le_of_tendsto hh
    filter_upwards [eventually_ge_atTop n] with m hnm
    have hr : U.approval J m + U.rejection J m ≤ 1 := hv.incomplete m
    linarith only [hr,hm hnm]
  linarith only [he,hq]

end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
