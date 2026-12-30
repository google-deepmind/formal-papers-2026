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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceEquality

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

open Known Known.Minimax

/-- `trials` is given by `∃ U : Board.Trial T, C U ∧ U.By n ∧ (U.record (choiOp T) n true).1 = 1 ∧
∀ J, P J = (U.record J n true).1`. -/
def trials (T : Mat D) (n : ℕ) (C : Board.Trial T → Prop) (P : Mat (D × D) → ℝ) :=
  ∃ U : Board.Trial T, C U ∧ U.By n ∧ (U.record (choiOp T) n true).1 = 1 ∧
    ∀ J, P J = (U.record J n true).1

theorem path_bounded (ht : Tᴴ * T = 1) (hp : Physical A) (C : Board.Trial T → Prop) :
    Bounded A (trials T n C) := by
  rintro P ⟨U,_,_,_,hP⟩ J hJ
  rw [hP,U.record_eq ht (hp J hJ)]
  exact (U.test ht).range (hp J hJ) n

theorem sequential (ht : Tᴴ * T = 1) (hp : Physical A) (ha : ∃ J, A J)
    (C : Board.Trial T → Prop) :
    sInf {η : ℝ | ∃ U : Board.Trial T, C U ∧ U.By n ∧ U.Correct A 1 η} =
      sInf (worst A (trials T n C)) := by
  rw [← equality ha (path_bounded ht hp C)]
  congr 1
  apply Set.Subset.antisymm
  · rintro η ⟨U,hc,hn,h⟩
    obtain ⟨he,hf⟩ := (hn.miss ht hp).mp h
    exact ⟨_,⟨U,hc,hn,he,fun _ => rfl⟩,hf⟩
  rintro η ⟨P,⟨U,hc,hn,he,hP⟩,hf⟩
  exact ⟨U,hc,hn,(hn.miss ht hp).mpr
    ⟨he,fun J hj => (hP J).symm.trans_le (hf J hj)⟩⟩

/-- `Identities` in the companion construction. -/
def Identities (T : Mat D) (A : Mat (D × D) → Prop) :=
  (∀ n, sInf (risk T A n) = sInf (worst A (products T n))) ∧
  (∀ l n, sInf (Price.misses T A l n) =
    sInf (worst A (trials T n (fun U => U.Literal l)))) ∧
  (∀ w n, sInf (Price.errors T A n w) =
    sInf (worst A (trials T n (fun U => Price.limited U w))))

theorem identities (ht : Tᴴ * T = 1) (hp : Physical A) (ha : ∃ J, A J) :
    Identities T A :=
  ⟨product_infimum hp ha T,fun _ _ => sequential ht hp ha _,fun _ _ => sequential ht hp ha _⟩

theorem all_promises (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D) (he : ε ≤ 1) :
    Identities T (noise T ε) ∧ Identities T (gates T ε) := by
  obtain ⟨J,hJ⟩ := witness ht hd he
  exact ⟨identities ht (fun _ h => h.1) ⟨J,gate_noise hJ⟩,
    identities ht (fun _ h => (gate_noise h).1) ⟨J,hJ⟩⟩

end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
