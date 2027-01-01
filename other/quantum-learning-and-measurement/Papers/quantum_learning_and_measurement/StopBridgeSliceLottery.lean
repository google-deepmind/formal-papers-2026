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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceWired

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

open Known Build Build.Coin Transfer Engine.Machine

/-- `Randomized` in the companion construction. -/
def Randomized (T : Mat D) (ε : ℝ) (P : Mat (D × D) → ℝ) (U : Board.Trial T) :=
  FiniteTree U ∧ U.By (size ε) ∧ U.Correct (noise T ε) 1 (1 - ε / (3504386 * dim D)) ∧
  U.expected = ENNReal.ofReal (ε * size ε) ∧
  ∀ J, Channel J → U.record J (size ε) true =
    ((1-ε)+ε*P (channelTarget Tᴴ J),ε * size ε)

theorem lottery (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ (P : Mat (D × D) → ℝ) (U : Board.Trial T),
      strategy D ε P ∧ Randomized T ε P U ∧ 1 ≤ ε * size ε ∧ ε * size ε ≤ 2 := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨P,hP,hu,hp,hh⟩ := physical_coin hd he he'
  obtain ⟨Z,hz⟩ := produce (implement (Lottery.realized hP))
  have h₀ := hz.rotated (Known.adjoint ht)
  have hx : 1 ≤ ε * size ε := by rw [mul_comm];exact (ceil_bounds he he').2.1
  refine ⟨P,Z.aimed ht,hP,⟨aimed_tree Z ht,Z.aimed_by ht,?_,h₀.cost ht,
    fun _ hj => h₀.value ht hj⟩,hx,hu⟩
  exact hz.aimed ht (Price.all_channels ht ε).physical (noise_pair ht ε) hp
    (fun J hJ => by linarith only [hh J hJ])

end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
