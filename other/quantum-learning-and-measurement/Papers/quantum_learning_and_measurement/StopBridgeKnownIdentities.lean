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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownSequential
public import Papers.quantum_learning_and_measurement.StopBridgeKnownMinimax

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

namespace Minimax

variable {R : (Mat (D × D) → ℝ) → Prop} {P : Mat (D × D) → ℝ}


/-- `Identities` in the companion construction. -/
def Identities (T : Mat D) (A : Mat (D × D) → Prop) :=
  (∀ n, sInf (risk T A n) = sInf (worst A (products T n))) ∧
  (∀ l n, sInf (misses T A l n) =
    sInf (worst A (paths T n (fun _ U => U.Literal l)))) ∧
  (∀ w n, sInf (errors T A n w) = sInf (worst A (paths T n (fun _ U => U.Fits w))))

theorem identities (ht : Tᴴ * T = 1) (hp : Physical A) (ha : ∃ J, A J) : Identities T A :=
  ⟨product_infimum hp ha T,lifetime_infimum ht hp ha,general_infimum ht hp ha⟩

theorem gate_noise (h : gates T ε J) : noise T ε J := by
  obtain ⟨V,hV,rfl⟩ := h
  exact ⟨unitary_channel V hV.1,hV.2⟩

theorem witness (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D) (he : ε ≤ 1) :
    ∃ J, gates T ε J := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  have hv := shift_qualifies (ε:=ε) hd i (show ‖(-1:ℂ)‖ = 1 by simp)
    (by rw [show (-1:ℂ)-1 = -(2:ℂ) by ring,norm_neg,Complex.norm_ofNat]; linarith)
  exact ⟨_,(gates_pair ht ε).backward.fault _ ⟨_,hv,rfl⟩⟩

theorem all_promises (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D) (he : ε ≤ 1) :
    Identities T (noise T ε) ∧ Identities T (gates T ε) := by
  obtain ⟨J,hJ⟩ := witness ht hd he
  exact ⟨identities ht (fun _ h => h.1) ⟨J,gate_noise hJ⟩,
    identities ht (fun _ h => (gate_noise h).1) ⟨J,hJ⟩⟩

end Minimax
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
