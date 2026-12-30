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

public import Papers.quantum_learning_and_measurement.StopBridgeEveryQubit
public import Papers.quantum_learning_and_measurement.CertFiniteLifetime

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

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}

variable {A' : Mat (D × D) → Prop} {M : Set ℝ} {v₀ u₀ : ℝ}


theorem total_le (k L : ℕ) (Q : ℝ) : total k L Q ≤ ((L-1:ℕ):ℝ) * k := by
  rw [total,mul_comm]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)

theorem total_allows (hk : 0 < k) (h : ((t - 1 : ℕ) : ℝ) * k ≤ total k L Q) :
    bitCost k t ≤ Q := by
  rw [total,mul_comm] at h
  exact (le_div_iff₀ (bits_pos (by omega : 1 < k+1))).mp
    ((le_of_mul_le_mul_left h (by positivity : (0:ℝ) < k)).trans (min_le_right _ _))

theorem compile_total [Nonempty D] (hk : 0 < k) (hq : 0 ≤ Q)
    (h : Finite.Laboratory D n L k (total k L Q) P) :
    Plan (k+1) k L (total k L Q) Q n P :=
  compile_bits h hq fun _ _ _ _ hs => total_allows hk hs

/-- `logarithmic` is given by `{η | ∃ S, η ∈ prices A b k L S Q n}`. -/
def logarithmic (A : Mat (D × D) → Prop) (b k L : ℕ) (Q : ℝ) (n : ℕ) :=
  {η | ∃ S, η ∈ prices A b k L S Q n}

theorem every_bit (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hn : 0 < n) (hl : 0 < L) (hk : 0 < k) (hb : k + 1 ≤ b)
    (hd : k ≤ Fintype.card D) (hq : 0 ≤ Q) :
    band (scale D n k (total k L Q) ε) (logarithmic A' b k L Q n) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (hk.trans_le hd)
  have hS := total_nonneg k L hq
  apply sandwich (A':=A') (k:=k) (n:=n) (S:= total k L Q) _ (Risk.bound hs k n hS)
  · obtain ⟨P,hP,hp,hh⟩ := every_budget (D:=D) hn hl hS (total_le _ _ _) hd hs.range hs.upper
    exact ⟨_,P,(compile_total hk hq hP).raise hb le_rfl le_rfl le_rfl le_rfl,hp,
      fun J hj => hh _ (ha J hj).1 (ha J hj).2⟩
  rintro η ⟨S,hη⟩
  exact subset_bits hk (fun J hj => (ha J hj).1) hη

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
