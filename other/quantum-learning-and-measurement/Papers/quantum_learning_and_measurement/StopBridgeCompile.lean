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

public import Papers.quantum_learning_and_measurement.StopBridgeTrialLottery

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

variable {F₀ : Samples D → Matrix D A ℂ}


theorem coherent_plan [Nonempty D] [Nonempty A]
    (hr : ‖r₀‖ = 1) (hw : ∀ s, (F₀ s)ᴴ * F₀ s = 1) (hk : Fintype.card A = k)
    (ht : 0 < t) (hl : t ≤ L) (hs : ((t - 1 : ℕ) : ℝ) * k ≤ S) (hq : bitCost k t ≤ Q) (n : ℕ) :
    Plan (k+1) k L S Q n (fun J => (1 - blockReject F₀ r₀ t J)^(n/t)) := by
  have hS := (by positivity : (0:ℝ) ≤ ((t-1:ℕ):ℝ) * k).trans hs
  have hQ := (bitCost_nonneg k t).trans hq
  have hf := (block_trial hr hw hk ht hs hq).plan hl
  exact (hf.power hS hQ (n/t)).raise le_rfl le_rfl le_rfl le_rfl (Nat.div_mul_le_self n t)

theorem bitCost_mono (k : ℕ) (ht : t ≤ L) : bitCost k t ≤ bitCost k L :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right ht 1)) (bits_nonneg _)

theorem compile [Nonempty D] (h : Finite.Laboratory D n L k S P) :
    Plan (k+1) k L S (bitCost k L) n P := by
  cases h with
  | independent _ hl hs => exact bell_plan hl hs (bitCost_nonneg _ _) _
  | coherent r W hr hw hk t ht _ hl hs =>
    have h₀ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    exact coherent_plan hr hw (Fintype.card_fin _) ht hl hs (bitCost_mono _ hl) _

theorem compile_bits [Nonempty D] (h : Finite.Laboratory D n L k S P) (hq : 0 ≤ Q)
    (hh : ∀ t, 0 < t → t ≤ n → t ≤ L → ((t - 1 : ℕ) : ℝ) * k ≤ S → bitCost k t ≤ Q) :
    Plan (k+1) k L S Q n P := by
  cases h with
  | independent _ hl hs => exact bell_plan hl hs hq _
  | coherent r W hr hw hk t ht hn hl hs =>
    have h₀ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    exact coherent_plan hr hw (Fintype.card_fin _) ht hl hs (hh _ ht hn hl hs) _

theorem compile_adaptive [Nonempty D] (h : Finite.Laboratory D n L k S P) :
    ∃ C : Mat (D × D) → ℝ, Realized k S n P C := (compile h).realized

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
