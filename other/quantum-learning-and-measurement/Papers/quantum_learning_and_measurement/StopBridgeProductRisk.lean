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

public import Papers.quantum_learning_and_measurement.StopBridgeProductPlan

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

namespace Product
open QuantumLearning.StopBridge
variable {J : Mat (D × D)} {X₀ : Mat B} {G₀ : Mat C} {D₀ E₀ : Type}
  {W₀ : Matrix C B ℂ} {u₀ : Col B} {R : ℕ → Mat (D × D)}

variable {B' Y' : I → Type} [∀ i, Fintype (B' i)] [∀ i, DecidableEq (B' i)]
  [∀ i, Fintype (Y' i)] {R' : ∀ i, Matrix (B' i) B ℂ} {G' : ∀ i, Flow D (B' i) (Y' i)}
  {F' : Flow D (D × E) Y} {M' : Matrix Y B ℂ}

variable {P P₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}



variable {perfect : Bool} {M : Set ℝ} {F₀ : Bool → Mat (Slots n D)}


theorem channel_subset [Nonempty D] :
    Risk.misses (ChannelFault D ε) cap n S ⊆ Noise.misses D n ε := by
  rintro η ⟨Y,_,U,T,hU,ht,hp,h,hn⟩
  obtain ⟨H,hH,he⟩ := padded hU hn ht
  exact ⟨H,hH,(he _ (unitary_channel _ (by simp))).trans hp,
    fun J hj hf => (he J hj).trans_le (h J ⟨hj,hf⟩)⟩

theorem unitary_subset [Nonempty D] :
    Risk.misses (UnitFault D ε) cap n S ⊆ Short.misses D n ε := by
  rintro η ⟨Y,_,U,T,hU,ht,hp,h,hn⟩
  obtain ⟨H,hH,he⟩ := padded hU hn ht
  exact ⟨H,hH,(he _ (unitary_channel _ (by simp))).trans hp,fun V hv =>
    (he _ (unitary_channel _ hv.1)).trans_le (h _ ⟨V,hv,rfl⟩)⟩

theorem unrestricted [Nonempty D] (ha : ∀ J, A' J → ChannelFault D ε J)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    exp (-(Short.scale (Fintype.card D) n ε / 1752193)) ∈ levels A' (Fintype.card D+1)
      (Fintype.card D) n (Coin.full D n) n := by
  rw [Short.scale,Short.linear,Short.quadratic,mul_pow]
  exact achievability ha (Finite.unconstrained hn he he') le_rfl

theorem channel_possible [Nonempty D] (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    exp (-(Short.scale (Fintype.card D) n ε / 1752193)) ∈ Noise.misses D n ε :=
  channel_subset (subset physical_channels (unrestricted (fun _ h => h) hn he he'))

theorem unitary_possible [Nonempty D] (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    exp (-(Short.scale (Fintype.card D) n ε / 1752193)) ∈ Short.misses D n ε :=
  unitary_subset (subset physical_gates (unrestricted unit_fault hn he he'))

theorem qubit_upper (hd : Fintype.card D = 2) (he : 0 ≤ ε) (n : ℕ) :
    (1-ε^2)^n ∈ Short.misses D n ε := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  exact unitary_subset (subset (b:=1) (L:=1) (k:=0) (S:=0) physical_gates
    ⟨0,qubit_possible hd he Nat.one_pos le_rfl le_rfl 1 0 n⟩)

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
