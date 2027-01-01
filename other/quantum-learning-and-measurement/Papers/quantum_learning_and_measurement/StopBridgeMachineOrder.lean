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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineSandwich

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

namespace Loop.Campaign
open Engine
variable {U : Campaign D H cap S}

open Build
variable {b k L : ℕ} {Q : ℝ} {perfect : Bool} {M : Set ℝ}


theorem include_levels [Nonempty D] (ha : Physical A') :
    hardLevels perfect A' b k L S η ⊆ fixed perfect A' k S η := by
  rintro c ⟨_,h⟩
  exact direct_subset ha h

theorem both (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hl : 0 < L) (hk : k ≤ Fintype.card D)
    (hS : 0 ≤ S) (hL : S ≤ ((L - 1 : ℕ) : ℝ) * k) (hr : allowed perfect η) :
    costBand (Resources.cost (dim D) S ε * log (1/η)) (fixed perfect A' k S η) ∧
    costBand (Resources.cost (dim D) S ε * log (1/η)) (costs perfect A' k S η) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := hs.size;omega)
  have hp : Physical A' := fun J hj => (ha J hj).1
  have hu : hardLevels perfect A' (k+1) k L S η ⊆ fixed perfect A' k S η := include_levels hp
  exact ⟨cost_between hs ha hl hk le_rfl hS hL hr hu fixed_subset,
    cost_between hs ha hl hk le_rfl hS hL hr (hu.trans fixed_subset) (Set.Subset.refl _)⟩

theorem every (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hn : 0 < n) (hl : 0 < L) (hk : k ≤ Fintype.card D)
    (hS : 0 ≤ S) (hL : S ≤ ((L - 1 : ℕ) : ℝ) * k) :
    Build.band (Build.scale D n k S ε) (misses A' k n S) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := hs.size;omega)
  have hp : Physical A' := fun J hj => (ha J hj).1
  rw [misses_eq hp]
  exact every_price hs.size hs.range hs.upper ha hs hn hl hS hL hk (le_refl (k+1))
    (Build.subset hp) (Set.Subset.refl _)

theorem qubit_between (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : allowed perfect η) (hs : 0 ≤ S)
    (hlo : fixed perfect (UnitFault D ε) k S η ⊆ M)
    (hhi : M ⊆ costs perfect (UnitFault D ε) k S η) :
    Build.Product.costOrder (Arc.cost ε η) 363 1 M := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  apply Build.Product.costOrder.of_bounds (by norm_num)
  · intro c hc
    obtain ⟨H,U,p,r,h,he₁,ht,hh⟩ := hhi hc
    exact (U.exceptional hd he he' (hr.errors he₁) h ht).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))
  obtain ⟨n,_,hn,h⟩ := qubit_cost_upper hd he he' hr (le_refl 1) hs (le_refl 0) 1 k
  exact ⟨n,hlo (direct_subset physical_gates (hard_le h hr)),by simpa using hn⟩

end Loop.Campaign
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
