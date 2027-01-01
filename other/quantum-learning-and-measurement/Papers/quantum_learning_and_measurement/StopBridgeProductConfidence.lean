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

public import Papers.quantum_learning_and_measurement.StopBridgeProductCost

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


/-- `costOrder` is given by `M.Nonempty ∧ v ≤ a * sInf M ∧ sInf M ≤ b * v`. -/
def costOrder (v a b : ℝ) (M : Set ℝ) :=
  M.Nonempty ∧ v ≤ a * sInf M ∧ sInf M ≤ b * v

theorem costOrder.of_bounds (ha : 0 < p) (hl : ∀ c ∈ M, d ≤ p * c)
    (hu : ∃ c ∈ M, c ≤ s * d) : costOrder d p s M := by
  obtain ⟨c,hc,h⟩ := hu
  have hh : ∀ x ∈ M, d/p ≤ x := fun x hx => (div_le_iff₀' ha).mpr (hl x hx)
  exact ⟨⟨c,hc⟩,(div_le_iff₀' ha).mp (le_csInf ⟨c,hc⟩ hh),
    (csInf_le ⟨_,fun _ => hh _⟩ hc).trans h⟩

theorem cost_between (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hr : allowed perfect η) (h₁ : registers perfect A' η 2 1 ⊆ M)
    (h₂ : M ⊆ budgets perfect A' η) :
    costOrder (dim D / ε * log (1/η)) (192*π) 1752195 M := by
  obtain ⟨c,hc,h⟩ := budget_upper hs.size hs.range hs.upper ha hr
  exact costOrder.of_bounds (by positivity) (fun _ hx => budget_lower hs hr (h₂ hx))
    ⟨c,h₁ hc,h⟩

theorem cost_both (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hr : allowed perfect η) :
    costOrder (dim D / ε * log (1/η)) (192*π) 1752195 (registers perfect A' η 2 1) ∧
    costOrder (dim D / ε * log (1/η)) (192*π) 1752195 (budgets perfect A' η) := by
  have hd := hs.size
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hh := include_registers (perfect:=perfect) (η:=η) (b:=2) (k:=1)
    (show Physical A' from fun J hj => (ha J hj).1)
  exact ⟨cost_between hs ha hr (Set.Subset.refl _) hh,
    cost_between hs ha hr hh (Set.Subset.refl _)⟩

theorem qubit_between (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : allowed perfect η) (h₁ : registers perfect (UnitFault D ε) η b k ⊆ M)
    (h₂ : M ⊆ budgets perfect (UnitFault D ε) η) :
    costOrder (Arc.cost ε η) 961 1 M := by
  apply costOrder.of_bounds (by norm_num)
  · intro c hc
    obtain ⟨n,H,hH,hp,h,hn⟩ := h₂ hc
    have hv : confidence H ε η := fun V hV => h _ ⟨V,hV,rfl⟩
    exact (Arc.special hH hv (hr.errors hp) hd.ge he he').trans
      (mul_le_mul_of_nonneg_left hn (by norm_num))
  obtain ⟨n,_,hn,h⟩ := qubit_cost_upper hd he he' hr Nat.one_pos (le_refl (0:ℝ))
    (le_refl (0:ℝ)) b k
  exact ⟨n,h₁ ⟨1,0,0,hard_le h hr⟩,by rwa [one_mul]⟩

theorem qubit_both (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : allowed perfect η) :
    costOrder (Arc.cost ε η) 961 1 (registers perfect (UnitFault D ε) η 1 0) ∧
    costOrder (Arc.cost ε η) 961 1 (budgets perfect (UnitFault D ε) η) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hh := include_registers (perfect:=perfect) (η:=η) (b:=1) (k:=0)
    (physical_gates (D:=D) (ε:=ε))
  exact ⟨qubit_between hd he he' hr (Set.Subset.refl _) hh,
    qubit_between hd he he' hr hh (Set.Subset.refl _)⟩

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
