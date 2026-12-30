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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedSingle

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

open Engine Engine.Machine Loop Loop.Known Build Phase.Certification.Finite Transfer Board
namespace Price
variable {A B : Mat (D × D) → Prop} {P₀ C₀ : Mat (D × D) → ℝ}
  {l : Limit} {T : Mat D} {k b : ℕ} {perfect : Bool} {M : Set ℝ} {w₀ : Option ℕ}

open Experiment.Path (configured configured_size configured_room)


/-- `Optimal` in the companion construction. -/
def Optimal (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (η v a z : ℝ) :=
  Product.costOrder v a z (budgets T perfect A η (some 2)) ∧
  Product.costOrder v a z (budgets T perfect A η none) ∧
  Product.costOrder v a z (average T perfect A η (some 2)) ∧
  Product.costOrder v a z (average T perfect A η none)

theorem optimal {v a z : ℝ} (ht : Tᴴ * T = 1) (hp : Physical A) (ha : 0 < a)
    (h₁ : AnyLimit T perfect A η v a)
    (h₂ : ∃ n : ℕ, 0 < n ∧ n ≤ z * v ∧ (n : ℝ) ∈ budgets T perfect A η (some 2)) :
    Optimal T perfect A η v a z := by
  obtain ⟨n,_,hn,hm⟩ := h₂
  have H (M : Set ℝ) (hl : budgets T perfect A η (some 2) ⊆ M)
      (hu : M ⊆ average T perfect A η none) : Product.costOrder v a z M :=
    Product.costOrder.of_bounds ha
      (fun _ hx => h₁.lower ha (average_in ht hp (hu hx))) ⟨n,hl hm,hn⟩
  exact ⟨H _ (Set.Subset.refl _) ((budget_le ht).trans mean_le),
    H _ width_le (budget_le ht),H _ (budget_le ht) mean_le,
    H _ ((budget_le ht).trans mean_le) (Set.Subset.refl _)⟩

theorem channel_cost (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : allowed perfect η) :
    Optimal T perfect (noise T ε) η (dim D / ε * log (1/η)) (72*π) 1752195 :=
  optimal ht (all_channels ht ε).physical (by positivity)
    (fun _ _ _ h hp => noise_free ht hd he he' (hr.reliable hp) h)
    ((all_channels ht ε).one_qubit hd he he' (fun _ h => h) hr)

theorem unitary_cost (ht : Tᴴ * T = 1) (ho : ordinary D ε) (hr : allowed perfect η) :
    Optimal T perfect (gates T ε) η (dim D / ε * log (1/η)) (72*π) 1752195 :=
  optimal ht (all_unitaries ht ε).physical (by positivity)
    (fun _ _ _ h hp => gates_free ht ho (hr.reliable hp) h)
    ((all_unitaries ht ε).one_qubit ho.1 ho.2.1 ho.2.2.1 Build.unit_fault hr)

theorem special_cost (ht : Tᴴ * T = 1) (hd : Fintype.card D = 2)
    (he : 1 / 2 < ε) (he' : ε ≤ 1) (hr : allowed perfect η) :
    Optimal T perfect (gates T ε) η (Arc.cost ε η) 363 1 := by
  apply optimal ht (all_unitaries ht ε).physical (by norm_num)
    (fun _ _ _ h hp => special_free ht hd he he' (hr.errors hp) h)
  have hv : (configured 1 1 0).Valid := ⟨by decide,by decide,le_rfl⟩
  obtain ⟨n,hn,hm,h⟩ := two_sufficient ht hv hd he he' hr
  exact ⟨n,hn,by simpa using hm,budgets_of_literal (offer h hr)⟩

end Price
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
