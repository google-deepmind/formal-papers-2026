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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownBudget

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


theorem unitary_inclusions [Nonempty D] (ht : Tᴴ * T = 1) (ε : ℝ) (n b : ℕ) :
    errors T (gates T ε) n (some b) ⊆ errors T (gates T ε) n none ∧
    errors T (gates T ε) n none ⊆ risk T (gates T ε) n := by
  rw [(gates_pair ht ε).errors_eq,(gates_pair ht ε).errors_eq,gates_risk ht]
  exact ⟨Experiment.Path.errors_all,(Experiment.Path.all_risk physical_gates).trans
    Product.unitary_subset⟩

theorem sharp_between (ht : Tᴴ * T = 1) (hd : Fintype.card D = 2) (he : 1 / 2 < ε)
    (he' : ε < 1) (n : ℕ) (hb : 0 < b)
    (hl : errors T (gates T ε) n (some b) ⊆ M) (hu : M ⊆ risk T (gates T ε) n) :
    Sharp n ε M := by
  rw [(gates_pair ht ε).errors_eq] at hl
  rw [gates_risk ht] at hu
  exact Experiment.Path.exceptional_scale hd he he' n hb hl hu

theorem sharp_all (ht : Tᴴ * T = 1) (hd : Fintype.card D = 2) (he : 1 / 2 < ε)
    (he' : ε < 1) (n : ℕ) (hb : 0 < b) :
    Sharp n ε (errors T (gates T ε) n (some b)) ∧
    Sharp n ε (errors T (gates T ε) n none) ∧ Sharp n ε (risk T (gates T ε) n) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨h₁,h₂⟩ := unitary_inclusions ht ε n b
  exact ⟨sharp_between ht hd he he' n hb (Set.Subset.refl _) (h₁.trans h₂),
    sharp_between ht hd he he' n hb h₁ h₂,
    sharp_between ht hd he he' n hb (h₁.trans h₂) (Set.Subset.refl _)⟩

/-- `Exact` is given by `0 ∈ M ∧ sInf M = 0`. -/
def Exact (M : Set ℝ) := 0 ∈ M ∧ sInf M = 0

theorem exact_between (ht : Tᴴ * T = 1) (hd : Fintype.card D = 2) (hn : 0 < n)
    (hb : 0 < b) (hl : errors T (gates T 1) n (some b) ⊆ M)
    (hu : M ⊆ risk T (gates T 1) n) : Exact M := by
  rw [(gates_pair ht 1).errors_eq] at hl
  rw [gates_risk ht] at hu
  exact Experiment.Path.exceptional_endpoint hd hn hb hl hu

theorem exact_all (ht : Tᴴ * T = 1) (hd : Fintype.card D = 2) (hn : 0 < n) (hb : 0 < b) :
    Exact (errors T (gates T 1) n (some b)) ∧
    Exact (errors T (gates T 1) n none) ∧ Exact (risk T (gates T 1) n) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨h₁,h₂⟩ := unitary_inclusions ht 1 n b
  exact ⟨exact_between ht hd hn hb (Set.Subset.refl _) (h₁.trans h₂),
    exact_between ht hd hn hb h₁ h₂,exact_between ht hd hn hb (h₁.trans h₂) (Set.Subset.refl _)⟩

end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
