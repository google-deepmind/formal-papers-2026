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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedQubit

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

theorem two_sufficient (ht : Tᴴ * T = 1) (hv : l.Valid) (hd : Fintype.card D = 2)
    (he : 1 / 2 < ε) (he' : ε ≤ 1) (hr : allowed perfect η) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Arc.cost ε η ∧ η ∈ misses T (gates T ε) l n := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  rcases he'.eq_or_lt with rfl | he'
  · exact ⟨1,by decide,by rw [Arc.endpoint,Nat.cast_one],
      monotone (endpoint ht hv hd (le_refl 1)).1 hr.1.le⟩
  obtain ⟨n,hn,hm,hf⟩ := uniform_qubit hd (by linarith : 0 < ε) he' hr.1
    (hr.half.trans_lt (by norm_num))
  refine ⟨n,hn,hm,(all_unitaries ht ε).realize hv (Rigid.bell_plan (hv.nonneg D) n)
    (by simp [bell_target]) ?_⟩
  rintro J ⟨V,hv,rfl⟩
  exact hf V hv.1 hv.2

theorem qubit_between (ht : Tᴴ * T = 1) (hv : l.Valid) (hd : Fintype.card D = 2)
    (he : 1 / 2 < ε) (he' : ε ≤ 1) (hr : allowed perfect η)
    (hlo : fixed T perfect (gates T ε) l η ⊆ M)
    (hhi : M ⊆ costs T perfect (gates T ε) l η) :
    Product.costOrder (Arc.cost ε η) 363 1 M := by
  obtain ⟨n,_,hn,h⟩ := two_sufficient ht hv hd he he' hr
  exact Product.costOrder.of_bounds (by norm_num)
    (fun _ hc => Experiment.two_lower hd he he' hr ((all_unitaries ht ε).cost (hhi hc)))
    ⟨n,hlo (offer h hr),by simpa using hn⟩

theorem special (ht : Tᴴ * T = 1) (hv : l.Valid) (hd : Fintype.card D = 2)
    (he : 1 / 2 < ε) (he' : ε ≤ 1) (hr : allowed perfect η) :
    Product.costOrder (Arc.cost ε η) 363 1 (fixed T perfect (gates T ε) l η) ∧
    Product.costOrder (Arc.cost ε η) 363 1 (costs T perfect (gates T ε) l η) :=
  ⟨qubit_between ht hv hd he he' hr (Set.Subset.refl _) (hard_le ht),
    qubit_between ht hv hd he he' hr (hard_le ht) (Set.Subset.refl _)⟩

end Price
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
