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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteQubit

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

namespace Experiment
open Build
variable {U : Experiment D H} {perfect : Bool} {R₀ : ℝ≥0∞}

variable {l : Limit} {M : Set ℝ}

open Phase.Certification.Finite
open Engine.Machine


theorem two_sufficient (hv : l.Valid) (hd : Fintype.card D = 2) (he : 1 / 2 < ε)
    (he' : ε ≤ 1) (hr : allowed perfect η) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Arc.cost ε η ∧ η ∈ misses (UnitFault D ε) l n := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  rcases he'.eq_or_lt with rfl | he'
  · refine ⟨1,by decide,by rw [Arc.endpoint,Nat.cast_one],
      (Rigid.bell_plan (hv.nonneg D) 1).misses hv physical_gates (by simp [bell_target]) ?_⟩
    rintro J ⟨V,hv,rfl⟩
    rw [pow_one,zero_error hd hv.1 hv.2]
    exact hr.1.le
  obtain ⟨n,hn,hm,hf⟩ := uniform_qubit hd (by linarith : 0 < ε) he' hr.1
    (hr.half.trans_lt (by norm_num))
  refine ⟨n,hn,hm,(Rigid.bell_plan (hv.nonneg D) n).misses hv physical_gates
    (by simp [bell_target]) ?_⟩
  rintro J ⟨V,hv,rfl⟩
  exact hf V hv.1 hv.2

theorem qubit_between (hv : l.Valid) (hd : Fintype.card D = 2)
    (he : 1 / 2 < ε) (he' : ε ≤ 1) (hr : allowed perfect η)
    (hlo : fixed perfect (UnitFault D ε) l η ⊆ M)
    (hhi : M ⊆ costs perfect (UnitFault D ε) l η) :
    Build.Product.costOrder (Arc.cost ε η) 363 1 M := by
  obtain ⟨n,_,hn,h⟩ := two_sufficient hv hd he he' hr
  exact Build.Product.costOrder.of_bounds (by norm_num)
    (fun _ hc => two_lower hd he he' hr (hhi hc))
    ⟨n,hlo (fixed_of_misses h hr),by simpa using hn⟩

theorem qubit (hv : l.Valid) (hd : Fintype.card D = 2)
    (he : 1 / 2 < ε) (he' : ε ≤ 1) (hr : allowed perfect η) :
    Build.Product.costOrder (Arc.cost ε η) 363 1 (fixed perfect (UnitFault D ε) l η) ∧
    Build.Product.costOrder (Arc.cost ε η) 363 1 (costs perfect (UnitFault D ε) l η) :=
  ⟨qubit_between hv hd he he' hr (Set.Subset.refl _) fixed_subset,
    qubit_between hv hd he he' hr fixed_subset (Set.Subset.refl _)⟩

end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
