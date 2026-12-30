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

public import Papers.quantum_learning_and_measurement.StopBridgeFixedLaboratory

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


theorem possible [Nonempty D] (hv : l.Valid) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hp : Performance D n l.lifetime (l.size D) (l.room D) ε c) :
    exp (-c) ∈ misses A' l n := by
  obtain ⟨P,hP,ht,hh⟩ := hp
  exact Rigid.physical hP hv (fun J hj => (ha J hj).1) ht
    (fun J hj => hh _ (ha J hj).1 (ha J hj).2)

theorem every (hv : l.Valid) (hs : Standard A' ε)
    (ha : ∀ J, A' J → ChannelFault D ε J) (hn : 0 < n) :
    Build.band (Build.scale D n (l.size D) (l.room D) ε) (misses A' l n) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := hs.size;omega)
  have hp : Physical A' := fun J hj => (ha J hj).1
  exact Build.sandwich (subset hp) (Risk.bound hs _ n (hv.nonneg D))
    (possible hv ha (every_budget hn hv.2.1 (hv.nonneg D) (l.room_le D)
      (l.capacity D) hs.range hs.upper))

theorem sufficient (hv : l.Valid) (hs : Standard A' ε)
    (ha : ∀ J, A' J → ChannelFault D ε J) (hr : allowed perfect η) :
    ∃ n : ℕ, 0 < n ∧
      n ≤ 1752195 * (Resources.cost (dim D) (l.room D) ε * log (1/η)) ∧ η ∈ misses A' l n := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := hs.size;omega)
  obtain ⟨n,hn,hc,P,hP,ht,hh⟩ := lifetime_upper hs.size hs.range hs.upper (hv.nonneg D)
    (l.room_le D) hv.2.1 (l.capacity D) hr.1 hr.half
  exact ⟨n,hn,hc,Rigid.physical hP hv (fun J hj => (ha J hj).1) ht
    (fun J hj => hh _ (ha J hj).1 (ha J hj).2)⟩

theorem mean_between (hv : l.Valid) (hs : Standard A' ε)
    (ha : ∀ J, A' J → ChannelFault D ε J) (hr : allowed perfect η)
    (hlo : fixed perfect A' l η ⊆ M) (hhi : M ⊆ costs perfect A' l η) :
    costBand (Resources.cost (dim D) (l.room D) ε * log (1/η)) M := by
  obtain ⟨n,_,hn,h⟩ := sufficient hv hs ha hr
  exact costBand.of_bounds ⟨n,hlo (fixed_of_misses h hr),hn⟩
    (fun _ hM => expected_lower hs (fun J hj => (ha J hj).1) hr (hhi hM))

end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
