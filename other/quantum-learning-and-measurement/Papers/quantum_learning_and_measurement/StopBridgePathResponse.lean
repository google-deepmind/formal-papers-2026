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

public import Papers.quantum_learning_and_measurement.StopBridgePathModel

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

namespace Path


theorem Implements.correct (h : Implements l n P₀ C₀) (ha : Physical A')
    (ht : P₀ (choiOp 1) = p) (hf : ∀ J, A' J → P₀ J ≤ η) :
    ∃ (H : Type) (U : Experiment D H), U.Literal l ∧ U.By n ∧ U.Correct A' p η ∧
      Tendsto U.cost atTop (𝓝 (C₀ (choiOp 1))) := by
  obtain ⟨H,U,hu,hn,he⟩ := h
  have h₀ := he _ (unitary_channel (1:Mat D) (by simp))
  have hc : U.cost n = C₀ (choiOp 1) := congrArg Prod.snd h₀
  refine ⟨H,U,hu,hn,⟨?_,?_⟩,hc ▸ hn.hard.cost⟩
  · refine tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun _ hm => ?_
    have hu := hn.hard.stable (unitary_channel (1:Mat D) (by simp)) hm
    exact ((congrArg Prod.fst (hu.2.1.trans h₀)).trans ht).symm
  intro J hj
  have hp : U.approval J n = P₀ J := congrArg Prod.fst (he J (ha J hj))
  have hs : U.approval J n + U.rejection J n = 1 := hn.hard J (ha J hj)
  refine ⟨U.rejection J n,by linarith only [hp,hs,hf J hj],?_⟩
  exact tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun _ hm =>
    (hn.hard.stable (ha J hj) hm).2.2.symm

theorem Implements.misses (h : Implements l n P₀ C₀) (ha : Physical A')
    (ht : P₀ (choiOp 1) = 1) (hf : ∀ J, A' J → P₀ J ≤ η) : η ∈ Path.misses A' l n := by
  obtain ⟨H,U,hu,hn,hh,_⟩ := h.correct ha ht hf
  exact ⟨H,U,hu,hn,hh⟩

theorem plan [Nonempty D] (hv : l.Valid) (h : Rigid.Plan (l.size D) (l.room D) n P₀) :
    ∃ C, Implements l n P₀ C := by
  obtain ⟨C,hc⟩ := h.execute
  exact ⟨C,of_closed hc hv⟩

theorem perform [Nonempty D] (hv : l.Valid) (ha : ∀ J, A' J → ChannelFault D ε J)
    (h : Finite.Laboratory D n l.lifetime (l.size D) (l.room D) P₀)
    (ht : P₀ (choiOp 1) = 1) (hf : ∀ J, ChannelFault D ε J → P₀ J ≤ η) :
    η ∈ misses A' l n := by
  obtain ⟨_,hc⟩ := plan hv (Rigid.compile h)
  exact hc.misses (fun J hj => (ha J hj).1) ht (fun J hj => hf _ (ha J hj))

end Path
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
