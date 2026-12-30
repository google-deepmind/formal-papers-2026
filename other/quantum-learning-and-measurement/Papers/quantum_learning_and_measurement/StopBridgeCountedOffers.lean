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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedInclusions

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

theorem monotone (h : η ∈ misses T A l n) (he : η ≤ c) :
    c ∈ misses T A l n := by
  obtain ⟨W,hw,hn,ht,hh⟩ := h
  refine ⟨W,hw,hn,ht,fun J hj => ?_⟩
  obtain ⟨q,hq,ht⟩ := hh J hj
  exact ⟨q,(sub_le_sub_left he _).trans hq,ht⟩

theorem offer (hm : η ∈ misses T A l n) (hr : allowed perfect η) :
    (n:ℝ) ∈ fixed T perfect A l η := by
  obtain ⟨R,h,hn,he⟩ := hm
  refine ⟨R,n,1,h,hn,he,?_,le_rfl⟩
  unfold demand
  split
  · rfl
  exact sub_le_self _ hr.1.le

theorem width {R : Trial T} (h : R.Literal l) : limited R (some l.width) := by
  intro b hb
  cases hb
  have hh (j : R.board.History) (hj : R.board.loop.Hit R.root j) (p : List ℕ)
      (hp : R.board.loop.Walk j p) : ∀ i ∈ p, i ≤ l.width := by
    induction hj generalizing p with
    | start => exact (h R.root .start R.fresh p hp).2.1
    | @step j x y hj hg ih =>
      cases hf : R.board.loop.fresh (R.board.loop.step j x y) with
      | true => exact (h _ (.step hj hg) hf p hp).2.1
      | false =>
        exact fun i hi => ih _ (.next (y:=y) hg hf hp) i (List.mem_cons_of_mem _ hi)
  exact fun j hj x hg => hh j hj _ (.last (x:=x) hg) _ List.mem_cons_self

theorem budgets_of_literal : fixed T perfect A l η ⊆ budgets T perfect A η (some l.width) := by
  rintro c ⟨R,n,p,h,hn,he,hp,hc⟩
  exact ⟨R,n,p,width h,hn,he,hp,hc⟩

theorem costs_of_literal : costs T perfect A l η ⊆ average T perfect A η (some l.width) := by
  rintro c ⟨hc,R,p,h,he,hp,ht⟩
  exact ⟨hc,R,p,width h,he,hp,ht⟩

theorem errors_of_literal : misses T A l n ⊆ errors T A n (some l.width) := by
  rintro η ⟨R,h,hn,he⟩
  exact ⟨R,width h,hn,he⟩

end Price
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
