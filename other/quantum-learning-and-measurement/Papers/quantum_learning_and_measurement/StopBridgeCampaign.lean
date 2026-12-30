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

public import Papers.quantum_learning_and_measurement.StopBridgeLoopAdjacent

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

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Sequential
variable {a : ℝ}

variable {H : Type}

namespace Loop
variable {M : Loop D H} {h : H} {x : (M.choice h).X} {P : M.State h}


theorem Legal.coherent (l : Legal cap S M) (obs : Measured M) (hp : P.PosSemidef)
    (ht : P.trace = 1) (hj : Channel J) : Coherent (M.logbook h P J) where
  first b := ((l.reduced obs b 0 h).in_range hp (fun _ => hj)).1.1
  free := (l.reduced obs true 0 h).zero hp hj
  next n := by simpa only [ht,Complex.one_re] using l.adjacent obs n h P hp _ hj

/-- Campaign in the companion construction. -/
structure Campaign (D H : Type) [Fintype D] [DecidableEq D] (cap : ℕ) (S : ℝ) where
  /-- `Campaign.loop` has type `Loop D H`. -/
  loop : Loop D H
  /-- `Campaign.legal` has type `Legal cap S loop`. -/
  legal : Legal cap S loop
  /-- `Campaign.measured` has type `Measured loop`. -/
  measured : Measured loop
  /-- `Campaign.root` has type `H`. -/
  root : H
  /-- `Campaign.fresh` has type `loop.fresh root = true`. -/
  fresh : loop.fresh root = true
  /-- `Campaign.credit` has type `loop.credit root ≤ S`. -/
  credit : loop.credit root ≤ S
  /-- `Campaign.initial` has type `loop.State root`. -/
  initial : loop.State root
  /-- `Campaign.positive` has type `initial.PosSemidef`. -/
  positive : initial.PosSemidef
  /-- `Campaign.unit` has type `initial.trace = 1`. -/
  unit : initial.trace = 1
  /-- `Campaign.halt` has type `Tendsto (done (loop.logbook root initial (choiOp 1))) atTop (𝓝
  1)`. -/
  halt : Tendsto (done (loop.logbook root initial (choiOp 1))) atTop (𝓝 1)

namespace Campaign
variable (U : Campaign D H cap S)

/-- `stream` in the companion construction. -/
def stream : Stream D where
  book := U.loop.logbook U.root U.initial
  valid := fun _ hj => U.legal.coherent U.measured U.positive U.unit hj
  halt := U.halt

/-- `law` is given by `U.stream.law`. -/
def law := U.stream.law

include U in
theorem budget_nonneg : 0 ≤ S := (U.legal.credit U.root).trans U.credit

theorem sequential : U.law.Sequential cap S := by
  refine U.stream.sequential (fun n => ?_) U.budget_nonneg
  have h := (U.legal.reduced U.measured true n U.root).mono U.credit
  rw [U.fresh] at h
  exact ⟨_,inferInstance,inferInstance,U.initial,_,h,U.positive,U.unit,fun _ _ => rfl⟩

theorem truncates : U.law.Truncates cap S := U.sequential.truncates U.budget_nonneg

end Campaign
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
