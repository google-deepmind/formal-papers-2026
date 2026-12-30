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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteBalance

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


/-- Experiment in the companion construction. -/
structure Experiment (D H : Type) [Fintype D] [DecidableEq D] where
  /-- `Experiment.loop` has type `Loop D H`. -/
  loop : Loop D H
  /-- `Experiment.core` has type `loop.Core`. -/
  core : loop.Core
  /-- `Experiment.measured` has type `loop.Measured`. -/
  measured : loop.Measured
  /-- `Experiment.root` has type `H`. -/
  root : H
  /-- `Experiment.fresh` has type `loop.fresh root = true`. -/
  fresh : loop.fresh root = true
  /-- `Experiment.initial` has type `loop.State root`. -/
  initial : loop.State root
  /-- `Experiment.positive` has type `initial.PosSemidef`. -/
  positive : initial.PosSemidef
  /-- `Experiment.unit` has type `initial.trace = 1`. -/
  unit : initial.trace = 1
  /-- `Experiment.halt` has type `Tendsto (done (loop.logbook root initial (choiOp 1))) atTop (𝓝
  1)`. -/
  halt : Tendsto (done (loop.logbook root initial (choiOp 1))) atTop (𝓝 1)

/-- `Campaign.raw` is given by
`⟨U.loop,U.legal.core,U.measured,U.root,U.fresh,U.initial,U.positive,U.unit,U.halt⟩`. -/
def Campaign.raw (U : Campaign D H cap S) : Experiment D H :=
  ⟨U.loop,U.legal.core,U.measured,U.root,U.fresh,U.initial,U.positive,U.unit,U.halt⟩

namespace Experiment
variable (U : Experiment D H)

/-- `book` is given by `U.loop.logbook U.root U.initial J`. -/
def book (J : Mat (D × D)) := U.loop.logbook U.root U.initial J

/-- `approval` is given by `(U.book J n true).1`. -/
def approval (J : Mat (D × D)) (n : ℕ) := (U.book J n true).1

/-- `rejection` is given by `(U.book J n false).1`. -/
def rejection (J : Mat (D × D)) (n : ℕ) := (U.book J n false).1

/-- `cost` is given by `(U.book (choiOp 1) n true).2`. -/
def cost (n : ℕ) := (U.book (choiOp 1) n true).2

/-- `Hard` is given by `∀ J, Channel J → done (U.book J) n = 1`. -/
def Hard (n : ℕ) := ∀ J, Channel J → done (U.book J) n = 1

/-- `Correct` is given by `Tendsto (U.approval (choiOp 1)) atTop (𝓝 p) ∧ ∀ J, A J → ∃ q, 1-η ≤ q ∧
Tendsto (U.rejection J) atTop (𝓝 q)`. -/
def Correct (A : Mat (D × D) → Prop) (p η : ℝ) :=
  Tendsto (U.approval (choiOp 1)) atTop (𝓝 p) ∧
    ∀ J, A J → ∃ q, 1-η ≤ q ∧ Tendsto (U.rejection J) atTop (𝓝 q)

/-- `Capped` is given by `U.loop.Cap U.root k S`. -/
def Capped (k : ℕ) (S : ℝ) := U.loop.Cap U.root k S

variable {U}

namespace Capped
variable (hc : U.Capped k S)
include hc

theorem nonneg : 0 ≤ S := (hc U.root .start U.fresh).nonneg

theorem route : U.loop.Route U.root k S := ⟨U.core,U.measured,hc⟩

theorem valid (hj : Channel J) : Coherent (U.book J) :=
  hc.route.coherent U.fresh U.positive U.unit hj

/-- `stream` has type `Stream D` in the companion construction. -/
def stream (hc : U.Capped k S) : Stream D where
  book := U.book
  valid _ hj := hc.valid hj
  halt := U.halt

theorem sequential : hc.stream.law.Sequential k S := by
  refine hc.stream.sequential (fun n => ?_) hc.nonneg
  exact ⟨_,inferInstance,inferInstance,U.initial,_,hc.route.reduced U.fresh true n,
    U.positive,U.unit,fun _ _ => rfl⟩

theorem truncates : hc.stream.law.Truncates k S := hc.sequential.truncates hc.nonneg

end Capped
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
