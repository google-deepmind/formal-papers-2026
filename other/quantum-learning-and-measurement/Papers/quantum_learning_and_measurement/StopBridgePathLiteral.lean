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

public import Papers.quantum_learning_and_measurement.StopBridgePathSemantics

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

variable {l : Limit} {U : Experiment D H}


/-- Hit in the companion construction. -/
inductive Hit (M : Loop D H) (root : H) : H → Prop
  | start : Hit M root root
  | step {h : H} {x : (M.choice h).X} {y : (M.record h x).X}
      (hl : Hit M root h) (hg : M.go h x = true) : Hit M root (M.step h x y)

/-- Walk in the companion construction. -/
inductive Walk (M : Loop D H) : H → List ℕ → Prop
  | nil (h : H) : Walk M h []
  | last {h : H} {x : (M.choice h).X} (hg : M.go h x = true) : Walk M h [M.width h]
  | next {h : H} {x : (M.choice h).X} {y : (M.record h x).X} {cuts : List ℕ}
      (hg : M.go h x = true) (hc : M.fresh (M.step h x y) = false)
      (hs : Walk M (M.step h x y) cuts) : Walk M h (M.width h :: cuts)

/-- Fields of `Full` for the companion construction: `choice`, `record`. -/
structure Full (M : Loop D H) : Prop where
  /-- `Full.choice` has type `∀ h x, (M.choice h).good x`. -/
  choice : ∀ h x, (M.choice h).good x
  /-- `Full.record` has type `∀ h x y, (M.record h x).good y`. -/
  record : ∀ h x y, (M.record h x).good y

theorem Live.hit (h₀ : M.Live root h) : M.Hit root h := by
  induction h₀ with
  | start => exact .start
  | step _ _ hg _ ih => exact .step ih hg

theorem Hit.live (h₀ : M.Hit root h) (hf : M.Full) : M.Live root h := by
  induction h₀ with
  | start => exact .start
  | step _ hg ih => exact .step ih (hf.choice _ _) hg (hf.record _ _ _)

theorem Stretch.walk (h₀ : M.Stretch h cuts) : M.Walk h cuts := by
  induction h₀ with
  | nil => exact .nil _
  | last _ hg => exact .last hg
  | @next h x y cuts _ hg _ hc _ ih => exact .next (y:=y) hg hc ih

theorem Walk.stretch (h₀ : M.Walk h cuts) (hf : M.Full) : M.Stretch h cuts := by
  induction h₀ with
  | nil => exact .nil _
  | last hg => exact .last (hf.choice _ _) hg
  | @next h x y cuts hg hc _ ih => exact .next (hf.choice _ _) hg (hf.record h x y) hc ih

/-- `Experiment.Literal` is given by `∀ h, U.loop.Hit U.root h → U.loop.fresh h = true → ∀ cuts,
U.loop.Walk h cuts → l.Fits D cuts`. -/
def Experiment.Literal (U : Experiment D H) (l : Limit) :=
  ∀ h, U.loop.Hit U.root h → U.loop.fresh h = true →
    ∀ cuts, U.loop.Walk h cuts → l.Fits D cuts

theorem Experiment.Literal.respects (h : U.Literal l) : U.Respects l :=
  fun j hj hf p hp => h j hj.hit hf p hp.walk

theorem Experiment.Respects.literal (h : U.Respects l) (hf : U.loop.Full) : U.Literal l :=
  fun j hj he p hp => h j (hj.live hf) he p (hp.stretch hf)

end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
