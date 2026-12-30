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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteException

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


theorem Live.back (ha : M.Live root h) (hs : M.Stretch h cuts) :
    ∃ j p, M.Live root j ∧ (M.fresh root = true →
      M.fresh j = true ∧ M.Stretch j p ∧ ∀ i ∈ cuts, i ∈ p) := by
  induction ha generalizing cuts with
  | start => exact ⟨root,cuts,.start,fun h => ⟨h,hs,fun _ hi => hi⟩⟩
  | @step h x y ha hx hg hy ih =>
    cases hf : M.fresh (M.step h x y) with
    | true => exact ⟨_,cuts,ha.step hx hg hy,fun _ => ⟨hf,hs,fun _ hi => hi⟩⟩
    | false =>
      obtain ⟨j,p,hl,hu⟩ := ih (.next hx hg hy hf hs)
      exact ⟨j,p,hl,fun h₀ => ⟨(hu h₀).1,(hu h₀).2.1,
        fun i hi => (hu h₀).2.2 i (List.mem_cons_of_mem _ hi)⟩⟩

/-- `Experiment.Width` is given by `∀ h, U.loop.Live U.root h → ∀ x, (U.loop.choice h).good x →
U.loop.go h x = true → U.loop.width h ≤ b`. -/
def Experiment.Width (U : Experiment D H) (b : ℕ) :=
  ∀ h, U.loop.Live U.root h → ∀ x, (U.loop.choice h).good x → U.loop.go h x = true →
    U.loop.width h ≤ b

theorem Experiment.Respects.width (h : U.Respects l) : U.Width l.width := by
  intro j hj x hx hg
  obtain ⟨j',p,hl,hu⟩ := hj.back (.last hx hg)
  exact (h _ hl (hu U.fresh).1 _ (hu U.fresh).2.1).2.1 _
    ((hu U.fresh).2.2 _ List.mem_cons_self)

/-- Fields of `Bound` for the companion construction: `core`, `measured`, `fee`. -/
structure Bound (M : Loop D H) (root : H) (k : ℕ) : Prop where
  /-- `Bound.core` has type `M.Core`. -/
  core : M.Core
  /-- `Bound.measured` has type `M.Measured`. -/
  measured : M.Measured
  /-- `Bound.fee` has type `∀ h, M.Live root h → ∀ x, (M.choice h).good x → M.go h x = true →
  M.fee h ≤ k`. -/
  fee : ∀ h, M.Live root h → ∀ x, (M.choice h).good x → M.go h x = true → M.fee h ≤ k

theorem Experiment.any (U : Experiment D H) : U.loop.Bound U.root (Fintype.card D) := by
  refine ⟨U.core,U.measured,fun h _ _ _ _ => ?_⟩
  rw [← level_fee]
  exact min_le_right _ _

theorem Experiment.Width.bound (h : U.Width b) : U.loop.Bound U.root (Build.capacity D b) := by
  refine ⟨U.core,U.measured,fun j hj x hx hg => ?_⟩
  have hh := h j hj x hx hg
  rw [← level_fee,Bits.levels,Build.capacity]
  omega

end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
