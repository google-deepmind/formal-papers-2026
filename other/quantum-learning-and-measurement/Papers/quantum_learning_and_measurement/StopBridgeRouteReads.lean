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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteRigid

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



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}

variable {v₀ : Y → Value D} {v₁ v₂ : Value D} {P₁ P₂ : Response D B}

variable {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Machine
open Sequential
variable {X₁ : Type} [Fintype X₁] {B₁ : Register} {C₁ : X₁ → Register}
  {V₁ : ∀ x : X₁, Matrix (C₁ x).X B₁.X ℂ}

variable {H₀ H₁ : Type} {r₁ : Meter} {slots₀ : H₀ → Meter} {g₁ : Gate D H₀ r₁ slots₀}
  {M₀ : Graph D} {h₀ : M₀.H} {V₀ : Value D}


variable {U : Deck D B} {U₁ : Deck D (D × E)} {U₂ : ∀ i, Deck D (L' i)}
  {v₃ : ∀ i, Response D (L' i)} {P₃ : Response D (D × E)}
variable {k t : ℕ} {l : Loop.Limit} {G₁ : X₁ → Graph D}

namespace Rigid


theorem Closed.close [Nonempty D] (hs : 0 ≤ S) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Closed cap S n (Engine.close D p) := by
  obtain ⟨i⟩ := ‹Nonempty D›
  let M := Graph.null D
  let g := stop i S p
  refine ⟨M,g,(fun h => nomatch h),Graph.null_good _,stop_good i hs hp,?_⟩
  intro m _ J _ b
  refine ((M.attach g).finish m none _ J b (fun _ => rfl)).trans ?_
  change (∑ _ : Unit, (push (Finite.basis (i,())) (project (1:Col Unit))).trace.re •
    (reward p b,(0:ℝ))) = (reward p b,0)
  simp [push_trace (columns_complete (basis_weight (i,()))),project]

theorem Open.read (hm : M'ᴴ * M' = 1) (hv : ∀ y, Closed cap S n (v₀ y)) :
    Open cap S fresh s n (Engine.read M' v₀) := by
  unfold Closed at hv
  choose N g hp₀ hN hg hh using hv
  refine ⟨readings M' N g,
    (fun y => (hp₀ y).attach (g:=g y) Gate.blank_pinned),⟨fun y => (hN y).attach (hg y),
        rows_complete hm,
    fun _ => blank_bound S s fresh⟩,?_⟩
  intro m hem P hp J hj b
  refine sum_congr rfl fun y _ => ?_
  let Q := push (rows M' y) P
  change ((N y).attach (g y)).eval m none Q J b = (push M' P y y).re • v₀ y J b
  have hq : Q.PosSemidef := push_psd _ hp
  refine (congrArg (fun X => ((N y).attach (g y)).eval m none X J b)
    (Graph.scalar_unit hq)).trans ?_
  refine (((N y).attach (g y)).eval_smul m none Q.trace.re (project (1:Col Unit)) J b).trans ?_
  exact congrArg₂ (· • ·) (congrArg Complex.re (trace_row M' P y)) (hh y m hem J hj b)

end Rigid
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
