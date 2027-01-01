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

public import Papers.quantum_learning_and_measurement.StopBridgeEngineSystem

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



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}

variable {v₀ : Y → Value D} {v₁ v₂ : Value D} {P₁ P₂ : Response D B}


namespace System
variable (A₀ : System D cap S)

theorem run (h : Adaptive D cap S L) (hn : ∀ y, L.length y ≤ n)
    (hv : ∀ y, A₀.complete (n - L.length y) (v₀ y)) :
    A₀.complete n (play L v₀) := by
  induction h generalizing n with
  | start hf ha => exact A₀.beginBlock hf.nonneg ha (A₀.tree hf hn hv)
  | @join Y _ Z _ L G h hg ih ig =>
    have hh := Run.length_first (fun y => (hg y).valid) hn
    have hl (y : Y) (z : Z y) : (G y).length z ≤ n - L.length y := by
      have hu : L.length y + (G y).length z ≤ n := hn ⟨y,z⟩
      omega
    have hc (y : Y) : A₀.complete (n-L.length y)
        (play (G y) (fun z => v₀ ⟨y,z⟩)) := by
      apply ig y (hl y)
      intro z
      rw [Nat.sub_sub]
      exact hv ⟨y,z⟩
    exact A₀.same (ih hh hc) fun _ hj b => (chain (fun y => (hg y).valid) v₀ hj b).symm

theorem adaptive (h : Adaptive D cap S L) (hn : ∀ y, L.length y ≤ n)
    (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) : A₀.complete n (settle L T) :=
  A₀.run h hn (fun y => A₀.close h.nonneg (ht y))

/-- `target` is given by `fun J b => (Sequential.reward (P J) b,C J)`. -/
def target (P C : Mat (D × D) → ℝ) : Value D :=
  fun J b => (Sequential.reward (P J) b,C J)

theorem realized {P C : Mat (D × D) → ℝ} (h : Realized cap S n P C) :
    A₀.complete n (target P C) := by
  obtain ⟨Y,_,U,T,hU,ht,hn,hf⟩ := h
  refine A₀.same (A₀.adaptive hU hn ht) ?_
  intro J hj b
  obtain ⟨h₁,h₂⟩ := hf J hj
  cases b
  · rw [settle_no hU.valid T hj,h₁,h₂]
    rfl
  rw [settle_yes,h₁,h₂]
  rfl

end System
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
