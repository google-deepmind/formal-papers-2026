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

public import Papers.quantum_learning_and_measurement.StopBridgeFixedTree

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


theorem Fixed.response (ht : Fixed D cap fresh s F) (hn : ∀ y, F.length y ≤ n)
    (hv : ∀ y, Closed cap S (n - F.length y) (v₀ y)) :
    Open cap S fresh s n (follow F v₀) := by
  induction ht generalizing n with
  | read hs hm =>
    rw [follow_read]
    exact Open.read hm hv
  | @branch B I _ _ _ L Y _ _ _ V G _ _ hs hV _ ih =>
    rw [follow_branch]
    exact Open.branch hV fun i => ih i (fun y => hn ⟨i,y⟩) (fun y => hv ⟨i,y⟩)
  | @call B E Y _ _ _ _ _ W G f s hy hc hk hp hw hg ih =>
    rcases isEmpty_or_nonempty B with hb|hb
    · rw [follow_empty hb (Tree.call hy hc hk hw hg.tree)]
      exact Open.vacant hb
    cases n with
    | zero =>
      obtain ⟨y⟩ := hy
      exact False.elim (Nat.not_succ_le_zero _ (hn y))
    | succ n =>
      have hh := ih (n:=n) (v₀:=v₀) (fun y => Nat.le_of_succ_le_succ (hn y))
        (fun y => by rw [← Nat.succ_sub_succ_eq_sub];exact hv y)
      exact Open.congr (Open.call hb (nonempty hb hw) hc hk hg.tree.nonneg hw hp hh)
        (fun P _ hj b => (follow_query W hw hg.tree.valid v₀ P hj b).symm)

theorem Protocol.run (h : Protocol D cap S L) (hn : ∀ y, L.length y ≤ n)
    (hv : ∀ y, Closed cap S (n - L.length y) (v₀ y)) :
    Closed cap S n (play L v₀) := by
  induction h generalizing n with
  | start hf ha => exact Open.beginBlock hf.tree.nonneg ha (hf.response hn hv)
  | @join Y _ Z _ L G h hg ih ig =>
    have hh := Run.length_first (fun y => (hg y).adaptive.valid) hn
    have hl (y : Y) (z : Z y) : (G y).length z ≤ n - L.length y := by
      have hu : L.length y + (G y).length z ≤ n := hn ⟨y,z⟩
      omega
    have hc (y : Y) : Closed cap S (n-L.length y)
        (play (G y) (fun z => v₀ ⟨y,z⟩)) := by
      apply ig y (hl y)
      intro z
      rw [Nat.sub_sub]
      exact hv ⟨y,z⟩
    exact (ih hh hc).same fun _ hj b => (chain (fun y => (hg y).adaptive.valid) v₀ hj b).symm

theorem Protocol.execute [Nonempty D] (h : Protocol D cap S L) (hn : ∀ y, L.length y ≤ n)
    (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) (he : ∀ J, Channel J → accept (L.output J) T = P₀ J) :
    Closed cap S n (System.target P₀ (costOn L)) := by
  have hv : Closed cap S n (settle L T) :=
    h.run hn (fun y => Closed.close h.adaptive.nonneg (ht y))
  refine hv.same ?_
  intro J hj b
  cases b
  · rw [settle_no h.adaptive.valid T hj,he J hj]
    rfl
  rw [settle_yes,he J hj]
  rfl

end Rigid
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
