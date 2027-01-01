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

public import Papers.quantum_learning_and_measurement.StopBridgeEngineGates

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


/-- The sets of values and responses obey the rules for forming and closing blocks. -/
structure System (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) (S : ℝ) where
  /-- Values attainable with the specified number of calls. -/
  completeSet : ℕ → Set (Value D)
  /-- Responses supported by the current block and the remaining budget. -/
  openBlocks : ∀ {B : Type} [Fintype B] [DecidableEq B],
    Bool → ℝ → ℕ → Set (Response D B)
  close {n : ℕ} {p : ℝ} : 0 ≤ S → p ∈ Set.Icc (0:ℝ) 1 → Engine.close D p ∈ completeSet n
  same {n : ℕ} {v u : Value D} : v ∈ completeSet n → (∀ J, Channel J → ∀ b, v J b = u J b) →
    u ∈ completeSet n
  congr {B : Type} [Fintype B] [DecidableEq B] {f : Bool} {s : ℝ} {n : ℕ}
    {v u : Response D B} : v ∈ openBlocks f s n →
    (∀ P J, Channel J → ∀ b, v P J b = u P J b) → u ∈ openBlocks f s n
  beginBlock {B : Type} [Fintype B] [DecidableEq B] {n : ℕ}
    {v : Response D B} {a : Col B} : 0 ≤ S → weight a = 1 →
    v ∈ openBlocks true S n → v (project a) ∈ completeSet n
  vacant {B : Type} [Fintype B] [DecidableEq B] {f : Bool} {s : ℝ} {n : ℕ} :
    0 ≤ s → IsEmpty B → (0 : Response D B) ∈ openBlocks f s n
  read {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y] {f : Bool} {s : ℝ}
    {n : ℕ} {M : Matrix Y B ℂ} {v : Y → Value D} : 0 ≤ s → Mᴴ * M = 1 →
    (∀ y, v y ∈ completeSet n) → Engine.read M v ∈ openBlocks f s n
  branch {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] {L : I → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {f : Bool} {s : ℝ}
    {n : ℕ} {V : ∀ i, Matrix (L i) B ℂ} {v : ∀ i, Response D (L i)} : 0 ≤ s → Complete V →
    (∀ i, v i ∈ openBlocks f s n) → Engine.branch V v ∈ openBlocks f s n
  call {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {f : Bool} {s : ℝ} {n : ℕ} {W : Matrix (D × E) B ℂ} {v : Response D (D × E)} :
    Nonempty B → Nonempty (D × E) → (f = true ∨ 2 ≤ Fintype.card B) →
    edge B D f ≤ cap → 0 ≤ s - edge B D f → Wᴴ * W = 1 →
    v ∈ openBlocks false (s - edge B D f) n → Engine.query W v ∈ openBlocks f s (n+1)

namespace System
variable (A₀ : System D cap S)

/-- Membership in the set of attainable values. -/
def complete (n : ℕ) (v : Value D) : Prop := v ∈ A₀.completeSet n

/-- Membership in the set of responses supported by an open block. -/
def openBlock {B : Type} [Fintype B] [DecidableEq B]
    (f : Bool) (s : ℝ) (n : ℕ) (v : Response D B) : Prop := v ∈ A₀.openBlocks f s n

theorem tree (ht : Tree D cap fresh s F) (hn : ∀ y, F.length y ≤ n)
    (hv : ∀ y, A₀.complete (n - F.length y) (v₀ y)) :
    A₀.openBlock fresh s n (follow F v₀) := by
  induction ht generalizing n with
  | read hs hm =>
    rw [follow_read]
    exact A₀.read hs hm hv
  | @branch B I _ _ _ L Y _ _ _ V G _ _ hs hV _ ih =>
    rw [follow_branch]
    exact A₀.branch hs hV fun i => ih i (fun y => hn ⟨i,y⟩) (fun y => hv ⟨i,y⟩)
  | @call B E Y _ _ _ _ _ W G f s hy hc hk hw hg ih =>
    rcases isEmpty_or_nonempty B with hb|hb
    · have h := Tree.call hy hc hk hw hg
      rw [follow_empty hb h]
      exact A₀.vacant h.nonneg hb
    cases n with
    | zero =>
      obtain ⟨y⟩ := hy
      exact False.elim (Nat.not_succ_le_zero _ (hn y))
    | succ n =>
      have hh := ih (n:=n) (v₀:=v₀) (fun y => Nat.le_of_succ_le_succ (hn y))
        (fun y => by rw [← Nat.succ_sub_succ_eq_sub];exact hv y)
      exact A₀.congr (A₀.call hb (nonempty hb hw) hc hk hg.nonneg hw hh)
        (fun P _ hj b => (follow_query W hw hg.valid v₀ P hj b).symm)

end System
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
