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

public import Papers.quantum_learning_and_measurement.StopBridgePathLiteral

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

variable {j : Fin (n + 1)}


/-- `Gate.cut` in the companion construction. -/
def Gate.cut (g : Gate D H₀ r₁ slots₀) (n : ℕ) : Gate D H₀ r₁ slots₀ :=
  { g with
    go := fun x => if n = 0 then false else g.go x
    payment := fun x => if n = 0 ∧ g.go x = true then 0 else g.payment x }

theorem Gate.cut_go {x : g₁.X} (h : (g₁.cut n).go x = true) : n ≠ 0 ∧ g₁.go x = true := by
  change (if n = 0 then false else g₁.go x) = true at h
  split at h <;> simp_all

theorem Gate.Good.cut (h : g₁.Good k S) (n : ℕ) : (g₁.cut n).Good k S where
  credit := h.credit
  encode := h.encode
  payment x hx := by
    change (if n = 0 then false else g₁.go x) = false at hx
    change (if n = 0 ∧ g₁.go x = true then 0 else g₁.payment x) ∈ _
    split
    · exact Set.left_mem_Icc.mpr zero_le_one
    rename_i hn
    exact h.payment _ (by cases hg : g₁.go x <;> simp_all)
  ready x hx := h.ready _ (Gate.cut_go hx).2
  allowed x hx := h.allowed _ (Gate.cut_go hx).2
  decode x hx := h.decode _ (Gate.cut_go hx).2
  update x hx := h.update _ (Gate.cut_go hx).2

/-- `prior` has type `Fin (n+1)` in the companion construction. -/
def prior (j : Fin (n + 1)) : Fin (n+1) := ⟨j.val-1,by omega⟩

namespace Graph

/-- `timer` in the companion construction. -/
def timer (M : Graph D) (n : ℕ) : Graph D where
  H := Fin (n+1) × M.H
  finite := inferInstance
  slots z := M.slots z.2
  gate z := Gate.map (slots:=fun z => M.slots z.2) (Prod.mk (prior z.1))
    ((M.gate z.2).cut z.1.val)

theorem Good.timer (h : M₀.Good k S) (n : ℕ) : (M₀.timer n).Good k S := by
  rintro ⟨i,u⟩
  exact Gate.map_good (slots:=fun z => M₀.slots z.2) (g:=(M₀.gate u).cut i.val)
    (Prod.mk (prior i)) ((h u).cut i.val)

theorem Pinned.timer (h : M₀.Pinned k) (n : ℕ) : (M₀.timer n).Pinned k := by
  rintro ⟨i,u⟩ x hx
  exact h u x (Gate.cut_go (g₁:=M₀.gate u) (n:=i.val) hx).2

theorem full (M : Graph D) : M.process.Full where
  choice _ _ := trivial
  record _ _ _ := trivial

end Graph
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
