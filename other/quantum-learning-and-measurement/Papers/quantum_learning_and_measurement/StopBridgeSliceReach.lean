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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceTrace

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

open Loop
namespace Slice

variable {H : Type} {M : Loop D H} {h : H} {x : (M.choice h).X}
  {P : M.State h} {Q : Mat (M.Output h x)} {b : Bool}
  {T : Mat D} {A : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}
  {U : Known.Test T H} {R : Board.Trial T} {w₀ : Option ℕ}

/-- `Branching` is given by `(∀ h, Finite (M.choice h).X) ∧ (∀ h x, Finite (M.record h x).X)`. -/
def Branching (M : Loop D H) :=
  (∀ h, Finite (M.choice h).X) ∧ (∀ h x, Finite (M.record h x).X)

theorem first {j : H} (he : M.Hit h j) :
    j = h ∨ ∃ (x : (M.choice h).X) (_ : M.go h x = true) (y : (M.record h x).X),
      M.Hit (M.step h x y) j := by
  induction he with
  | start => exact .inl rfl
  | @step k x y _ hg ih =>
    right
    rcases ih with rfl | ⟨u,hu,v,hv⟩
    · exact ⟨x,hg,y,.start⟩
    exact ⟨u,hu,v,.step hv hg⟩

theorem reachable (hb : Branching M) (he : M.Ends h n) : {j | M.Hit h j}.Finite := by
  let _ : ∀ h, Finite (M.choice h).X := hb.1
  let _ : ∀ h x, Finite (M.record h x).X := hb.2
  induction n generalizing h with
  | zero =>
    refine (Set.finite_singleton h).subset fun j hj => ?_
    rcases first (show M.Hit h j from hj) with rfl | ⟨x,hg,_⟩
    · exact Set.mem_singleton _
    exact (Nat.not_succ_le_zero 0 (he 1 (.one hg))).elim
  | succ n ih =>
    let Next := {x : (M.choice h).X // M.go h x = true}
    let S : ∀ x : Next, (M.record h x.val).X → Set H :=
      fun x y => {j | M.Hit (M.step h x.val y) j}
    have hs (x : Next) (y : (M.record h x.val).X) : (S x y).Finite :=
      ih fun _ r => Nat.le_of_succ_le_succ (he _ (.next x.property y r))
    refine ((Set.finite_iUnion fun x => Set.finite_iUnion (hs x)).insert h).subset
      fun j hj => ?_
    rcases first (show M.Hit h j from hj) with rfl | ⟨x,hg,y,hj⟩
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion_of_mem (⟨x,hg⟩:Next)
      (Set.mem_iUnion_of_mem y hj))

theorem Program.branching (W : Program M b) : Branching W.board.loop :=
  ⟨fun a => W.input_finite a.1,fun a u => W.output_finite a.1 u.1⟩

theorem Program.reachable (W : Program M b) (a : W.board.History) :
    {j | W.board.loop.Hit a j}.Finite := Slice.reachable W.branching (W.ends a)

end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
