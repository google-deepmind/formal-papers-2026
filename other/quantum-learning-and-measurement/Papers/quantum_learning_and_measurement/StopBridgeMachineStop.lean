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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineScale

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


/-- `blank` is given by `⟨register Unit,true,S⟩`. -/
def blank (S : ℝ) : Meter := ⟨register Unit,true,S⟩

/-- `Ticket` is given by `∃ (M : Graph D) (g : Gate D M.H (blank S) M.slots), M.Good cap S ∧
g.Good cap S ∧ ∀ m, n ≤ m → ∀ J, Channel J → ∀ b, (M.attach g).eval m none (project (1:Col Unit))
J b = v J b`. -/
def Ticket (cap : ℕ) (S : ℝ) (n : ℕ) (v : Value D) :=
  ∃ (M : Graph D) (g : Gate D M.H (blank S) M.slots), M.Good cap S ∧ g.Good cap S ∧
    ∀ m, n ≤ m → ∀ J, Channel J → ∀ b,
      (M.attach g).eval m none (project (1:Col Unit)) J b = v J b

theorem Ticket.same (hv : Ticket cap S n v₁) (he : ∀ J, Channel J → ∀ b, v₁ J b = v₂ J b) :
    Ticket cap S n v₂ := by
  obtain ⟨M,g,hM,hg,hh⟩ := hv
  exact ⟨M,g,hM,hg,fun m hm J hj b => (hh m hm J hj b).trans (he J hj b)⟩

/-- `stop` in the companion construction. -/
def stop (i : D) (S p : ℝ) : Gate D (Graph.null D).H (blank S) (Graph.null D).slots where
  X := Unit
  labels := inferInstance
  extra _ := register Unit
  encode _ := Finite.basis (i,())
  go _ := false
  payment _ := p
  Y _ := Empty
  outcomes _ := inferInstance
  next _ y := nomatch y
  decode _ y := nomatch y

theorem stop_good (i : D) (hs : 0 ≤ S) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (stop i S p).Good cap S where
  credit := hs
  encode := by
    change (∑ _ : Unit, (Finite.basis (i,()))ᴴ * Finite.basis (i,())) = 1
    simpa using columns_complete (basis_weight (i,()))
  payment _ _ := hp
  ready _ h := Bool.false_ne_true h |>.elim
  allowed _ h := Bool.false_ne_true h |>.elim
  decode _ h := Bool.false_ne_true h |>.elim
  update _ h := Bool.false_ne_true h |>.elim

theorem Ticket.close [Nonempty D] (hs : 0 ≤ S) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Ticket cap S n (Engine.close D p) := by
  obtain ⟨i⟩ := ‹Nonempty D›
  let M := Graph.null D
  let g := stop i S p
  refine ⟨M,g,Graph.null_good _,stop_good i hs hp,?_⟩
  intro m _ J _ b
  refine ((M.attach g).finish m none _ J b (fun _ => rfl)).trans ?_
  change (∑ _ : Unit, (push (Finite.basis (i,())) (project (1:Col Unit))).trace.re •
    (reward p b,(0:ℝ))) = (reward p b,0)
  simp [push_trace (columns_complete (basis_weight (i,()))),project]

end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
