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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineLedger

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


namespace Graph

theorem next (G : Reply D (D × E) n)
    (P : Mat (D × E)) (J : Mat (D × D)) :
    Reply.next (1:Mat (D × E)) G P (fun _ => J) =
      G (send J P) (fun _ => J) + P.trace.re • tick 1 := by
  change G (send J (push (1:Mat (D × E)) P)) (fun _ => J) + _ = _
  rw [show push (1:Mat (D × E)) P = P by simp [push],tick,Nat.cast_one]

theorem action (M : Graph D) (n : ℕ) (h : M.H) (x : (M.gate h).X)
    (P : Mat (D × ((M.gate h).extra x).X)) (J : Mat (D × D)) (b : Bool) :
    M.process.action b (n+1) h x P (fun _ => J) = M.future n h x P J b := by
  change (if (M.gate h).go x then Reply.next (1 : Mat (D × ((M.gate h).extra x).X))
    (M.process.observe (M.process.truncated b n) h x)
    else Reply.finish (reward ((M.gate h).payment x) b)) P (fun _ => J) = _
  rw [future]
  split
  · exact (next (E:=((M.gate h).extra x).X)
      (M.process.observe (M.process.truncated b n) h x) P J).trans
      (congrArg (· + P.trace.re • tick 1) (observe M n h x (send J P) J b))
  rfl

theorem step (M : Graph D) (n : ℕ) (h : M.H) (P : Mat (M.slots h).cell.X)
    (J : Mat (D × D)) (b : Bool) :
    M.eval (n+1) h P J b = ∑ x, M.future n h x (push ((M.gate h).encode x) P) J b := by
  rw [start]
  exact sum_congr rfl fun _ _ => action _ _ _ _ _ _ _

theorem finish (M : Graph D) (n : ℕ) (h : M.H) (P : Mat (M.slots h).cell.X)
    (J : Mat (D × D)) (b : Bool) (hf : ∀ x, (M.gate h).go x = false) :
    M.eval n h P J b = ∑ x, (push ((M.gate h).encode x) P).trace.re •
      (reward ((M.gate h).payment x) b,(0:ℝ)) := by
  cases n with
  | zero => rw [first];simp only [initial,hf,Bool.false_eq_true,↓reduceIte]
  | succ n => rw [step];simp only [future,hf,Bool.false_eq_true,↓reduceIte]

end Graph

/-- `Gate.map` in the companion construction. -/
def Gate.map {slots : H₁ → Meter} (f : H₀ → H₁)
    (g : Gate D H₀ r₁ (fun h => slots (f h))) : Gate D H₁ r₁ slots where
  X := g.X
  labels := g.labels
  extra := g.extra
  encode := g.encode
  go := g.go
  payment := g.payment
  Y := g.Y
  outcomes := g.outcomes
  next x y := f (g.next x y)
  decode := g.decode

theorem Gate.map_good {slots : H₁ → Meter} (f : H₀ → H₁)
    {g : Gate D H₀ r₁ (fun h => slots (f h))} (hg : g.Good cap S) :
    (g.map f).Good cap S :=
  ⟨hg.credit,hg.encode,hg.payment,hg.ready,hg.allowed,hg.decode,hg.update⟩

end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
