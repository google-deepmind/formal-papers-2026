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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineUnion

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
variable {M : Graph D} {g : Gate D M.H r₁ M.slots} {N : X₁ → Graph D}


/-- `entry` has type `Response D (D × (g.extra x).X)` in the companion construction. -/
def entry (M : Graph D) {r : Meter} (g : Gate D M.H r M.slots)
    (n : ℕ) (x : g.X) : Response D (D × (g.extra x).X) := fun P J b =>
  match n with
  | 0 => P.trace.re • ((if g.go x then 0 else reward (g.payment x) b), (0:ℝ))
  | n+1 => if g.go x then
      (∑ y, M.eval n (g.next x y) (push (g.decode x y) (send J P)) J b) +
        P.trace.re • tick 1
    else P.trace.re • (reward (g.payment x) b, (0:ℝ))

theorem eval_eq (M : Graph D) (n : ℕ) (h : M.H) (P : Mat (M.slots h).cell.X)
    (J : Mat (D × D)) (b : Bool) :
    M.eval n h P J b =
    ∑ x, M.entry (M.gate h) n x (push ((M.gate h).encode x) P) J b := by
  cases n
  · exact M.first h P J b
  · exact M.step _ h P J b

theorem attach_eq (M : Graph D) {r : Meter} (g : Gate D M.H r M.slots)
    (n : ℕ) (P : Mat r.cell.X) (J : Mat (D × D)) (b : Bool) :
    (M.attach g).eval n none P J b = ∑ x, M.entry g n x (push (g.encode x) P) J b := by
  cases n with
  | zero => exact (M.attach g).first none P J b
  | succ n =>
    refine ((M.attach g).step n none P J b).trans ?_
    refine sum_congr rfl fun x _ => ?_
    let Q := push (g.encode x) P
    change (M.attach g).future n none x Q J b = M.entry g (n+1) x Q J b
    simp only [future,entry]
    by_cases hx : g.go x = true
    · have hx' : ((M.attach g).gate none).go x = true := hx
      rw [ite_eq_left hx',ite_eq_left hx]
      exact congrArg (· + Q.trace.re • tick 1)
        (sum_congr rfl fun y _ => M.attach_eval g n (g.next x y)
          (push (g.decode x y) (send J Q)) J b)
    have hx' : ¬ ((M.attach g).gate none).go x = true := hx
    rw [ite_eq_right hx',ite_eq_right hx]
    rfl

end Graph
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
