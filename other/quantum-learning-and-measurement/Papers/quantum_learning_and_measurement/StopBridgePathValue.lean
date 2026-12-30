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

public import Papers.quantum_learning_and_measurement.StopBridgePathBound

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

namespace Graph


theorem timer_eval (M : Graph D) (t : ℕ) (j : Fin (n + 1)) (hj : j.val = t) (h : M.H)
    (P : Mat (M.slots h).cell.X) (J : Mat (D × D)) :
    (M.timer n).eval t (j,h) P J true = M.eval t h P J true := by
  induction t generalizing j h with
  | zero => exact M.cut_first j hj _ _ _
  | succ t ih =>
    refine ((M.timer n).step t (j,h) P J true).trans
      (Eq.trans ?_ (M.step t h P J true).symm)
    refine sum_congr rfl fun x _ => ?_
    let Q := push ((M.gate h).encode x) P
    change (M.timer n).future t (j,h) x Q J true = M.future t h x Q J true
    unfold future
    have hz : j.val ≠ 0 := by omega
    have hg : ((M.timer n).gate (j,h)).go x = (M.gate h).go x :=
      ite_eq_right hz
    have hp : ((M.timer n).gate (j,h)).payment x = (M.gate h).payment x :=
      ite_eq_right (fun h₀ => hz h₀.1)
    by_cases hx : (M.gate h).go x = true
    · rw [ite_eq_left (hg.trans hx),ite_eq_left hx]
      have hj' : (prior j).val = t := by simp [prior,hj]
      exact congrArg (· + Q.trace.re • tick 1)
        (sum_congr rfl fun y _ => ih (prior j) hj' ((M.gate h).next x y)
          (push ((M.gate h).decode x y) (send J Q)))
    rw [ite_eq_right (show ¬ ((M.timer n).gate (j,h)).go x = true from
      fun h₀ => hx (hg.symm.trans h₀)),ite_eq_right hx,hp]
    rfl

theorem timer_last (M : Graph D) (n : ℕ) (h : M.H)
    (P : Mat (M.slots h).cell.X) (J : Mat (D × D)) :
    (M.timer n).eval n (Fin.last n,h) P J true = M.eval n h P J true :=
  M.timer_eval n (Fin.last n) rfl h P J

end Graph
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
