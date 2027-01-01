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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineCall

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

theorem call_eval (U : Deck D (D × E)) (W : Matrix (D × E) B ℂ)
    (f : Bool) (s : ℝ) (m : ℕ) (P : Mat B) (J : Mat (D × D)) (b : Bool) :
    ((Graph.union U.M).attach (call f s W U)).eval (m+1) none P J b =
      (∑ i, (U.M i).eval m (U.h i) (push (U.V i) (send J (push W P))) J b) +
        (push W P).trace.re • tick 1 := by
  let M := Graph.union U.M
  let g := call f s W U
  refine (M.attach_eq g (m+1) P J b).trans ?_
  change (∑ _ : Unit, (
    (∑ i, M.eval m ⟨i,U.h i⟩ (push (U.V i) (send J (push W P))) J b) +
        (push W P).trace.re • tick 1)) = _
  rw [Fintype.sum_unique]
  exact congrArg (· + (push W P).trace.re • tick 1)
    (sum_congr rfl fun i _ => Graph.union_eval U.M i m (U.h i) _ J b)

theorem singleton_reports (hw : Wᴴ * W = 1) (hu : U₁.Reports n P₃) :
    (singleton fresh s W U₁).Reports (n+1) (Engine.query W P₃) := by
  rintro (_|m) hm P hp J hj b
  · exact (Nat.not_succ_le_zero _ hm).elim
  change (∑ _ : Unit, ((Graph.union U₁.M).attach (call fresh s W U₁)).eval
    (m+1) none (push (1:Mat B) P) J b) = _
  rw [Fintype.sum_unique]
  refine (congrArg (fun Q : Mat B => ((Graph.union U₁.M).attach (call fresh s W U₁)).eval
    (m+1) none Q J b) (show push (1:Mat B) P = P by simp [push])).trans ?_
  refine (call_eval U₁ W fresh s m P J b).trans ?_
  rw [push_trace hw,Engine.query]
  exact congrArg (· + P.trace.re • tick 1) (hu m (Nat.le_of_succ_le_succ hm) _
    (send_psd hj.1 (push_psd W hp)) J hj b)

theorem Panel.call (hb : Nonempty B) (he : Nonempty (D × E))
    (hf : fresh = true ∨ 2 ≤ Fintype.card B) (hk : edge B D fresh ≤ cap)
    (hs : 0 ≤ s - edge B D fresh) (hw : Wᴴ * W = 1)
    (hv : Panel cap S false (s - edge B D fresh) n P₃) :
    Panel cap S fresh s (n+1) (Engine.query W P₃) := by
  obtain ⟨U,hU,hh⟩ := hv
  exact ⟨_,singleton_good hU.valid (call_good hb he hf hk hs hw hU),singleton_reports hw hh⟩

end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
