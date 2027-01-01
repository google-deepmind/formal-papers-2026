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

public import Papers.quantum_learning_and_measurement.StopBridgeRoutePin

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


/-- `Closed` is given by `∃ (M : Graph D) (g : Gate D M.H (blank S) M.slots), M.Pinned k ∧ M.Good
k S ∧ g.Good k S ∧ ∀ m, n ≤ m → ∀ J, Channel J → ∀ b, (M.attach g).eval m none (project (1:Col
Unit)) J b = v J b`. -/
def Closed (k : ℕ) (S : ℝ) (n : ℕ) (v : Value D) :=
  ∃ (M : Graph D) (g : Gate D M.H (blank S) M.slots),
    M.Pinned k ∧ M.Good k S ∧ g.Good k S ∧
    ∀ m, n ≤ m → ∀ J, Channel J → ∀ b,
      (M.attach g).eval m none (project (1:Col Unit)) J b = v J b

/-- `Open` is given by `∃ U : Deck D B, U.Pinned k ∧ U.Policy k S f s ∧ U.Reports n v`. -/
def Open (k : ℕ) (S : ℝ) (f : Bool) (s : ℝ) (n : ℕ) (v : Response D B) :=
  ∃ U : Deck D B, U.Pinned k ∧ U.Policy k S f s ∧ U.Reports n v

theorem Closed.same (hv : Closed k S n v₁) (he : ∀ J, Channel J → ∀ b, v₁ J b = v₂ J b) :
    Closed k S n v₂ := by
  obtain ⟨M,g,hm,hM,hg,hh⟩ := hv
  exact ⟨M,g,hm,hM,hg,fun m hn J hj b => (hh m hn J hj b).trans (he J hj b)⟩

theorem Open.congr (hv : Open k S fresh s n P₁)
    (he : ∀ P J, Channel J → ∀ b, P₁ P J b = P₂ P J b) :
    Open k S fresh s n P₂ := by
  obtain ⟨U,hU,hu,hh⟩ := hv
  exact ⟨U,hU,hu,fun m hm P hp J hj b => (hh m hm P hp J hj b).trans (he P J hj b)⟩

theorem Open.beginBlock (hs : 0 ≤ S) (ha : weight u₀ = 1)
    (h : Open k S true S n P₁) : Closed k S n (P₁ (project u₀)) := by
  obtain ⟨U,hp,hU,hh⟩ := h
  refine ⟨Graph.union U.M,U.join S u₀,.union hp,Graph.union_good hU.valid,hU.join_good hs ha,?_⟩
  exact fun m hm J hj b =>
    (U.join_eval S u₀ m J b).trans (hh m hm _ (Finite.outer_pos u₀) J hj b)

theorem Open.vacant (hb : IsEmpty B) : Open k S fresh s n (0:Response D B) := by
  refine ⟨empty D B,(fun i => nomatch i),
    ⟨(fun i => nomatch i),Subsingleton.elim _ _,(fun i => nomatch i)⟩,?_⟩
  intro m _ P _ J _ b
  have : IsEmpty (empty D B).I := inferInstanceAs (IsEmpty Empty)
  exact sum_of_isEmpty _

end Rigid
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
