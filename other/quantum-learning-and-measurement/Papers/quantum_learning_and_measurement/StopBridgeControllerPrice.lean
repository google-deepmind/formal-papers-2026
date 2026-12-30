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

public import Papers.quantum_learning_and_measurement.StopBridgeController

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

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}


/-- `Executed` is given by `∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (a : Col B) (R :
Reply D B n), weight a = 1 ∧ Controller D cap S true S R ∧ ∀ J, Channel J → R (project a) (fun _
=> J) = (A J,C J)`. -/
def Executed (cap : ℕ) (S : ℝ) (n : ℕ) (A C : Mat (D × D) → ℝ) :=
  ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (a : Col B) (R : Reply D B n),
    weight a = 1 ∧ Controller D cap S true S R ∧
      ∀ J, Channel J → R (project a) (fun _ => J) = (A J,C J)

theorem Executed.realized {A C : Mat (D × D) → ℝ} (h : Executed cap S n A C) (hS : 0 ≤ S) :
    Realized cap S n A C := by
  obtain ⟨B,ib,db,a,R,ha,hr,he⟩ := h
  obtain ⟨Y,iy,L,T,hl,ht,hn,hf⟩ := hr.realized hS ha
  refine ⟨Y,iy,L,T,hl,ht,hn,fun J hj => ?_⟩
  simpa only [he _ hj] using hf _ hj

/-- `Stops.Sequential` is given by `∀ M, Executed cap S M (H.approved M) (H.charge M)`. -/
def Stops.Sequential (H : Stops D) (cap : ℕ) (S : ℝ) :=
  ∀ M, Executed cap S M (H.approved M) (H.charge M)

theorem Stops.Sequential.truncates {H : Stops D} (h : H.Sequential cap S) (hS : 0 ≤ S) :
    H.Truncates cap S := fun M => (h M).realized hS

namespace Risk

/-- `achieved` is given by `{η | ∃ P Q : Mat (D × D) → ℝ, Executed cap S n P Q ∧ P (choiOp 1) = 1
∧ ∀ J, A J → P J ≤ η}`. -/
def achieved (A : Mat (D × D) → Prop) (cap n : ℕ) (S : ℝ) : Set ℝ :=
  {η | ∃ P Q : Mat (D × D) → ℝ, Executed cap S n P Q ∧
    P (choiOp 1) = 1 ∧ ∀ J, A J → P J ≤ η}

variable {A : Mat (D × D) → Prop}

theorem achieved_nonempty (hS : 0 ≤ S) : (achieved A cap n S).Nonempty := by
  refine ⟨1,fun _ => 1,fun _ => 0,?_,rfl,fun _ _ => le_rfl⟩
  let a : Col Unit := 1
  have ha : weight a = 1 := by simp [weight,pair,a]
  exact ⟨Unit,inferInstance,inferInstance,a,_,ha,.finish hS (Set.right_mem_Icc.mpr zero_le_one),
    fun _ _ => by simp [Reply.finish,Finite.outer_trace,ha]⟩

theorem controller (ha : Physical A) (hs : Standard A ε) (hS : 0 ≤ S) (cap n : ℕ) :
    0 < sInf (achieved A cap n S) ∧ -log (sInf (achieved A cap n S)) ≤
      Resources.constant * Resources.score (dim D) (trimmed S n cap) ε n := by
  refine realized (achieved_nonempty hS) ha ?_ hs hS
  rintro η ⟨P,Q,hp,he,hq⟩
  exact ⟨P,Q,hp.realized hS,he,hq⟩

end Risk
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
