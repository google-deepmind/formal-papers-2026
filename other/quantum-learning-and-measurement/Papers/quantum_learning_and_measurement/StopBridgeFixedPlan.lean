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

public import Papers.quantum_learning_and_measurement.StopBridgeFixedTrial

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

variable {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {V : I → Matrix C B ℂ}
  {P R : Mat (D × D) → ℝ} {U : Run D Y}


/-- `Plan` is given by `∃ (Y : Type) (_ : Fintype Y) (U : Run D Y) (T : Y → ℝ), Protocol D k S U ∧
(∀ y, U.length y ≤ n) ∧ (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ J, Channel J → accept (U.output J) T = P
J`. -/
def Plan (k : ℕ) (S : ℝ) (n : ℕ) (P : Mat (D × D) → ℝ) :=
  ∃ (Y : Type) (_ : Fintype Y) (U : Run D Y) (T : Y → ℝ),
    Protocol D k S U ∧ (∀ y, U.length y ≤ n) ∧
    (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ J, Channel J → accept (U.output J) T = P J

theorem Trial.plan (h : Trial k S n P) : Plan k S n P := by
  obtain ⟨φ,⟨Y,iy,F,T,hf,hn,ht,he⟩,ha⟩ := h
  refine ⟨Y,iy,Run.start F 1,T,.start hf ?_,hn,ht,fun J hj => (he _ hj _).trans (ha _ hj)⟩
  exact unit_col

namespace Plan

theorem raise (h : Plan k S n P) (hn : n ≤ m) : Plan k S m P := by
  obtain ⟨Y,iy,U,T,hu,h₁,ht,ha⟩ := h
  exact ⟨Y,iy,U,T,hu,fun y => (h₁ y).trans hn,ht,ha⟩

theorem independent (hp : Plan k S n P) (hr : Plan k S m R) :
    Plan k S (n+m) (fun J => P J * R J) := by
  obtain ⟨Y,iy,U,T,hu,hn,ht,he⟩ := hp
  obtain ⟨Z,iz,V,A,hv,hm,ha,hf⟩ := hr
  refine ⟨Σ _ : Y, Z,inferInstance,U.thenDo (fun _ => V),fun y => T y.1 * A y.2,
    .join hu (fun _ => hv),fun y => Nat.add_le_add (hn _) (hm _),?_,?_⟩
  · intro y
    exact ⟨mul_nonneg (ht _).1 (ha _).1,(mul_le_of_le_one_right (ht _).1 (ha _).2).trans
      (ht _).2⟩
  intro J hj
  dsimp only
  rw [← he J hj,← hf J hj,accept,accept,accept,Fintype.sum_sigma,Finset.sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change U.output J y * V.output J z * (T y * A z) = _
  ring

theorem idle (hs : 0 ≤ S) :
    Plan k S 0 (fun _ : Mat (D × D) => 1) := by
  have h : Trial k S 0 (fun _ : Mat (D × D) => 1) :=
    ⟨_,Single.constant hs (Set.right_mem_Icc.mpr zero_le_one),fun _ _ =>
      by simp [project]⟩
  exact h.plan

theorem power (hp : Plan k S n P) (hs : 0 ≤ S) (t : ℕ) :
    Plan k S (t*n) (fun J => P J ^ t) := by
  induction t with
  | zero => simp only [zero_mul,pow_zero];exact idle hs
  | succ t ih => simp only [Nat.succ_mul,pow_succ];exact ih.independent hp

theorem execute [Nonempty D] (h : Plan k S n P) :
    ∃ C, Closed k S n (System.target P C) := by
  obtain ⟨Y,iy,U,T,hU,hn,ht,he⟩ := h
  exact ⟨costOn U,hU.execute hn ht he⟩

theorem misses [Nonempty D] (h : Plan (l.size D) (l.room D) n P)
    (hv : l.Valid) (ha : Physical A') (ht : P (choiOp 1) = 1)
    (hf : ∀ J, A' J → P J ≤ η) : η ∈ Loop.Experiment.misses A' l n := by
  obtain ⟨C,hC⟩ := h.execute
  exact hC.misses hv ha ht hf

end Plan
end Rigid
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
