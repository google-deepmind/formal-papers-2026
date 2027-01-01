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

public import Papers.quantum_learning_and_measurement.StopBridgeOneLevel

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


namespace Prepare

/-- `columns` is given by `Matrix.of fun i _ => CFC.sqrt P i b`. -/
def columns (P : Mat B) (b : B) : Col B := Matrix.of fun i _ => CFC.sqrt P i b

theorem ensemble (hp : P.PosSemidef) : pass (columns P) (project (1:Col Unit)) = P := by
  have hh : (CFC.sqrt P)ᴴ = CFC.sqrt P :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  calc
    _ = CFC.sqrt P * (CFC.sqrt P)ᴴ := by
      ext i j : 1
      simp [pass,push,columns,project,Matrix.mul_apply,Matrix.sum_apply]
    _ = _ := by rw [hh,CFC.sqrt_mul_sqrt_self _ hp.nonneg]

theorem columns_complete (hp : P.PosSemidef) (ht : P.trace = 1) : Complete (columns P) := by
  have h := trace_pass (columns P) (project (1:Col Unit))
  rw [ensemble hp,ht] at h
  have he : (effect (columns P)) () () = 1 := by
    simpa [project,Matrix.trace] using h.symm
  change effect (columns P) = 1
  ext i j : 1
  cases i
  cases j
  exact he

end Prepare

theorem Reduced.mixed (h : Reduced cap S true S R₁) (hS : 0 ≤ S)
    (hp : P.PosSemidef) (ht : P.trace = 1) :
    Executed cap S n (fun J => (R₁ P (fun _ => J)).1) (fun J => (R₁ P (fun _ => J)).2) := by
  obtain ⟨U,hu,he⟩ := h
  have ha : weight (1:Col Unit) = 1 := by simp [weight,pair]
  have hf : Finitary D cap S true S (Reply.split (Prepare.columns P) (fun _ => U)) :=
    .split hS (Prepare.columns_complete hp ht) (fun _ => hu)
  refine ⟨Unit,inferInstance,inferInstance,1,_,ha,hf.controller,fun J hj => ?_⟩
  rw [Prepare.collect hu.form,Prepare.ensemble hp]
  exact (he _ hp (fun _ => J) (fun _ => hj)).symm

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
