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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordAccept

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}
open scoped ENNReal

variable {T : Type} [MeasurableSpace T] {p : Mat n → Measure T} {d : T → Model V}

/-- `attainable` is given by `{N | ∃ (T : Type) (_ : MeasurableSpace T) (p : Mat n → Measure T) (d
: T → Model V), Learner V R T N p ∧ Guarantee V p d good ξ}`. -/
def attainable (V : Submodule ℝ (Mat n)) (R : ℕ) (good : Mat n → Mat n → Prop) (ξ : ℝ) : Set ℕ :=
  {N | ∃ (T : Type) (_ : MeasurableSpace T) (p : Mat n → Measure T) (d : T → Model V),
    Learner V R T N p ∧ Guarantee V p d good ξ}

/-- `costs` is given by `attainable V R (fun X Z => distance V L X Z ≤ ε) ξ`. -/
def costs (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (R : ℕ) (ε ξ : ℝ) :=
  attainable V R (fun X Z => distance V L X Z ≤ ε) ξ

/-- `classicalCosts` is given by `attainable V R (fun X Z => Preset V L X Z ε) ξ`. -/
def classicalCosts (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (R : ℕ) (ε ξ : ℝ) :=
  attainable V R (fun X Z => Preset V L X Z ε) ξ

omit [Nonempty n] in
theorem budgets_subset : budgets V L R ε ξ ⊆ costs V L R ε ξ := by
  classical
  rintro N ⟨q,hq,hs⟩
  let _ : MeasurableSpace (Model V) := ⊤
  obtain ⟨p,hp,he⟩ := from_strategy hq
  refine ⟨Model V,_,p,id,hp,fun X hx => ?_⟩
  rw [he _ hx _ (show MeasurableSet _ from trivial)]
  refine le_trans (le_of_eq ?_) (hs X hx)
  congr 1
  funext W
  by_cases hh : distance V L X W.val ≤ ε <;> simp [miss,event,hh]

omit [Nonempty n] in
theorem classical_subset : costs V L R ε ξ ⊆ classicalCosts V L R ε ξ := by
  rintro N ⟨T,_,p,d,hp,hs⟩
  refine ⟨T,_,p,d,hp,fun X hx => ?_⟩
  let _ := hp.prob hx
  refine (measureReal_mono ?_).trans (hs X hx)
  intro a ha hh
  exact ha (preset_of_distance hx (d a).prop hh)

omit [Nonempty n] in
theorem classical_test (hn : N ∈ classicalCosts V L R ε ξ)
    (hx : proc V X) (hz : proc V Z)
    (hg : ¬ Preset V L X Z (2*ε)) (hξ : ξ ≤ 1 / 2) :
    ∃ H, Decision V R N H ∧ (1-2*ξ)^2 ≤ (H X - H Z)^2 := by
  obtain ⟨T,_,p,d,hp,hs⟩ := hn
  exact hs.test hp hx hz (fun _ _ h1 h2 => hg (h1.triangle h2)) hξ

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
