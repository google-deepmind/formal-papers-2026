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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordReduce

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

/-- `Future` is given by `Archive (blocks V id) {X | proc V X} L Q`. -/
def Future (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (Q : Ω → Mat n → ℝ) :=
  Archive (blocks V id) {X | proc V X} L Q

/-- `values` is given by `{z | ∃ (Ω : Type) (_ : Fintype Ω) (Q : Ω → Mat n → ℝ) (d : Ω → ℝ),
Future V L Q ∧ (∀ i, d i ∈ Set.Icc (0:ℝ) 1) ∧ |expect Q d Z - expect Q d X| = z}`. -/
def values (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (X Z : Mat n) : Set ℝ :=
  {z | ∃ (Ω : Type) (_ : Fintype Ω) (Q : Ω → Mat n → ℝ) (d : Ω → ℝ),
    Future V L Q ∧ (∀ i, d i ∈ Set.Icc (0:ℝ) 1) ∧
      |expect Q d Z - expect Q d X| = z}

omit [Nonempty n] in
theorem Future.reduce (h : Future V L Q) (hx : proc V X) (hz : proc V Z) :
    ∃ P, Downstream V L P ∧ (∀ i, P i X = Q i X) ∧ (∀ i, P i Z = Q i Z) :=
  Archive.endpoints h hx hz

omit [Nonempty n] in
theorem Future.expectation (h : Future V L Q) (hx : proc V X) (hz : proc V Z)
    (d : Ω → ℝ) :
    ∃ P, Downstream V L P ∧ expect P d X = expect Q d X ∧ expect P d Z = expect Q d Z := by
  obtain ⟨P,hP,ha,hb⟩ := h.reduce hx hz
  exact ⟨P,hP,by simp only [expect,ha],by simp only [expect,hb]⟩

omit [Nonempty n] in
theorem values_eq (hx : proc V X) (hz : proc V Z) (L : Set (List ℕ)) :
    values V L X Z = errors V L X Z := by
  ext z
  constructor
  · rintro ⟨Ω,_,Q,d,h,hd,rfl⟩
    obtain ⟨P,hP,ha,hb⟩ := h.expectation hx hz d
    exact ⟨Ω,_,P,d,hP,hd,by rw [ha,hb]⟩
  · rintro ⟨Ω,_,Q,d,h,hd,rfl⟩
    exact ⟨Ω,_,Q,d,from_finite h _,hd,rfl⟩

omit [Nonempty n] in
theorem exact_distance (hx : proc V X) (hz : proc V Z) (L : Set (List ℕ)) :
    sSup (values V L X Z) = distance V L X Z := congrArg sSup (values_eq hx hz L)

omit [Nonempty n] in
theorem Future.bound (h : Future V L Q) (hx : proc V X) (hz : proc V Z)
    {d : Ω → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    |expect Q d Z - expect Q d X| ≤ distance V L X Z := by
  obtain ⟨P,hP,ha,hb⟩ := h.expectation hx hz d
  rw [← ha,← hb]
  exact hP.le_distance hx hz hd

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
