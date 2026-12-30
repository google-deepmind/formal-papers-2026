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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordCompound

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

/-- Learner in the companion construction. -/
inductive Learner (V : Submodule ℝ (Mat n)) (R : ℕ) (T : Type) [MeasurableSpace T] :
    ℕ → (Mat n → Measure T) → Prop
  | constant {N : ℕ} (ν : Measure T) [IsProbabilityMeasure ν] :
      Learner V R T N (fun _ => ν)
  | branch {ι : Type} [Fintype ι] {N k : ℕ} {G : Batch n k → ι → ℝ}
      {c : ι → ℕ} {Q : ι → Mat n → Measure T}
      (hk : k ≤ R) (hg : Packet V G c) (hc : ∀ i, c i ≤ N)
      (next : ∀ i, Learner V R T (N - c i) (Q i)) :
      Learner V R T N (fun X => compound (G (same k X)) (fun i => Q i X))
  | record {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
      {N k : ℕ} {G : Batch n k → Y → ℝ} {c : Y → ℕ}
      {Q : Y → Mat n → Measure T} {p : Mat n → Measure T}
      (hk : k ≤ R) (hg : Kernel V μ G c) (hc : ∀ y, c y ≤ N)
      (hl : ∀ X, proc V X → ∀ s, MeasurableSet s →
        Integrable (fun y => G (same k X) y * (Q y X).real s) μ ∧
        (∫ y, G (same k X) y * (Q y X).real s ∂μ) = (p X).real s)
      (next : ∀ y, Learner V R T (N - c y) (Q y)) : Learner V R T N p

omit [Fintype n] [Nonempty n] in
theorem Learner.prob (h : Learner V R T N p) (hx : proc V X) : IsProbabilityMeasure (p X) := by
  induction h with
  | constant ν => infer_instance
  | branch _ hg _ _ ih => exact compound_prob (hg.mass _ (fun _ => hx)) ih
  | @record Y _ μ _ N k G c Q p _ hg _ hl _ ih =>
    rw [isProbabilityMeasure_iff, ← ENNReal.toReal_eq_one_iff]
    change (p X).real Set.univ = 1
    rw [← (hl X hx _ MeasurableSet.univ).2]
    simp only [probReal_univ,mul_one]
    exact (hg.law _ (fun _ => hx)).2.2

omit [Fintype n] [Nonempty n] in
theorem Learner.read (h : Learner V R T N p) {s : Set T} (hs : MeasurableSet s) :
    ∃ H, Decision V R N H ∧ ∀ X, proc V X → H X = (p X).real s := by
  induction h with
  | constant ν =>
    exact ⟨_,.finish (ν.real s) ⟨measureReal_nonneg,measureReal_le_one⟩,fun _ _ => rfl⟩
  | @branch ι _ N k G c Q hk hg hc hn ih =>
    choose H hH he using ih
    refine ⟨_,.finite hk hg hc hH,fun X hx => ?_⟩
    refine Eq.trans ?_ (compound_value (hg.mass (same k X) (fun _ => hx)) (fun i =>
        (hn i).prob hx) hs).symm
    simp only [he _ X hx]
  | @record Y _ μ _ N k G c Q p hk hg hc hl _ ih =>
    choose H hH he using ih
    refine ⟨_,.stage hk hg hc (fun X hx => ?_) hH,fun X hx => ?_⟩
    · simp only [he _ X hx]
      exact (hl _ hx _ hs).1
    · simp only [he _ X hx]
      exact (hl _ hx _ hs).2

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
