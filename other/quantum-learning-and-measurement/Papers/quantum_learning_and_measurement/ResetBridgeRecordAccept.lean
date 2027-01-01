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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordLearn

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

omit [Fintype n] [Nonempty n] in
theorem from_strategy {q : Eval n T} (hq : Strategy V R T N q) :
    ∃ p, Learner V R T N p ∧ ∀ X, proc V X → ∀ s, MeasurableSet s →
      (p X).real s = q X (event s) := by
  induction hq with
  | endAt a => exact ⟨_,.constant (Measure.dirac a),fun _ _ _ hs => event_dirac a hs⟩
  | @stage ι _ N k G c Q hk hg hc _ ih =>
    choose p hp he using ih
    refine ⟨_,.branch hk hg hc hp,fun X hx s hs => ?_⟩
    refine (compound_value (hg.mass (same k X) (fun _ => hx)) (fun i => (hp i).prob hx) hs).trans ?_
    simp only [he _ X hx _ hs,play,Compete.average]

/-- `Guarantee` is given by `∀ X, proc V X → (p X).real {a | ¬ good X (d a).val} ≤ ξ`. -/
def Guarantee (V : Submodule ℝ (Mat n)) (p : Mat n → Measure T)
    (d : T → Model V) (good : Mat n → Mat n → Prop) (ξ : ℝ) :=
  ∀ X, proc V X → (p X).real {a | ¬ good X (d a).val} ≤ ξ

omit [Fintype n] [Nonempty n] in
theorem Guarantee.test {good : Mat n → Mat n → Prop} (h : Guarantee V p d good ξ)
    (hp : Learner V R T N p) (hx : proc V X) (hz : proc V Z)
    (hg : ∀ W, proc V W → good X W → good Z W → False) (hξ : ξ ≤ 1 / 2) :
    ∃ H, Decision V R N H ∧ (1-2*ξ)^2 ≤ (H X - H Z)^2 := by
  let s := {a | ¬ good X (d a).val}
  let t := toMeasurable (p X) s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  obtain ⟨H,hH,he⟩ := hp.read ht
  refine ⟨_,hH,?_⟩
  have ha : (p X).real t ≤ ξ := by
    rw [measureReal_def,show p X t = p X s from measure_toMeasurable _]
    exact h X hx
  have hb : tᶜ ⊆ {a | ¬ good Z (d a).val} := by
    intro a h₁ h₂
    have h₃ : good X (d a).val := by
      by_contra hf
      exact h₁ (subset_toMeasurable (p X) s hf)
    exact hg _ (d a).prop h₃ h₂
  let _ := hp.prob hz
  have hc := (measureReal_mono (μ := p Z) hb).trans (h Z hz)
  rw [measureReal_compl ht,probReal_univ] at hc
  rw [he X hx,he Z hz,sub_sq_comm ((p X).real t)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
