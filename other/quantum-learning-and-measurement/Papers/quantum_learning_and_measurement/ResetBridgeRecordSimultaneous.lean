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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordFuture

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

/-- `AllArchives` in the companion construction. -/
def AllArchives (V : Submodule ℝ (Mat n)) (N R : ℕ) (ξ : ℝ) (X Z : Mat n) :=
  ∀ (L : Set (List ℕ)) (w : ℝ), 0 ≤ w → Paths R L w →
    ∀ (Ω : Type) [Fintype Ω] (Q : Ω → Mat n → ℝ) (d : Ω → ℝ),
      Future V L Q → (∀ i, d i ∈ Set.Icc (0:ℝ) 1) →
        |expect Q d Z - expect Q d X| ≤
          min 1 (multiplier (ξ/2) * dim V * √(w/N))

omit [Nonempty n] in
lemma all_archives (hx : proc V X) (hz : proc V Z) (h : allUses V N R (ξ / 2) X Z) :
    AllArchives V N R ξ X Z :=
  fun L w hw hl _ _ _ _ hq hd => (hq.bound hx hz hd).trans (h L w hw hl)

theorem simultaneous (hv : traceless V) (hn : 0 < N) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ p : Eval n (Model V), Lab V R N p ∧ FiniteLaw V p ∧
      ∀ X, proc V X → p X (miss (fun W => AllArchives V N R ξ X W.val)) ≤ ξ := by
  obtain ⟨p,hp,hf,h⟩ := all_schedules hv hn hr hξ hξ'
  refine ⟨p,hp,hf,fun X hx => ?_⟩
  apply hp.improve hx _ (h X hx)
  exact fun W hW => all_archives hx W.prop hW

open QuantumLearning.CombFactor

theorem device {p : List Port}
    (ha : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hn : 0 < N) (hr : 0 < R) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ (q : Instrument p (Model (portSpace p))) (model : Model (portSpace p) → Circuit p),
      Procedure p R N q ∧
      (∀ W s, (model W).ValidAt s ∧ (model W).scaled s = W.val) ∧
      ∀ (c : Circuit p) (s : ℂ), c.ValidAt s →
        q c s (miss (fun W => AllArchives (portSpace p) N R ξ (c.scaled s) W.val)) ≤ ξ := by
  let _ := history_nonempty p ha ho
  obtain ⟨u,hu,_,h⟩ := simultaneous (portSpace_traceless p) hn hr hξ hξ'
  obtain ⟨q,hq,hqp⟩ := hu.implement ha ho
  choose model hm using fun W : Model (portSpace p) => portProcess_realized ha ho W.prop
  exact ⟨q,model,hq,hm,fun c s hc => by rw [hqp c s hc]; exact h _ (c.physical s hc)⟩

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
