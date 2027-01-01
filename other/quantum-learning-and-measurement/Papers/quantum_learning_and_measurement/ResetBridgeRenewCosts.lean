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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewSeparated

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}

/-- `predicted` is given by `∀ r, Classic V L r → |r Z - r X| ≤ ε`. -/
def predicted (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (X Z : Mat A) (ε : ℝ) : Prop :=
  ∀ r, Classic V L r → |r Z - r X| ≤ ε

/-- `classicalStopCosts` is given by `Records.attainable V R (fun X Z => predicted V L X Z ε) ξ`.
-/
def classicalStopCosts (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (R : ℕ) (ε ξ : ℝ) :=
  Records.attainable V R (fun X Z => predicted V L X Z ε) ξ

/-- `stopCosts` is given by `Records.attainable V R (fun X Z => dstop V L X Z ≤ ε) ξ`. -/
def stopCosts (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (R : ℕ) (ε ξ : ℝ) :=
  Records.attainable V R (fun X Z => dstop V L X Z ≤ ε) ξ

/-- `labCosts` is given by `{N | ∃ Q : Eval A (Model V), Lab V R N Q ∧ ∀ X, proc V X → Q X (miss
(fun W => dstop V L X W.val ≤ ε)) ≤ ξ}`. -/
def labCosts (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (R : ℕ) (ε ξ : ℝ) : Set ℕ :=
  {N | ∃ Q : Eval A (Model V), Lab V R N Q ∧
    ∀ X, proc V X → Q X (miss (fun W => dstop V L X W.val ≤ ε)) ≤ ξ}

omit [Nonempty A] in
theorem lab_subset : labCosts V L R ε ξ ⊆ stopCosts V L R ε ξ := by
  classical
  rintro N ⟨q,hq,hs⟩
  let _ : MeasurableSpace (Model V) := ⊤
  obtain ⟨Q,hQ,he⟩ := broad hq
  obtain ⟨p,hp,hp'⟩ := Records.from_strategy hQ
  refine ⟨Model V,_,p,id,hp,fun X hx => ?_⟩
  rw [hp' _ hx _ (show MeasurableSet _ from trivial),he X hx]
  refine le_trans (le_of_eq ?_) (hs X hx)
  congr 1
  funext W
  by_cases hh : dstop V L X W.val ≤ ε <;> simp [miss,Records.event,hh]

omit [Nonempty A] in
theorem classic_subset : stopCosts V L R ε ξ ⊆ classicalStopCosts V L R ε ξ := by
  rintro N ⟨T,_,p,d,hp,hs⟩
  refine ⟨T,_,p,d,hp,fun X hx => ?_⟩
  let _ := hp.prob hx
  refine (measureReal_mono ?_).trans (hs X hx)
  intro a ha hh
  exact ha (fun _ hr => (hr.bound hx (d a).prop).trans hh)

omit [Nonempty A] in
theorem preset_subset : classicalStopCosts V L R ε ξ ⊆ Records.classicalCosts V L R ε ξ := by
  rintro N ⟨T,_,p,d,hp,hs⟩
  refine ⟨T,_,p,d,hp,fun X hx => ?_⟩
  let _ := hp.prob hx
  refine (measureReal_mono ?_).trans (hs X hx)
  intro a ha hh
  exact ha (fun l hl _ _ _ hu _ hd => hh _ (classic_run hu hl hd))

omit [Nonempty A] in
theorem event_test (hn : N ∈ classicalStopCosts V L R ε ξ) (hx : proc V X) (hy : proc V Y)
    (hr : Classic V L r) (hg : 2 * ε < r Y - r X) (hξ : ξ ≤ 1 / 2) :
    ∃ H, Reuse.Records.Decision V R N H ∧ (1-2*ξ)^2 ≤ (H X - H Y)^2 := by
  obtain ⟨T,_,p,d,hp,hs⟩ := hn
  refine hs.test hp hx hy (fun Z _ h1 h2 => ?_) hξ
  linarith only [(abs_le.mp (h1 _ hr)).2,(abs_le.mp (h2 _ hr)).1,hg]

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
