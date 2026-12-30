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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictRequests

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}

theorem choices (hv : traceless V) (hx : proc V X) (hy : proc V Y) (hr : 0 < R)
    (h : Renewal.predictions V N R ξ X Y) : AllChoices V N R ξ X Y := by
  have hu (L : Set (List ℕ)) (w : ℝ) (hw : 0 ≤ w) (hl : Paths R L w) :
      Accuracy (archive V L) X Y (bound V N ξ w) := by
    rintro _ ⟨Ω,_,P,d,hp,hd,rfl⟩
    exact h.1 L w hw hl Ω P d hp hd
  intro B w hb
  refine ⟨hb.law hx,hb.law hy,?_⟩
  cases hb with
  | once =>
    refine (single_iff hv hx hy).mpr ((block_lower hv hx hy 1).trans ?_)
    exact (archive_iff hx hy (bound_nonneg _ _ _ _)).mp
      (hu _ _ zero_le_one (single_paths hr))
  | declared hw hl => exact hu _ _ hw hl
  | @flexible m L hl =>
    have hs := h.2 m L hl
    rw [Renewal.errors_eq hl hx hy,← Renewal.margin_eq] at hs
    exact (stopped_iff hx hy hl (bound_nonneg _ _ _ _)).mpr hs

theorem future (hv : traceless V) (hn : 0 < N) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ Q : Eval A (Model V), Lab V R N Q ∧ FiniteLaw V Q ∧
      ∀ X, proc V X → Q X (miss (fun W => AllChoices V N R ξ X W.val)) ≤ ξ := by
  obtain ⟨Q,hQ,hf,he⟩ := Renewal.calibrated hv hn hr hξ hξ'
  exact ⟨Q,hQ,hf,fun X hx =>
    hQ.improve hx (fun W => choices hv hx W.prop hr) (he X hx)⟩

open QuantumLearning.CombFactor

theorem actual {p : List Port} (ha : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hn : 0 < N) (hr : 0 < R) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ (q : Fit.Instrument p (Model (portSpace p))) (model : Model (portSpace p) → Circuit p),
      Procedure p R N q ∧
      (∀ W s, (model W).ValidAt s ∧ (model W).scaled s = W.val) ∧
      ∀ (c : Circuit p) (s : ℂ), c.ValidAt s →
        Expectation (q c s) ∧
        q c s (miss (fun W => AllChoices (portSpace p) N R ξ (c.scaled s) W.val)) ≤ ξ := by
  let _ := history_nonempty p ha ho
  obtain ⟨u,hu,_,hh⟩ := future (portSpace_traceless p) hn hr hξ hξ'
  obtain ⟨q,hq,hqp⟩ := hu.implement ha ho
  choose model hm using fun W : Model (portSpace p) => portProcess_realized ha ho W.prop
  refine ⟨q,model,hq,hm,fun c s hc => ?_⟩
  rw [hqp c s hc]
  exact ⟨hu.expectation (c.physical s hc),hh _ (c.physical s hc)⟩

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
