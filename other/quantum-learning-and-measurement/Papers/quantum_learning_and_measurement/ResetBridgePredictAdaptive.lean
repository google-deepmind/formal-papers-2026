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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictFuture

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
variable {e : (Model V → ℝ) → ℝ} {menu : Model V → Procedures (Mat A)}
  {report : Model V → Mat A → ℝ} {cost : Model V → ℝ}

omit [Nonempty A] in
theorem adaptive (he : Expectation e)
    (hf : e (miss (fun W => AllChoices V N R ξ X W.val)) ≤ ξ)
    (hq : ∀ W, Request V R (menu W) (cost W))
    (hr : ∀ W, Event (menu W) (report W)) :
    e (miss (fun W => |report W W.val - report W X| ≤ bound V N ξ (cost W))) ≤ ξ := by
  refine (he.mono (miss_mono ?_)).trans hf
  exact fun W hW => (hW _ _ (hq W)).accurate _ (hr W)

omit [Nonempty A] in
theorem composed (hx : proc V X) (he : Expectation e)
    (hf : e (miss (fun W => AllChoices V N R ξ X W.val)) ≤ ξ)
    (hq : ∀ W, Request V R (menu W) (cost W))
    (hr : ∀ W, Event (menu W) (report W))
    (hε : ε ≤ 1) (hw : ∀ W, bound V N ξ (cost W) ≤ ε) :
    |e (fun W => report W W.val) - e (fun W => report W X)| ≤ ε + (1-ε)*ξ := by
  exact selection he hf hε hr (fun W => (hq W).law hx)
    (fun W => (hq W).law W.prop) (fun W hW _ hh =>
      ((hW _ _ (hq W)).accurate _ hh).trans (hw W))

omit [Nonempty A] in
theorem after_fit {ι : Type*} {f : Model V → ι → Mat A → ℝ} {a b : ℝ}
    (hx : proc V X) (he : Expectation e)
    (hf : e (miss (fun W => AllChoices V N R ξ X W.val)) ≤ ξ)
    (hq : ∀ W, Request V R (menu W) (cost W))
    (hr : ∀ W i, TestLoss V (menu W) a b (f W i))
    {choose : Model V → ι} (hs : ∀ W j, f W (choose W) W.val ≤ f W j W.val + δ) :
    e (miss (fun W => ∀ j, f W (choose W) X ≤
      f W j X + δ + 2*(b-a)*bound V N ξ (cost W))) ≤ ξ := by
  refine (he.mono (miss_mono ?_)).trans hf
  exact fun W hW => (hW _ _ (hq W)).accurate.regret hx W.prop (hr W) (hs W)

omit [Nonempty A] in
theorem after_fit_output (he : Expectation e)
    (hf : e (miss (fun W => AllChoices V N R ξ X W.val)) ≤ ξ)
    (hq : ∀ W, Request V R (menu W) (cost W))
    {K : Model V → Type} [∀ W, Fintype (K W)] [∀ W, DecidableEq (K W)]
    {f : ∀ W, Mat A → Mat (K W)}
    (hr : ∀ W, Readable (menu W) (f W))
    (hj : ∀ W, (f W W.val - f W X).IsHermitian) :
    e (miss (fun W => traceNorm (f W W.val - f W X)/2 ≤ bound V N ξ (cost W))) ≤ ξ := by
  refine (he.mono (miss_mono ?_)).trans hf
  exact fun W hW => (hW _ _ (hq W)).accurate.quantum (hr W) (hj W)

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
