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

public import Papers.quantum_learning_and_measurement.ResetBridgeFinitePartition

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
variable {e : history p ≃ B × T × A}
open MeasureTheory Block.Learn
variable {I : Type} [MeasurableSpace I] {t : ℕ}
  {Z W : Sq p ℂ}
variable {q : List Port} {H' K' : Sq (a :: p) ℂ}
  {i : a.input} {o : a.output}

open MeasureTheory
variable {δ : ℝ} {Y' : I → Sq p ℂ}
open scoped ENNReal
variable {s : Set I} {u : I → Ω}

open Filter

open scoped Classical in
theorem JointMeasure.lower (J : JointMeasure p n I)
    (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) (hn : core p ≠ [])
    (he : 0 < ε) (he' : ε < smallError)
    (hy : ∀ y, Physical p (Y' y)) (hm : Measurable Y')
    (hs : ∀ X (hx : Physical p X), (1 : ℝ) / 2 ≤
      (J.law X hx).real {y | Forecast p X (Y' y) ε}) :
    ((inputDim (core p) * outputDim (core p) : ℕ) : ℝ)^2 ≤
      72 * Block.Lower.scale^2 * n * ε^2 := by
  let C := 72 * Block.Lower.scale^2 * n
  have ht : Tendsto (fun δ : ℝ => C*(ε+δ)^2) (𝓝[>] 0) (𝓝 (C*ε^2)) := by
    have hh : Continuous (fun δ : ℝ => C*(ε+δ)^2) := by fun_prop
    simpa only [add_zero] using hh.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply ge_of_tendsto ht
  have hu : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < smallError - ε :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr he'))
  filter_upwards [self_mem_nhdsWithin,hu] with δ hd hδ
  change 0 < δ at hd
  obtain ⟨Ω,_,F,Y,hf,hY,hc⟩ := J.approximate (ε := ε) hi ho hy hm hd
  exact (hf.lower hi ho hn (add_pos he hd) (by linarith) hY
    (fun X hx => (hs X hx).trans (hc X hx))).le

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
