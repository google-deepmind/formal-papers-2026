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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorPacked

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W : Type} [MeasurableSpace W]
open QuantumLearning.CombFactor QuantumLearning.Reset.FinitePorts Finset
variable {p q' : List Port} {F : Ω → Mat (Fin n → history p)}

theorem unrestricted_measure (J : JointMeasure p n W)
    (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) (hn : core p ≠ [])
    (he : 0 < ε) (he' : 48 * gain * ε < 1) (hγ : 0 < γ)
    {Y : W → Sq p ℂ} (hy : ∀ y, FinitePorts.Physical p (Y y)) (hm : Measurable Y)
    (hs : ∀ X (hx : FinitePorts.Physical p X), 1 / 2 + γ ≤
      (J.law X hx).real {y | Forecast p X (Y y) ε}) :
    ((inputDim (core p) * outputDim (core p) : ℕ) : ℝ)^2 ≤ factor γ * n * ε^2 := by
  have ht : Tendsto (fun δ : ℝ => factor γ * n * (ε+δ)^2) (𝓝[>] 0)
      (𝓝 (factor γ * n * ε^2)) := by
    have hh : Continuous (fun δ : ℝ => factor γ * n * (ε+δ)^2) := by fun_prop
    simpa only [add_zero] using hh.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply ge_of_tendsto ht
  have hδ : Tendsto (fun δ : ℝ => 48*gain*(ε+δ)) (𝓝[>] 0) (𝓝 (48*gain*ε)) := by
    have hh : Continuous (fun δ : ℝ => 48*gain*(ε+δ)) := by fun_prop
    simpa only [add_zero] using hh.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin,hδ.eventually_lt_const he'] with δ hd hu
  change 0 < δ at hd
  obtain ⟨Ω,_,F,Y',hf,hY,hc⟩ := J.approximate (ε := ε) hi ho hy hm hd
  exact (unrestricted hf hi ho hn (add_pos he hd) hu.le hγ hY
    (fun X hx => (hs X hx).trans (hc X hx))).le

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
