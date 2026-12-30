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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}


variable [Nonempty D] {f : (κ → ℝ) → ℝ}

theorem boundary_integral (hs : s.DoublesTrace) (q : Coordinates d κ) (hh : 0 < h)
    (hf : ContDiff ℝ 1 f) (i : κ) (a : ℝ) (x : κ → ℝ) :
    (∫ t in Icc (-h) h, moment s q h f i a (Function.update x i t) -
      amp s q h (Function.update x i t)^2 * f (Function.update x i t)) = 0 := by
  let g := fun u => (a - u) * (axis (amp s q h) x i u ^ 2 * axis f x i u)
  have h₁ : ContDiff ℝ 1 (axis f x i) := hf.comp (contDiff_update 1 x i)
  have h₂ : ContDiff ℝ 1 (fun u : ℝ => a-u) := contDiff_const.sub contDiff_id
  have h₃ := amp_axis_ac hs q hh x i
  have h₄ : AbsolutelyContinuousOnInterval g (-h) h := by
    unfold g
    simp only [sq]
    exact h₂.contDiffOn.absolutelyContinuousOnInterval.mul
      ((h₃.mul h₃).mul h₁.contDiffOn.absolutelyContinuousOnInterval)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self hh.le)]
  trans (∫ t in (-h)..h, deriv g t)
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [score_axis hs q hh hf i x] with t ht _
    have he : deriv g t =
        -1 * (axis (amp s q h) x i t ^ 2 * axis f x i t) +
          (a - t) * scoreMass s q h f i (Function.update x i t) :=
      (((hasDerivAt_id' t).const_sub a).fun_mul ht).deriv
    rw [he,moment,Function.update_self]
    unfold axis
    ring
  · rw [h₄.integral_deriv_eq_sub]
    obtain ⟨hr,hl⟩ := amp_axis_zero s q hh x i
    simp [g,hr,hl]

theorem integration_by_parts (hs : s.DoublesTrace) (q : Coordinates d κ) (hh : 0 < h)
    (hf : ContDiff ℝ 1 f) (i : κ) (a : ℝ) :
    (∫ x in box κ h, moment s q h f i a x) = ∫ x in box κ h, amp s q h x ^ 2 * f x := by
  have hi : IntegrableOn (fun x => amp s q h x ^ 2 * f x) (box κ h) :=
    (((amp_cont s q h).pow 2).mul hf.continuous).continuousOn.integrableOn_Icc
  have hj := moment_integrable hs q hh hf i a
  rw [← sub_eq_zero,← integral_sub hj hi]
  exact coordinate_zero i (hj.sub hi) (boundary_integral hs q hh hf i a)

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
