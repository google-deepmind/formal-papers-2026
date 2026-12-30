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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorFubini
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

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


omit [Fintype κ] in
theorem axis_update (f : (κ → ℝ) → ℝ) (x : κ → ℝ) (i : κ) (t : ℝ) :
    axis f (Function.update x i t) i = axis f x i := by
  funext u
  simp [axis,Function.update_idem]

/-- `leave` is given by `∏ j ∈ Finset.univ.erase i, wave h (x j)`. -/
def leave (h : ℝ) (x : κ → ℝ) (i : κ) := ∏ j ∈ Finset.univ.erase i, wave h (x j)

theorem leave_update (h : ℝ) (x : κ → ℝ) (i : κ) (t : ℝ) :
    leave h (Function.update x i t) i = leave h x i := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem root_axis (h : ℝ) (x : κ → ℝ) (i : κ) :
    axis (root h) x i = fun t => wave h t * leave h x i := by
  funext t
  unfold axis root
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
    ← leave_update h x i t]
  rfl

theorem root_axis_deriv (h : ℝ) (x : κ → ℝ) (i : κ) (t : ℝ) :
    HasDerivAt (axis (root h) x i) (partialWave h (Function.update x i t) i) t := by
  change HasDerivAt _ (slope h (Function.update x i t i) * leave h (Function.update x i t) i) _
  rw [root_axis,Function.update_self,leave_update]
  exact (wave_deriv h t).mul_const _

theorem amp_axis_zero (s : Split D d) (q : Coordinates d κ) (hh : 0 < h) (x : κ → ℝ) (i : κ) :
    axis (amp s q h) x i h = 0 ∧ axis (amp s q h) x i (-h) = 0 := by
  have he (t : ℝ) : axis (amp s q h) x i t =
      axis (root h) x i t * axis (cut s q h) x i t := rfl
  simp [he,root_axis,wave_even,wave_zero hh]

variable [Nonempty D]

theorem amp_axis_ac (hs : s.DoublesTrace) (q : Coordinates d κ) (hh : 0 < h)
    (x : κ → ℝ) (i : κ) :
    AbsolutelyContinuousOnInterval (axis (amp s q h) x i) (-h) h := by
  have hw : ContDiff ℝ 1 (axis (root h) x i) := by
    rw [root_axis]
    exact (wave_smooth _).mul contDiff_const
  have hc : LipschitzWith _ (axis (cut s q h) x i) := cut_axis hs hh q x i
  exact hw.contDiffOn.absolutelyContinuousOnInterval.mul
    hc.lipschitzOnWith.absolutelyContinuousOnInterval

theorem amp_axis_deriv (hs : s.DoublesTrace) (q : Coordinates d κ) (hh : 0 < h)
    (x : κ → ℝ) (i : κ) :
    ∀ᵐ t, HasDerivAt (axis (amp s q h) x i)
      (grad s q h (Function.update x i t) i) t := by
  have hc : LipschitzWith _ (axis (cut s q h) x i) := cut_axis hs hh q x i
  filter_upwards [hc.ae_differentiableAt_real] with t ht
  have he : dc s q h (Function.update x i t) i = deriv (axis (cut s q h) x i) t := by
    rw [dc,Function.update_self,axis_update]
  unfold grad
  rw [he]
  exact (root_axis_deriv h x i t).mul ht.hasDerivAt

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
