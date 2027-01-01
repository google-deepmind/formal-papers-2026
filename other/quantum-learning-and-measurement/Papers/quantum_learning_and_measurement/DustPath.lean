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

public import Papers.quantum_learning_and_measurement.DustVolterra
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Existence of a trajectory from a contraction on continuous relative positions
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set
open scoped NNReal

/-- Fields of `Small` for existence of a trajectory from a contraction on continuous relative
positions: `duration`, `bound`, `field`, `size`, `small`. -/
structure Small (E : ℝ → ℂ) (T A : ℝ) : Prop where
  /-- `Small.duration` has type `0 ≤ T`. -/
  duration : 0 ≤ T
  /-- `Small.bound` has type `0 ≤ A`. -/
  bound : 0 ≤ A
  /-- `Small.field` has type `Continuous E`. -/
  field : Continuous E
  /-- `Small.size` has type `∀ t ∈ Icc 0 T, ‖E t‖ ≤ A`. -/
  size : ∀ t ∈ Icc 0 T, ‖E t‖ ≤ A
  /-- `Small.small` has type `T^2*A < 1`. -/
  small : T^2*A < 1

variable {E : ℝ → ℂ} {T A : ℝ}

/-- Abbreviation for `C(Icc 0 T, ℂ)`. -/
abbrev Paths (T : ℝ) := C(Icc 0 T, ℂ)

/-- `liftPath` is given by `x (projIcc _ _ hT s)`. -/
def liftPath (hT : 0 ≤ T) (x : Paths T) (s : ℝ) := x (projIcc _ _ hT s)

theorem lift_continuous (hT : 0 ≤ T) (x : Paths T) : Continuous (liftPath hT x) :=
  x.continuous.comp continuous_projIcc

theorem lift_inside (hT : 0 ≤ T) (x : Paths T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    liftPath hT x s = x ⟨s,hs⟩ := by rw [liftPath,projIcc_of_mem hT hs]

/-- `Small.advance` has type `Paths T` in existence of a trajectory from a contraction on
continuous relative positions. -/
def Small.advance (h : Small E T A) (b : ℂ) (x : Paths T) : Paths T where
  toFun s := b + evolve E (liftPath h.duration x) s
  continuous_toFun := by
    have hc : Continuous (evolve E (liftPath h.duration x)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (evolve_deriv h.field (lift_continuous h.duration x) t).continuousAt
    exact continuous_const.add (hc.comp continuous_subtypeVal)

theorem Small.contraction (h : Small E T A) (b : ℂ) :
    ContractingWith (⟨T^2*A,mul_nonneg (sq_nonneg _) h.bound⟩ : ℝ≥0) (h.advance b) := by
  refine ⟨NNReal.coe_lt_one.mp h.small,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  refine (ContinuousMap.dist_le (C := T^2*A*dist x y)
    (mul_nonneg (mul_nonneg (sq_nonneg _) h.bound) dist_nonneg)).mpr ?_
  intro t
  change dist (b + evolve E (liftPath h.duration x) t)
      (b + evolve E (liftPath h.duration y) t) ≤ (T^2*A)*dist x y
  rw [dist_add_left,dist_eq_norm]
  refine evolve_distance h.bound dist_nonneg h.field h.size
    (lift_continuous _ _).continuousOn (lift_continuous _ _).continuousOn ?_ t.property
  intro s _
  rw [← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist (projIcc _ _ h.duration s)

theorem Small.from_rest (h : Small E T A) (b : ℂ) :
    ∃ x v, Trajectory vacuum E T x v ∧ x 0 = b ∧ v 0 = 0 := by
  obtain ⟨z,hz⟩ : ∃ z, h.advance b z = z :=
    ⟨_,(h.contraction b).fixedPoint_isFixedPt⟩
  let y := liftPath h.duration z
  let x := fun s => b + evolve E y s
  let v := impulse (forcing E y)
  have hy : Continuous y := lift_continuous _ _
  have he : EqOn x y (Icc 0 T) := by
    intro s hs
    exact (congrArg (fun f : Paths T => f ⟨s,hs⟩) hz).trans (lift_inside _ z hs).symm
  refine ⟨x,v,⟨fun s _ => (evolve_deriv h.field hy s).const_add b,fun s hs => ?_⟩,?_,?_⟩
  · rw [he hs,vacuum,zero_add]
    exact impulse_deriv (forcing_continuous h.field hy) s
  · simp [x,evolve,shear]
  · simp [v,impulse]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
