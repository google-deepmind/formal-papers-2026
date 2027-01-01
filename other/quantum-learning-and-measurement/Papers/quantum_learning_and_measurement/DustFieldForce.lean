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

public import Papers.quantum_learning_and_measurement.DustFieldDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The Newtonian acceleration and its first two derivatives
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


/-- `force` is given by `fun i t => m*(r i t*inverseCube (sqDist r) t)`. -/
def force (m : ℝ) (r : XYZ) : XYZ :=
  fun i t => m*(r i t*inverseCube (sqDist r) t)
/-- `jerk` is given by `fun i t => m*(u i t*inverseCube (sqDist r) t + r i t*inverseRate (sqDist
r) (radial r u) t)`. -/
def jerk (m : ℝ) (r u : XYZ) : XYZ :=
  fun i t => m*(u i t*inverseCube (sqDist r) t +
    r i t*inverseRate (sqDist r) (radial r u) t)
/-- `snap` is given by `fun i t => m*(a i t*inverseCube (sqDist r) t + 2*u i t*inverseRate (sqDist
r) (radial r u) t + r i t*inverseCurvature (sqDist r) (radial r u) (radialRate r u a) t)`. -/
def snap (m : ℝ) (r u a : XYZ) : XYZ :=
  fun i t => m*(a i t*inverseCube (sqDist r) t +
    2*u i t*inverseRate (sqDist r) (radial r u) t +
    r i t*inverseCurvature (sqDist r) (radial r u) (radialRate r u a) t)

variable {r u a : XYZ} {t : ℝ}

theorem force_laws (m : ℝ) (h : Moves r u t) (g : Moves u a t) (hne : ∃ i, r i t ≠ 0) :
    Moves (force m r) (jerk m r u) t ∧ Moves (jerk m r u) (snap m r u a) t := by
  obtain ⟨hp,hq⟩ := distance_laws h g hne
  constructor
  · intro i
    exact ((h i).fun_mul hp).const_mul m
  · intro i
    convert (((g i).fun_mul hp).fun_add ((h i).fun_mul hq)).const_mul m using 1
    · rfl
    · unfold snap
      ring

/-- `alpha` is given by `radial r u t / sqDist r t`. -/
def alpha (r u : XYZ) (t : ℝ) := radial r u t / sqDist r t
/-- `beta` is given by `radialRate r u a t / sqDist r t`. -/
def beta (r u a : XYZ) (t : ℝ) := radialRate r u a t / sqDist r t

theorem factored_rates (hne : ∃ i, r i t ≠ 0) (u a : XYZ) :
    inverseRate (sqDist r) (radial r u) t =
      -3 * alpha r u t * inverseCube (sqDist r) t ∧
    inverseCurvature (sqDist r) (radial r u) (radialRate r u a) t =
      (15*(alpha r u t)^2 - 3*beta r u a t) * inverseCube (sqDist r) t := by
  have hp := distance_pos hne
  have eq := Real.sq_sqrt hp.le
  have hq := Real.sqrt_pos.mpr hp
  unfold inverseRate inverseCurvature inverseCube alpha beta
  constructor
  · field_simp
    rw [eq]
  · field_simp
    rw [show (Real.sqrt (sqDist r t))^4 = (sqDist r t)^2 by
      rw [show 4 = 2*2 by decide,pow_mul,eq],eq]
    ring

theorem implemented_form (m : ℝ) (u a : XYZ) (hne : ∃ i, r i t ≠ 0) (i : Fin 3) :
    jerk m r u i t =
      m*inverseCube (sqDist r) t*(u i t - 3*alpha r u t*r i t) ∧
    snap m r u a i t =
      m*inverseCube (sqDist r) t*(a i t - 6*alpha r u t*u i t +
        (15*(alpha r u t)^2 - 3*beta r u a t)*r i t) := by
  obtain ⟨hx,hy⟩ := factored_rates hne u a
  unfold jerk snap
  rw [hx,hy]
  constructor <;> ring

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
