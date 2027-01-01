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

public import Papers.quantum_learning_and_measurement.DustFieldRadial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relative position, velocity and acceleration in three dimensions
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


/-- Abbreviation for `Fin 3 → ℝ → ℝ`. -/
abbrev XYZ := Fin 3 → ℝ → ℝ

/-- `sqDist` is given by `∑ i, r i t ^ 2`. -/
def sqDist (r : XYZ) (t : ℝ) := ∑ i, r i t ^ 2
/-- `radial` is given by `∑ i, r i t * u i t`. -/
def radial (r u : XYZ) (t : ℝ) := ∑ i, r i t * u i t
/-- `radialRate` is given by `∑ i, (u i t ^ 2 + r i t * a i t)`. -/
def radialRate (r u a : XYZ) (t : ℝ) := ∑ i, (u i t ^ 2 + r i t * a i t)

/-- `Moves` is given by `∀ i, HasDerivAt (r i) (v i t) t`. -/
def Moves (r v : XYZ) (t : ℝ) := ∀ i, HasDerivAt (r i) (v i t) t

variable {r u a : XYZ} {t : ℝ}

theorem relative {x y v w : XYZ} (h : Moves x v t) (g : Moves y w t) :
    Moves (x-y) (v-w) t := fun i => (h i).sub (g i)

theorem distance_rate (h : Moves r u t) :
    HasDerivAt (sqDist r) (2*radial r u t) t := by
  have he : 2*radial r u t = ∑ i, (u i t * r i t + r i t * u i t) := by
    unfold radial
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [he]
  unfold sqDist
  simp only [pow_two]
  exact HasDerivAt.fun_sum (fun i _ => (h i).fun_mul (h i))

theorem radial_rate (h : Moves r u t) (g : Moves u a t) :
    HasDerivAt (radial r u) (radialRate r u a t) t := by
  unfold radialRate radial
  simp only [pow_two]
  exact HasDerivAt.fun_sum (fun i _ => (h i).fun_mul (g i))

theorem distance_pos (h : ∃ i, r i t ≠ 0) :
    0 < sqDist r t := by
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem distance_laws (h : Moves r u t) (g : Moves u a t) (hne : ∃ i, r i t ≠ 0) :
    HasDerivAt (inverseCube (sqDist r)) (inverseRate (sqDist r) (radial r u) t) t ∧
    HasDerivAt (inverseRate (sqDist r) (radial r u))
      (inverseCurvature (sqDist r) (radial r u) (radialRate r u a) t) t :=
  ⟨rate_cube (distance_rate h) (distance_pos hne),
    curve_cube (distance_rate h) (radial_rate h g) (distance_pos hne)⟩

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
