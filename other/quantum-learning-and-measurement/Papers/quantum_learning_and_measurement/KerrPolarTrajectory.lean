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

public import Papers.quantum_learning_and_measurement.KerrTurningRoot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Analytic phase representation of polar motion in Mino time
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology


/-- `track` is given by `pace (Real.sqrt C) (Real.sqrt (C-A*B))`. -/
def track (A B C : ℝ) := pace (Real.sqrt C) (Real.sqrt (C-A*B))
/-- `ordinate` is given by `Real.sqrt B * Real.sin u`. -/
def ordinate (B u : ℝ) := Real.sqrt B * Real.sin u
/-- `tilt` is given by `Real.sqrt B * (Real.cos u * track A B C u)`. -/
def tilt (A B C u : ℝ) := Real.sqrt B * (Real.cos u * track A B C u)
variable {A B C l q x T : ℝ}

theorem track_square (h : 0 ≤ C) (b : 0 ≤ C - A * B) (u : ℝ) :
    track A B C u ^ 2 = C-A*B*Real.sin u^2 := by
  rw [track,pace_square, Real.sq_sqrt h,Real.sq_sqrt b,Real.cos_sq']
  ring

theorem ordinate_square (h : 0 ≤ B) (u : ℝ) :
    ordinate B u ^ 2 = B * Real.sin u ^ 2 := by
  rw [ordinate,mul_pow,Real.sq_sqrt h]

theorem polar_rate (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ C - A * B)
    (hf : ∀ u, polar A l q u = (B - u) * (C - A * u)) (u : ℝ) :
    tilt A B C u ^ 2 = polar A l q (ordinate B u ^ 2) := by
  rw [hf, ordinate_square hb,tilt,mul_pow,Real.sq_sqrt hb,mul_pow,track_square hc hd,Real.cos_sq']
  ring

theorem reach_value (hb : 0 < B) (hx : x ^ 2 ≤ B) : ∃ u, ordinate B u = x := by
  have h := Real.sqrt_pos.mpr hb
  have b := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_sq_eq_abs,abs_le] at b
  refine ⟨Real.arcsin (x / Real.sqrt B),?_⟩
  rw [ordinate,Real.sin_arcsin ((le_div_iff₀ h).mpr (by simpa using b.1))
    ((div_le_iff₀ h).mpr (by simpa using b.2)),mul_div_cancel₀ _ h.ne']

/-- Fields of `PolarArc` for analytic phase representation of polar motion in Mino time:
`position`, `velocity`, `extent`, `deriv`, `carter`. -/
structure PolarArc (A l q T x w : ℝ) (z v : ℝ → ℝ) : Prop where
  /-- `PolarArc.position` has type `z 0 = x`. -/
  position : z 0 = x
  /-- `PolarArc.velocity` has type `v 0 = w`. -/
  velocity : v 0 = w
  /-- `PolarArc.extent` has type `∀ t ∈ Ioo (-T) T, z t ^ 2 ≤ 1`. -/
  extent : ∀ t ∈ Ioo (-T) T, z t ^ 2 ≤ 1
  /-- `PolarArc.deriv` has type `∀ t ∈ Ioo (-T) T, HasDerivAt z (v t) t`. -/
  deriv : ∀ t ∈ Ioo (-T) T, HasDerivAt z (v t) t
  /-- `PolarArc.carter` has type `∀ t ∈ Ioo (-T) T, v t ^ 2 = polar A l q (z t ^ 2)`. -/
  carter : ∀ t ∈ Ioo (-T) T, v t ^ 2 = polar A l q (z t ^ 2)

theorem polar_path (hb : B ∈ Ioc (0 : ℝ) 1) (hc : 0 ≤ C) (hd : 0 ≤ C - A * B)
    (hf : ∀ u, polar A l q u = (B - u) * (C - A * u)) (ht : 0 < T) (u : ℝ) :
    ∃ z v, PolarArc A l q T (ordinate B u) (tilt A B C u) z v := by
  obtain ⟨f,g,p⟩ := phase_solution (Real.sqrt C) (Real.sqrt (C-A*B)) u ht
  refine ⟨fun t => ordinate B (f t), fun t => tilt A B C (f t),
    ⟨by simp [g], by simp [g],?_,?_,?_⟩⟩
  · intro t _
    rw [ordinate_square hb.1.le]
    exact (mul_le_of_le_one_right hb.1.le (Real.sin_sq_le_one _)).trans hb.2
  · intro t h
    exact ((p t h).sin).const_mul _
  · exact fun t _ => polar_rate hb.1.le hc hd hf (f t)

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
