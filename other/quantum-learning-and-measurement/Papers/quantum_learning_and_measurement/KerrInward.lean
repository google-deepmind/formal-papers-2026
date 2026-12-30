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

public import Papers.quantum_learning_and_measurement.KerrStable
public import Papers.quantum_learning_and_measurement.KerrMajorant

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform interior and exterior chart for every allowed breakup
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

/-- Fields of `Drop` for A uniform interior and exterior chart for every allowed breakup: `state`,
`axial`, `positive`, `energy`, `tilt`. -/
structure Drop (u : Momentum) : Prop where
  /-- `Drop.state` has type `Falls u`. -/
  state : Falls u
  /-- `Drop.axial` has type `u.l = 0`. -/
  axial : u.l = 0
  /-- `Drop.positive` has type `0 < u.e`. -/
  positive : 0 < u.e
  /-- `Drop.energy` has type `u.e^2 ∈ Ioo 0.999997 1`. -/
  energy : u.e^2 ∈ Ioo 0.999997 1
  /-- `Drop.tilt` has type `carter u < 1`. -/
  tilt : carter u < 1

theorem daughter_drop {b : ℝ} (h : smallKick b) : Drop (daughter b) :=
  ⟨daughter_state (slow h),(constants_daughter b).2.1,(daughter_permit h).positive,
    daughter_energy h,(kick_iff (slow h)).mpr h⟩

theorem merged_drop : Drop merged := by
  obtain ⟨he,hl,_,hq⟩ := constants_merged
  exact ⟨falls_merged,hl,merged_permit.positive,he ▸ normalized_energy,by rw [hq]; norm_num⟩

/-- `chart` is given by `Ioo (-1) (start-1.6)`. -/
def chart : Set ℝ := Ioo (-1) (start-1.6)
/-- `radius` is given by `start-x`. -/
def radius (x : ℝ) := start-x
/-- `atH` is given by `start - horizon spin`. -/
def atH := start - horizon spin
/-- `factor` is given by `radial spin u.e u.l (carter u) (radius x)`. -/
def factor (u : Momentum) (x : ℝ) := radial spin u.e u.l (carter u) (radius x)

theorem chart_domain : Domain chart :=
  ⟨isOpen_Ioo,convex_Ioo _ _,by norm_num [chart,start]⟩

theorem chart_bounds {x : ℝ} (h : x ∈ chart) : radius x ∈ Ioo 1.6 3801 := by
  unfold chart at h
  unfold radius
  unfold start at *
  constructor <;> linarith [h.1,h.2]

theorem horizon_interior : 0 < atH ∧ atH ∈ chart ∧ radius atH = horizon spin := by
  have h := (horizon_bounds spin).2
  have hl : 1.6 < horizon spin := by
    unfold horizon
    have p := Real.sq_sqrt (show 0 ≤ 1-spin^2 by norm_num [spin])
    have q := Real.sqrt_nonneg (1-spin^2)
    unfold spin at *
    nlinarith
  unfold atH chart radius
  unfold start
  refine ⟨?_,⟨?_,?_⟩,?_⟩ <;> linarith

theorem uniform_margin {u : Momentum} (p : Drop u) {r : ℝ} (hr : r ∈ Ioo 1.6 3801) :
    4/3*r^3 ≤ radial spin u.e u.l (carter u) r := by
  obtain ⟨hl,hu⟩ := hr
  have hp : 0 < r := by linarith
  have hq : 0 ≤ carter u := sq_nonneg _
  have t₁ : 0 ≤ 2*r*(u.l-spin*u.e)^2 := by positivity
  have t₂ := mul_nonneg (show 0 ≤ 2*r-spin^2 by unfold spin; linarith) hq
  have ha : u.l^2+carter u ≤ 1 := by simpa [p.axial] using p.tilt.le
  have t₃ := mul_le_mul_of_nonneg_right ha (sq_nonneg r)
  have u₁ := mul_le_mul_of_nonneg_right (show 0.999997-1 ≤ u.e^2-1 by linarith [p.energy.1])
    (by positivity : 0 ≤ r^4+spin^2*r^2)
  have u₂ := mul_le_mul_of_nonneg_right hu.le (by positivity : 0 ≤ r^3)
  have u₃ := mul_le_mul_of_nonneg_right hl.le (sq_nonneg r)
  unfold radial
  unfold spin at *
  linarith only [u₁,u₂,u₃,t₁,t₂,t₃,sq_nonneg r]

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
