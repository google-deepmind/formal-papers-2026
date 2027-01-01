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

public import Papers.quantum_learning_and_measurement.KerrMinoDomain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The same proper time parametrizes both separated equations
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology

variable {a R e l q x t : ℝ} {s : Set ℝ} {z : ℝ → ℝ}

/-- `flattening` is given by `a^2*(1-e^2)`. -/
def flattening (a e : ℝ) := a^2*(1-e^2)

/-- Fields of `Data` for the same proper time parametrizes both separated equations: `latitude`,
`physical`, `angular`. -/
structure Data (a e l q x w : ℝ) : Prop where
  /-- `Data.latitude` has type `x^2 ≤ 1`. -/
  latitude : x^2 ≤ 1
  /-- `Data.physical` has type `flattening a e * x^2 ≤ q`. -/
  physical : flattening a e * x^2 ≤ q
  /-- `Data.angular` has type `w^2 = polar (flattening a e) l q (x^2)`. -/
  angular : w^2 = polar (flattening a e) l q (x^2)

/-- `distanceAngle` is given by `y ∘ minoClock a R e l q`. -/
def distanceAngle (a R e l q : ℝ) (y : ℝ → ℝ) := y ∘ minoClock a R e l q

theorem angular_chart {w : ℝ} (p : Permit a R e l q) (u : Data a e l q x w) :
    ∃ (s : Set ℝ) (y v : ℝ → ℝ), Interval a R e l q s ∧ ContinuousOn (distanceAngle a R e l q y) s ∧
      (∀ j ∈ s, (distanceAngle a R e l q y j)^2 ≤ 1) ∧
      (∀ j ∈ s, HasDerivAt (distanceAngle a R e l q y)
        (v (minoClock a R e l q j) * minoRate a R e l q j) j) ∧
      (∀ j ∈ s, v (minoClock a R e l q j)^2 =
        polar (flattening a e) l q ((distanceAngle a R e l q y j)^2)) ∧
      distanceAngle a R e l q y 0 = x ∧ v 0 = w := by
  obtain ⟨ht,s,d,m⟩ := common_chart p
  obtain ⟨y,v,h⟩ := latitude_exists u.latitude p.carter u.physical u.angular ht
  have der (j : ℝ) (hj : j ∈ s) : HasDerivAt (distanceAngle a R e l q y)
      (v (minoClock a R e l q j) * minoRate a R e l q j) j :=
    (h.deriv _ (m hj)).comp j (primitive_rate d.toDomain (mino_ok d).cont hj)
  refine ⟨s,y,v,d,continuousOn_of_forall_continuousAt (fun j hj => (der j hj).continuousAt),
    fun j hj => h.extent _ (m hj), der,fun j hj => h.carter _ (m hj),?_,h.velocity⟩
  simp only [distanceAngle,Function.comp_apply,minoClock,prim_zero,h.position]

theorem angular_proper (d : Interval a R e l q s) (c : ContinuousOn z s)
    (hx : path s a R e l q z t ∈ s) (g : elapsed a R e l q z (path s a R e l q z t) = t)
    {w : ℝ} (hv : HasDerivAt z (w * minoRate a R e l q (path s a R e l q z t))
      (path s a R e l q z t)) :
    HasDerivAt (z ∘ path s a R e l q z) (w / sigma a R e l q s z t) t := by
  have h := hv.comp t (clock_deriv d c hx g)
  have m := ((mino_ok d).pos _ hx).ne'
  have k := (weight_pos d z hx).ne'
  unfold sigma
  convert h using 1
  unfold lapse
  field_simp

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
