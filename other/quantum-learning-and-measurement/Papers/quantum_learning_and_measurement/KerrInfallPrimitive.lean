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

public import Papers.quantum_learning_and_measurement.KerrInfallRate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Proper time from the collision radius to the horizon by elementary comparison
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real

/-- `poly` is given by `2/3*r + c*r^2/5 + (2*k*c^2/7)*r^3 + 2*a/r`. -/
def poly (c k a r : ℝ) := 2/3*r + c*r^2/5 + (2*k*c^2/7)*r^3 + 2*a/r

/-- `prim` is given by `Real.sqrt r / Real.sqrt 2 * poly c k a r`. -/
def prim (c k a r : ℝ) := Real.sqrt r / Real.sqrt 2 * poly c k a r

theorem prim_rate (c k a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (prim c k a) (kernel c k a r) r := by
  have hi := hasDerivAt_id' r
  have hp := Real.sqrt_pos.mpr hr
  have h₂ : 0 < Real.sqrt 2 := by positivity
  have ht := (((hi.const_mul (2/3)).add (((hi.pow 2).const_mul c).div_const 5)).add
    ((hi.pow 3).const_mul (2*k*c^2/7))).add ((hasDerivAt_const r (2*a)).div hi hr.ne')
  unfold prim poly
  convert ((hi.sqrt hr.ne').div_const (Real.sqrt 2)).mul ht using 1
  unfold kernel approxRoot
  norm_num
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

theorem primitive_inward (c k a : ℝ) {x : ℝ} (hx : x ∈ Icc 0 atH) :
    HasDerivAt (fun y => -prim c k a (radius y)) (kernel c k a (radius x)) x := by
  have hr := radius_pos (chart_inclusion hx)
  have hd : HasDerivAt radius (-1) x := (hasDerivAt_id' x).const_sub start
  simpa only [Function.comp_def,mul_neg,mul_one,neg_neg] using!
    ((prim_rate c k a hr).comp x hd).neg

/-- `flight` is given by `prim c k a 3800 - prim c k a (horizon spin)`. -/
def flight (c k a : ℝ) := prim c k a 3800 - prim c k a (horizon spin)

theorem proper_interval {u : Momentum} (p : Example u) :
    proper u atH ∈ Icc (flight 0.00000124653 0.25 0.26)
      (flight 0.00000124654 0.4 0.18) := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 atH) : HasDerivAt (proper u) (properRate u x) x :=
    primitive_rate chart_domain (proper_reg p.toDrop).cont (chart_inclusion hx)
  have hp (c k a x : ℝ) (hx : x ∈ Icc 0 atH) := primitive_inward c k a hx
  have hl := elapsed horizon_interior.1.le (hp 0.00000124653 0.25 0.26) hd
    (fun _ hx => (infall_bounds p hx).1)
  have hu := elapsed horizon_interior.1.le hd (hp 0.00000124654 0.4 0.18)
    (fun _ hx => (infall_bounds p hx).2)
  simp only [tau_start,sub_zero,horizon_interior.2.2,show radius 0 = 3800 by norm_num [radius,
      start],
    neg_sub_neg] at hl hu
  exact ⟨hl,hu⟩

end QuantumLearning.Tidal.Flow.Timing


end

end Papers.quantum_learning_and_measurement
