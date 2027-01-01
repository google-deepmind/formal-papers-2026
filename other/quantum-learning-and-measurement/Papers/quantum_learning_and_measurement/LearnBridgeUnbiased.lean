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

public import Papers.quantum_learning_and_measurement.LearnBridgeAngularMGF
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Unbiasedness of the exact unit-direction estimator
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory Filter
open scoped Topology

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {i t : ℕ} {s : ℝ} {Q ρ : Mat D} {v : Vec D}

theorem centered_tangent {m V : ℝ}
    (h : ∀ s : ℝ, |s| ≤ 1/4 → 1 + s*m ≤ Real.exp (16*s^2*V)) : m = 0 := by
  let f := fun s : ℝ => Real.exp (16*s^2*V) - (1 + s*m)
  have hm : IsLocalMin f 0 := by
    have he : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ 1/4 := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show (0:ℝ) < 1/4 by norm_num)] with s hs
      exact (show |s| < 1/4 by simpa [Metric.mem_ball, Real.dist_eq] using hs).le
    apply he.mono
    intro s hs
    change f 0 ≤ f s
    have hf : f 0 = 0 := by simp [f]
    rw [hf]
    exact sub_nonneg.mpr (h s hs)
  have hd := ((((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul 16).mul_const V).exp.sub
    (((hasDerivAt_id' (0:ℝ)).mul_const m).const_add 1)
  simpa using hm.hasDerivAt_eq_zero hd

/-- `angularFirst` is given by `∑ i ∈ range t, ∫ u, mass Q (angularReport t i u) * angularWeight t
i ρ u ∂surface D i`. -/
def angularFirst (t : ℕ) (Q ρ : Mat D) :=
  ∑ i ∈ range t, ∫ u, mass Q (angularReport t i u) * angularWeight t i ρ u ∂surface D i

theorem angular_first_int (t i : ℕ) (Q ρ : Mat D) :
    Integrable (fun u => mass Q (angularReport t i u) * angularWeight t i ρ u)
      (surface D i) := by
  have h : Continuous (fun u => mass Q (angularReport t i u)) :=
    (Lower.pairL Q).continuous.comp (angularReport_continuous D t i)
  exact compact_int (h.mul (angularWeight_continuous t i ρ))

theorem angular_tangent (t i : ℕ) (Q : Mat D) (hρ : Mixed ρ) (s : ℝ) :
    (1 - s * t * mass Q ρ) * (∫ u, angularWeight t i ρ u ∂surface D i) +
    s * (∫ u, mass Q (angularReport t i u) * angularWeight t i ρ u ∂surface D i) ≤
    ∫ u, Real.exp (s * angularScore t i Q ρ u) * angularWeight t i ρ u ∂surface D i := by
  rw [← integral_const_mul, ← integral_const_mul s, ← integral_add
    ((compact_int (angularWeight_continuous t i ρ)).const_mul _)
    ((angular_first_int t i Q ρ).const_mul _)]
  apply integral_mono
    (((compact_int (angularWeight_continuous t i ρ)).const_mul _).add
      ((angular_first_int t i Q ρ).const_mul _)) (angular_exp_integrable _ _ _ _ _)
  intro u
  simp only [Pi.add_apply]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (s * angularScore t i Q ρ u)) (angularWeight_nonneg t i hρ u))
  unfold angularScore
  exact le_of_eq (by ring)

theorem unbiased_angle (ht : 0 < t) (hρ : Mixed ρ) (hv : ‖v‖ = 1) :
    angularFirst t (ray v) ρ = t * mass (ray v) ρ := by
  apply sub_eq_zero.mp
  apply centered_tangent (V := Real.sqrt t + t * mass (ray v) ρ)
  intro s hs
  refine le_trans ?_ (angular_mgf ht hρ hv hs)
  have h := sum_le_sum (s := range t) fun i _ => angular_tangent t i (ray v) hρ s
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, angularWeight_sum ht hρ] at h
  apply le_trans _ h
  unfold angularFirst
  exact le_of_eq (by ring)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
