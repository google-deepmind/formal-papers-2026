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

public import Papers.quantum_learning_and_measurement.CombFactorJoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Displacement estimate without a reference on inaccessible inputs

The scalar readout is bounded by one on the edge, hence throughout
the physical half-plane. Its energy inequality then forces convergence
to one along the positive real ray.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open MeasureTheory Real

theorem regular_radial {f : ℂ → ℂ} {E : ℝ} (h : Regular f)
    (he : ∀ x, ‖f (edge x)‖ ≤ 1) (hb : ∀ y : ℝ, 0 < y → y * (1 - (f y).re) ≤ E) :
    Tendsto (fun y : ℝ => f y) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop (2 * E / ε^2)] with y hy hε'
  have hn := h.axis_bound he (show 0 ≤ (y : ℂ).re from hy.le)
  have hq : ‖f y - 1‖^2 = ‖f y‖^2 + 1 - 2 * (f y).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hd : ‖f y - 1‖^2 ≤ 2 * (1 - (f y).re) := by
    nlinarith only [hq, hn, norm_nonneg (f y)]
  have hs : ‖f y - 1‖^2 < ε^2 := by
    apply lt_of_mul_lt_mul_left _ hy.le
    linarith only [mul_le_mul_of_nonneg_left hd hy.le, hb y hy,
      (div_lt_iff₀ (sq_pos_of_pos hε)).mp hε']
  rw [dist_eq_norm]
  nlinarith only [hs,hε]

variable {d : Process P R}

theorem Process.Legal.readout (h : d.Legal) (t : Tester P G) :
    Readout (fun _ : Unit => t.observation d) (fun _ => 1) (t.spend d) := by
  refine ⟨fun _ => h.observation t, fun _ => ?_, ?_⟩
  · rw [Complex.ofReal_one]
    exact regular_radial (h.observation t) (h.observation_le t) (h.budget t)
  · intro y hy
    rw [Fintype.sum_unique]
    exact h.budget t y hy

theorem Process.Legal.displacement (h : d.Legal) (t : Tester P G) :
    Integrable (fun x => weight t.F (d.active (edge x) - d.rest)) ∧
      (∫ x, weight t.F (d.active (edge x) - d.rest)) ≤ 2 * π * t.spend d := by
  obtain ⟨hi,hl⟩ := Band.quadratic_full (h.readout t) (h.observation_le t)
  have he (x : ℝ) : weight t.F (d.active (edge x) - d.rest) =
      2 * (1 - (t.observation d (edge x)).re) := by
    rw [weight_sub t.positive, (h.norms t).1 x, (h.norms t).2, Tester.observation]
    ring
  simp_rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  linarith only [hl]

theorem Process.Legal.lower (h : d.Legal) (hk : 0 < κ) (t : Tester P G) :
    t.spend d ∈ upperBounds (dualValues κ t.F (d.response κ).top) := by
  let V := fun z => d.active (halfplane κ z)
  have he (x : ℝ) : V (cayley κ x) = d.active (edge x) := by unfold V; rw [halfplane_edge hk]
  have hj (x : ℝ) : V (cayley κ x) * (V (cayley κ x))ᴴ = (d.response κ).top (cayley κ x) := by
    rw [Process.response_top, d.at_edge hk, he]
  obtain ⟨hi,hc⟩ := h.displacement t
  simp_rw [← he] at hi hc
  have hb := converse hk t.positive (h.transfer hk) d.rest hi hj
  intro a ha
  apply (hb ha).trans
  change (∫ x, weight t.F (V (cayley κ x) - d.rest)) / (2 * π) ≤ t.spend d
  rw [div_le_iff₀ (by positivity : 0 < 2 * π), mul_comm (t.spend d)]
  exact hc

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
