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

public import Papers.quantum_learning_and_measurement.CombFactorMix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous synthesis of continuous causal responses

A diagonal choice approximates the regularized Choi matrix uniformly in
frequency and the regularized cost uniformly over testers. Convergence
of the original costs then follows first pointwise, then uniformly.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter
open scoped Matrix Matrix.Norms.Frobenius Topology ComplexOrder

variable {P : List Port} {κ : ℝ} {J : Response P} {K : ℕ → Response P}

theorem Realization.choose {d : ℕ → Circuit P} (h : Realization κ J d) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Circuit P, c.Inner ∧
      (∀ z ∈ boundary, dist (J.top z) (c.response.top z) < ε) ∧
      ∀ F ∈ testers P, dist (dualCost κ F J.top) (price κ c.amplitude F) < ε := by
  obtain ⟨n, hn, hp⟩ := ((Metric.tendstoUniformlyOn_iff.mp h.uniform ε hε).and
    (Metric.tendstoUniformlyOn_iff.mp h.uniform_prices ε hε)).exists
  exact ⟨d n, h.inner n, hn, hp⟩

theorem diagonal {D : ℕ → ℕ → Circuit P}
    (h : ∀ n, Realization κ (K n) (D n))
    (hu : TendstoUniformlyOn (fun n => (K n).top) J.top atTop boundary)
    (hp : ∀ F ∈ testers P, Tendsto (fun n => dualCost κ F (K n).top) atTop
      (𝓝 (dualCost κ F J.top))) :
    ∃ d, Realization κ J d := by
  choose d hd hu' hp' using fun n => (h n).choose (one_div_pos.mpr (radius_pos n))
  refine ⟨d, hd, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hh := half_pos hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hh,
      inv_radius_lim.eventually_lt_const hh] with n hn hn'
    intro z hz
    apply lt_of_le_of_lt (dist_triangle _ ((K n).top z) _)
    simpa only [add_halves] using add_lt_add (hn z hz) ((hu' n z hz).trans hn')
  · intro F hf
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hh := half_pos hε
    filter_upwards [Metric.tendsto_nhds.mp (hp F hf) _ hh,
      inv_radius_lim.eventually_lt_const hh] with n hn hn'
    apply lt_of_le_of_lt (dist_triangle _ (dualCost κ F (K n).top) _)
    rw [dist_comm _ (dualCost κ F (K n).top)]
    simpa only [add_halves] using add_lt_add ((hp' n F hf).trans hn') hn

theorem continuous_realization (fr : MatrixFejerRiesz)
    (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef)
    (hb : ∀ F ∈ testers P, BddAbove (dualValues κ F J.top)) :
    ∃ d, Realization κ J d := by
  obtain ⟨K, hr⟩ := regularize ho h
  choose D hd using hr.realize_each fr hk ha ho hj hs hb
  exact diagonal hd (hr.uniform hj) (fun F hf => hr.optima hk ho hj hf (hb F hf))

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
