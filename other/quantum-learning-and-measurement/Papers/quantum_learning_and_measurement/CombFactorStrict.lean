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

public import Papers.quantum_learning_and_measurement.CombFactorStability

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Single-sequence synthesis for strictly positive responses

A single choice of factors at each approximation index suffices for every
tester. The linear cost extends to all tester matrices, and convergence on
the tester set is uniform.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter MeasureTheory
open scoped Matrix Topology

variable {P : List Port} {κ c : ℝ} {J : Response P} {d : ℕ → Circuit P}

open scoped Matrix.Norms.Frobenius in
/-- Fields of `Realization` for single-sequence synthesis for strictly positive responses:
`inner`, `uniform`, `prices`. -/
structure Realization (κ : ℝ) (J : Response P) (d : ℕ → Circuit P) : Prop where
  /-- `Realization.inner` has type `∀ n, (d n).Inner`. -/
  inner : ∀ n, (d n).Inner
  /-- `Realization.uniform` has type `TendstoUniformlyOn (fun n => (d n).response.top) J.top
  atTop boundary`. -/
  uniform : TendstoUniformlyOn (fun n => (d n).response.top) J.top atTop boundary
  /-- `Realization.prices` has type `∀ F ∈ testers P, Tendsto (fun n => price κ (d n).amplitude
  F) atTop`. -/
  prices : ∀ F ∈ testers P, Tendsto (fun n => price κ (d n).amplitude F) atTop
    (𝓝 (dualCost κ F J.top))

section
open scoped Matrix.Norms.Elementwise

theorem Realization.linear (h : Realization κ J d) :
    ∃ A : Sq P ℂ →ₗ[ℝ] ℝ, Set.EqOn A (fun F => dualCost κ F J.top) (testers P) ∧
      ∀ F ∈ Submodule.span ℝ (testers P),
        Tendsto (fun n => price κ (d n).amplitude F) atTop (𝓝 (A F)) :=
  linear_limit (L := fun n => price κ (d n).amplitude) h.prices

theorem Realization.uniform_prices (h : Realization κ J d) :
    TendstoUniformlyOn (fun n F => price κ (d n).amplitude F)
      (fun F => dualCost κ F J.top) atTop (testers P) :=
  uniform_linear_limit (L := fun n => price κ (d n).amplitude) testers_bounded h.prices

end

open scoped Matrix.Norms.Frobenius

theorem Approximation.realizes {K : ℕ → Response P} (h : Approximation κ J K)
    (f : ∀ n, Factors (K n)) (hk : 0 < κ) (hc : 0 < c)
    (hj : ContinuousOn J.top boundary) (hb : ∀ z ∈ boundary, Dominates (J.top z) c)
    (hi : Integrable (fun x => ‖J.top (cayley κ x) - J.top 1‖ ^ 2)) :
    Realization κ J (fun n => (f n).synthesize) := by
  refine ⟨fun n => (f n).inner (h.causal n), ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.uniform ε hε] with n hn
    intro z hz
    rw [Circuit.response_top, ((f n).realize (h.causal n)).2 z (mem_boundary.mp hz)]
    exact hn z hz
  · rintro _ ⟨_, t, rfl⟩
    apply h.optima hk hc hj hb hi t.mem
    intro n
    rw [← ((f n).inner (h.causal n)).price_eq]
    exact (((f n).optimal (h.causal n) hk).2.2 t).2.1

theorem strict_realization (fr : MatrixFejerRiesz) (hk : 0 < κ)
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hc : 0 < c) (hj : ContinuousOn J.top boundary)
    (hb : ∀ z ∈ boundary, Dominates (J.top z) c)
    (hi : Integrable (fun x => ‖J.top (cayley κ x) - J.top 1‖ ^ 2)) :
    ∃ d, Realization κ J d := by
  obtain ⟨K, a⟩ := polynomial_density hk h hc hj hb hi
  let f := fun n => Classical.choice
    (all_factors fr (K n) ha ho (a.causal n) (a.trig n) (a.positive n))
  exact ⟨_, a.realizes f hk hc hj hb hi⟩

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
