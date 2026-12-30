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

public import Papers.quantum_learning_and_measurement.CombFactorPeak
public import Papers.quantum_learning_and_measurement.CombFactorQuantum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sech-pulse synthesis for arbitrary continuous quantum responses

No spectral-factor input and no pulse-approximation input. A single
sequence of finite apparatuses achieves the prescribed dual cost for
every purified tester. The convergence is uniform both over frequency
for the response and over testers for the charge.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder

variable {P : List Port} {G : Register} {κ : ℝ} {c : Circuit P}

open scoped Matrix.Norms.Elementwise

variable {J : Response P}

/-- Fields of `PhysicalRealization` for sech-pulse synthesis for arbitrary continuous quantum
responses: `uniform`, `charges`, `cost`. -/
structure PhysicalRealization (κ : ℝ) (J : Response P)
    (d : ℕ → Apparatus P) (a : ℝ) : Prop where
  /-- `PhysicalRealization.uniform` has type `TendstoUniformlyOn (fun n => ((d n).response
  κ).top) J.top atTop boundary`. -/
  uniform : TendstoUniformlyOn (fun n => ((d n).response κ).top) J.top atTop boundary
  /-- `PhysicalRealization.charges` in sech-pulse synthesis for arbitrary continuous quantum
  responses. -/
  charges : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ {G} (t : Tester P G),
      |t.charge κ (d n) - dualCost κ t.F J.top| < ε
  /-- `PhysicalRealization.cost` has type `Tendsto (fun n => peak κ (d n)) atTop (𝓝 a)`. -/
  cost : Tendsto (fun n => peak κ (d n)) atTop (𝓝 a)

theorem PhysicalRealization.real_line {a : ℝ} {d : ℕ → Apparatus P}
    (r : PhysicalRealization κ J d a) (hk : 0 < κ) :
    TendstoUniformly (fun n x => ((d n).response κ).top (cayley κ x))
      (fun x => J.top (cayley κ x)) atTop ∧
    Tendsto (fun n => ((d n).response κ).top 1) atTop (𝓝 (J.top 1)) := by
  refine ⟨?_, r.uniform.tendsto_at (mem_boundary.mpr (by simp))⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp r.uniform _ hε] with n hn
  exact fun x => hn _ (mem_boundary.mpr (cayley_norm hk x))

theorem physical_synthesis (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef)
    (hb : BddAbove (allDualValues κ J)) :
    ∃ (d : ℕ → Apparatus P) (a : ℝ), PhysicalRealization κ J d a ∧
      IsLUB (allDualValues κ J) a ∧ IsLUB (individualCosts κ J) a ∧
      IsLeast (attainable κ J) a := by
  obtain ⟨d,a,hd,hu,ht,hc,hr⟩ := quantum_minimum hk ha ho h hj hs hb
  choose w _ hw hq hp using fun n => approximate_circuit hk ha ho (hd n)
    (one_div_pos.mpr (radius_pos n))
  refine ⟨w, a, ⟨?_, ?_, ?_⟩, hr⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hh := half_pos hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hh,
      inv_radius_lim.eventually_lt_const hh] with n hn hn'
    intro z hz
    apply lt_of_le_of_lt (dist_triangle _ ((d n).response.top z) _)
    simpa only [add_halves] using add_lt_add (hn z hz) ((hw n z hz).trans hn')
  · intro ε hε
    have hh := half_pos hε
    filter_upwards [ht _ hh, inv_radius_lim.eventually_lt_const hh] with n hn hn'
    intro G t
    rw [← Real.dist_eq]
    apply lt_of_le_of_lt (dist_triangle _ (t.cost κ (d n)) _)
    rw [Real.dist_eq, Real.dist_eq]
    simpa only [add_halves] using add_lt_add ((hq n t).trans hn') (hn t)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hh := half_pos hε
    filter_upwards [Metric.tendsto_nhds.mp hc _ hh, inv_radius_lim.eventually_lt_const hh] with n
        hn hn'
    apply lt_of_le_of_lt (dist_triangle _ (worstCost κ (d n)) _)
    rw [Real.dist_eq (peak κ (w n))]
    simpa only [add_halves] using add_lt_add ((hp n).trans_lt hn') hn

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
