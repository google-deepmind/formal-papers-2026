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

public import Papers.quantum_learning_and_measurement.CombFactorDevice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Closure of the physical lower bound

The approximating devices need no continuity at infinity. Instead,
analyticity in the open disk and boundedness provide integrability
for each trial. The target alone is continuous on the compactification.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open MeasureTheory Real
open scoped Matrix.Norms.Elementwise

variable {J : Response P}

theorem Device.score_sub (d : Device P) (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (t : Tester P G) {Z : ℝ → Sq P ℂ} (hz : Admissible Z) :
    score κ t.F (d.response κ).top Z - score κ t.F J.top Z =
      score κ t.F ((d.response κ).top - J.top) Z := by
  have hi := dual_integrable hk t.positive (d.valid.transfer hk).bounded hz
  have he (x : ℝ) : (d.response κ).top (cayley κ x) =
      d.process.active (halfplane κ (cayley κ x)) * (d.process.active (halfplane κ (cayley κ x)))ᴴ
          := by
    rw [response, Process.response_top, d.process.at_edge hk, halfplane_edge hk]
  simp_rw [← he] at hi
  have h (A B X : Sq P ℂ) : dualPoint t.F (A - B) X =
      dualPoint t.F A X - dualPoint t.F B X := by
    simp only [dualPoint, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, trace_sub,
      trace_add, Complex.sub_re, Complex.add_re]
    ring
  simp only [score, Pi.sub_apply, h, integral_sub hi (dualPoint_integrable hk hz t.F hj), sub_div]

theorem device_score_limit (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (t : Tester P G) {Z : ℝ → Sq P ℂ} (hz : Admissible Z)
    {d : ℕ → Device P} (hu : TendstoUniformlyOn (fun n => ((d n).response κ).top) J.top atTop
        boundary) :
    Tendsto (fun n => score κ t.F ((d n).response κ).top Z) atTop (𝓝 (score κ t.F J.top Z)) := by
  let C := (∫ x, envelope (Z x)) * ‖t.F‖ / (2 * π)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < |C| + 1 := by positivity
  let δ := ε / (|C| + 1)
  have hd : 0 < δ := div_pos hε hp
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hd] with n hn
  rw [dist_eq_norm, (d n).score_sub hk hj t hz]
  have hδ : ∀ z ∈ boundary, ‖(((d n).response κ).top - J.top) z‖ ≤ δ := fun z hz => by
    simpa only [Pi.sub_apply, dist_eq_norm'] using (hn z hz).le
  apply (score_bound hk hz t.F hδ).trans_lt
  calc
    C * δ < (|C| + 1) * δ :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_abs_self C) (by linarith)) hd
    _ = ε := mul_div_cancel₀ ε hp.ne'

theorem device_tester_lower (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (t : Tester P G) {d : ℕ → Device P}
    (hu : TendstoUniformlyOn (fun n => ((d n).response κ).top) J.top atTop boundary)
    {E : ℕ → ℝ} {a : ℝ} (he : Tendsto E atTop (𝓝 a))
    (hb : ∀ n, t.spend (d n).process ≤ E n) :
    a ∈ upperBounds (dualValues κ t.F J.top) := by
  rintro _ ⟨Z,hz,rfl⟩
  exact le_of_tendsto_of_tendsto (device_score_limit hk hj t hz hu) he
    (Eventually.of_forall fun n => ((d n).lower hk t ⟨Z,hz,rfl⟩).trans (hb n))

/-- A limiting worst charge in the physical model. Every supremum is
specified by its universal property to avoid treating infinity as zero. -/
def physicalCosts (κ : ℝ) (J : Response P) : Set ℝ :=
  {a | ∃ (d : ℕ → Device P) (E : ℕ → ℝ),
    TendstoUniformlyOn (fun n => ((d n).response κ).top) J.top atTop boundary ∧
    (∀ n, IsLUB (d n).fees (E n)) ∧ Tendsto E atTop (𝓝 a)}

theorem device_lower (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    {a : ℝ} (h : a ∈ physicalCosts κ J) : a ∈ upperBounds (allDualValues κ J) := by
  obtain ⟨d, E, hu, hb, he⟩ := h
  rintro _ ⟨_, ⟨G,t,rfl⟩, hx⟩
  exact device_tester_lower hk hj t hu he (fun n => (hb n).1 ⟨G,t,rfl⟩) hx

theorem unbounded_no_devices (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (h : ¬ BddAbove (allDualValues κ J)) : physicalCosts κ J = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => h ⟨_, device_lower hk hj hx⟩

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
