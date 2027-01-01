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

public import Papers.quantum_learning_and_measurement.CombFactorRestricted
public import Papers.quantum_learning_and_measurement.CombFactorMinimum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform limits of protocols with reachable references

Only the terminal response and the charges need converge. The private
memory dimensions may vary freely along the sequence.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open MeasureTheory Real
open scoped Matrix.Norms.Elementwise

variable {J : Response P}

/-- Fields of `Protocol` for uniform limits of protocols with reachable references: `memory`,
`process`, `legal`. -/
structure Protocol (P : List Port) where
  /-- `Protocol.memory` has type `Register`. -/
  memory : Register
  /-- `Protocol.process` has type `Process P memory`. -/
  process : Process P memory
  /-- `Protocol.legal` has type `process.Legal`. -/
  legal : process.Legal

/-- `Protocol.response` is given by `d.process.response κ`. -/
def Protocol.response (d : Protocol P) (κ : ℝ) : Response P := d.process.response κ

/-- `Protocol.fees` is given by `{a | ∃ (G : Register) (t : Tester P G), t.spend d.process = a}`.
-/
def Protocol.fees (d : Protocol P) : Set ℝ :=
  {a | ∃ (G : Register) (t : Tester P G), t.spend d.process = a}

theorem Protocol.lower (d : Protocol P) (hk : 0 < κ) (t : Tester P G) :
    t.spend d.process ∈ upperBounds (dualValues κ t.F (d.response κ).top) :=
  d.legal.lower hk t

/-- `Device.protocol` is given by `⟨_, d.process, d.physical.legal⟩`. -/
def Device.protocol (d : Device P) : Protocol P := ⟨_, d.process, d.physical.legal⟩

theorem Protocol.score_sub (d : Protocol P) (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (t : Tester P G) {Z : ℝ → Sq P ℂ} (hz : Admissible Z) :
    score κ t.F (d.response κ).top Z - score κ t.F J.top Z =
      score κ t.F ((d.response κ).top - J.top) Z := by
  have hi := dual_integrable hk t.positive (d.legal.transfer hk).bounded hz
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

theorem protocol_score_limit (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (t : Tester P G) {Z : ℝ → Sq P ℂ} (hz : Admissible Z)
    {d : ℕ → Protocol P} (hu : TendstoUniformlyOn (fun n => ((d n).response κ).top) J.top atTop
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

theorem protocol_tester_lower (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (t : Tester P G) {d : ℕ → Protocol P}
    (hu : TendstoUniformlyOn (fun n => ((d n).response κ).top) J.top atTop boundary)
    {E : ℕ → ℝ} {a : ℝ} (he : Tendsto E atTop (𝓝 a))
    (hb : ∀ n, t.spend (d n).process ≤ E n) :
    a ∈ upperBounds (dualValues κ t.F J.top) := by
  rintro _ ⟨Z,hz,rfl⟩
  exact le_of_tendsto_of_tendsto (protocol_score_limit hk hj t hz hu) he
    (Eventually.of_forall fun n => ((d n).lower hk t ⟨Z,hz,rfl⟩).trans (hb n))

/-- A limiting worst charge in the physical model. Every supremum is
specified by its universal property to avoid treating infinity as zero. -/
def protocolCosts (κ : ℝ) (J : Response P) : Set ℝ :=
  {a | ∃ (d : ℕ → Protocol P) (E : ℕ → ℝ),
    TendstoUniformlyOn (fun n => ((d n).response κ).top) J.top atTop boundary ∧
    (∀ n, IsLUB (d n).fees (E n)) ∧ Tendsto E atTop (𝓝 a)}

theorem protocol_lower (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    {a : ℝ} (h : a ∈ protocolCosts κ J) : a ∈ upperBounds (allDualValues κ J) := by
  obtain ⟨d, E, hu, hb, he⟩ := h
  rintro _ ⟨_, ⟨G,t,rfl⟩, hx⟩
  exact protocol_tester_lower hk hj t hu he (fun n => (hb n).1 ⟨G,t,rfl⟩) hx

theorem unbounded_no_protocols (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (h : ¬ BddAbove (allDualValues κ J)) : protocolCosts κ J = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => h ⟨_, protocol_lower hk hj hx⟩

theorem physical_subset_protocol : physicalCosts κ J ⊆ protocolCosts κ J := by
  rintro _ ⟨d,E,hu,hb,he⟩
  exact ⟨fun n => (d n).protocol, E, hu, hb, he⟩

/-- `protocolCharges` is given by `{a | ∃ d : ℕ → Protocol P, TendstoUniformlyOn (fun n => ((d
n).response κ).top) J.top atTop boundary ∧ Tendsto (fun n => t.spend (d n).process) atTop (𝓝 a)}`.
-/
def protocolCharges (κ : ℝ) (J : Response P) (t : Tester P G) : Set ℝ :=
  {a | ∃ d : ℕ → Protocol P,
    TendstoUniformlyOn (fun n => ((d n).response κ).top) J.top atTop boundary ∧
    Tendsto (fun n => t.spend (d n).process) atTop (𝓝 a)}

theorem physicalCharges_subset {t : Tester P G} :
    physicalCharges κ J t ⊆ protocolCharges κ J t := by
  rintro _ ⟨d,hu,he⟩
  exact ⟨fun n => (d n).protocol, hu, he⟩

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
