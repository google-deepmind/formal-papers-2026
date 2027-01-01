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

public import Papers.quantum_learning_and_measurement.CombFactorOptimal
public import Papers.quantum_learning_and_measurement.CombFactorScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Worst-tester synthesis and the uniform-approximation lower bound

The uniformity here ranges over all purified testers, with no fixed bound
on private register dimensions. We work at the level of analytic turns
with the derivative cost, before any physical pulse truncation.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix MeasureTheory Metric Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

variable {ps : List Port} {G : Register} {κ : ℝ} {J : Response ps} {c : Circuit ps}

/-- Choi response of every prefix of the serial circuit. -/
def Circuit.response : {ps : List Port} → Circuit ps → Response ps
  | _, .start => .start
  | _, .add p pre U => .add p pre.response (fun z =>
      (Circuit.add p pre U).amplitude z * ((Circuit.add p pre U).amplitude z)ᴴ)

theorem Circuit.response_top (c : Circuit ps) (z : ℂ) :
    c.response.top z = c.amplitude z * (c.amplitude z)ᴴ := by
  cases c with
  | start => simp [response, Response.top, amplitude]
  | add => rfl

theorem Circuit.Inner.causal (h : c.Inner) : c.response.Causal := by
  induction c with
  | start => trivial
  | add p pre U ih =>
    rw [Circuit.Inner] at h
    rw [response, Response.Causal]
    refine ⟨ih h.1, ?_⟩
    intro z hz
    simp only [amplitude, response_top]
    exact assemble_causal _ _ (h.2.2 z hz)

theorem Circuit.Inner.analytic (h : c.Inner) : AnalyticMatrix c.amplitude := by
  induction c with
  | start => exact analytic_const _
  | add p pre U ih =>
    rw [Circuit.Inner] at h
    intro ⟨b, a, g⟩ d z hz
    simp only [amplitude, assemble_apply]
    exact Finset.analyticAt_fun_sum _ (fun r _ => (ih h.1 g r z hz).mul
      ((h.2.1 (b, d) (a, r)).analytic (mem_disk.mp hz)))

theorem gram_continuous {I : Type} [Fintype I] {V : ℂ → Matrix I I ℂ}
    (hv : AnalyticMatrix V) :
    ContinuousOn (fun z => V z * (V z)ᴴ) boundary := by
  have hc := continuousOn_iff_continuous_domRestrict.mp
    (hv.continuousOn.mono (show boundary ⊆ disk from sphere_subset_closedBall))
  exact continuousOn_iff_continuous_domRestrict.mpr (hc.matrix_mul hc.matrix_conjTranspose)

theorem Circuit.Inner.continuous (h : c.Inner) : ContinuousOn c.response.top boundary :=
  (gram_continuous h.analytic).congr (fun z _ => c.response_top z)

theorem Factors.continuous (f : Factors J) : ContinuousOn J.top boundary :=
  (gram_continuous (analytic_value f.top)).congr fun _ hz => (f.gram (mem_boundary.mp hz)).symm

/-- A circuit's cost as a linear functional on tester normalizations. -/
def price {I : Type} [Fintype I] (κ : ℝ) (V : ℂ → Matrix I I ℂ) :
    Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun F := 2 * κ * (trace (F * slope V * (V 1)ᴴ)).re
  map_add' F H := by rw [Matrix.add_mul, Matrix.add_mul, trace_add, Complex.add_re, mul_add]
  map_smul' r F := by
    rw [Matrix.smul_mul, Matrix.smul_mul, trace_smul, Complex.smul_re,
      smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    ring

theorem Circuit.Inner.price_eq (h : c.Inner) (κ : ℝ) (t : Tester ps G) :
    t.cost κ c = price κ c.amplitude t.F := by
  have ht : t.run c = fun z => t.wires * c.amplitude z := funext (t.run_eq c)
  rw [(t.chain c h κ).2, ht, (h.analytic.hasSlope.left t.wires).eq]
  exact congrArg (fun z : ℂ => 2 * κ * z.re)
    (overlap_test t.wires (c.amplitude 1) (slope c.amplitude))

theorem Circuit.Inner.upper (h : c.Inner) (hk : 0 < κ) (t : Tester ps G) :
    t.cost κ c ∈ upperBounds (dualValues κ t.F c.response.top) := by
  have hn : ∀ z : ℂ, ‖z‖ = 1 → trace (t.F * c.amplitude z * (c.amplitude z)ᴴ) = 1 := by
    intro z hz
    rw [Matrix.mul_assoc, ← response_top, t.normalized _ h.causal hz]
  obtain ⟨he, hcost⟩ := energy_eq hk t.positive h.analytic hn
  have heq : t.cost κ c = energy κ t.F c.amplitude (c.amplitude 1) :=
    (h.price_eq κ t).trans hcost.symm
  rw [heq]
  exact converse hk t.positive h.analytic.transfer _ he
    (fun x => (c.response_top (cayley κ x)).symm)

/-- Even the sequence of dual witnesses converges uniformly over testers. -/
theorem Factors.uniform_trials (f : Factors J) (h : J.Causal) (hk : 0 < κ) :
    TendstoUniformlyOn (fun n F => score κ F J.top (trial κ f.top n))
      (price κ (value f.top)) atTop (testers ps) := by
  let L := fun n => scoreLinear hk (trial_admissible hk f.outer n) f.continuous
  apply uniform_linear_limit (L := L) testers_bounded
  rintro _ ⟨G, t, rfl⟩
  have ht := ((f.optimal h hk).2.2 t).2.2
  rw [f.cost_eq h] at ht
  exact ht

/-- Cost set, allowing all dimensions of private tester registers. -/
def costs (κ : ℝ) (c : Circuit ps) : Set ℝ :=
  {a | ∃ (G : Register) (t : Tester ps G), t.cost κ c = a}

/-- `worstCost` is given by `sSup (costs κ c)`. -/
def worstCost (κ : ℝ) (c : Circuit ps) : ℝ := sSup (costs κ c)

/-- `allDualValues` is given by `{a | ∃ F ∈ testers ps, a ∈ dualValues κ F J.top}`. -/
def allDualValues (κ : ℝ) (J : Response ps) : Set ℝ :=
  {a | ∃ F ∈ testers ps, a ∈ dualValues κ F J.top}

theorem costs_nonempty (hp : inputDim ps ≠ 0) (κ : ℝ) (c : Circuit ps) :
    (costs κ c).Nonempty := by
  obtain ⟨t, _⟩ := exists_bell_tester ps hp
  exact ⟨_, _, t, rfl⟩

theorem Circuit.Inner.costs_bdd (h : c.Inner) (κ : ℝ) : BddAbove (costs κ c) := by
  obtain ⟨M, hm⟩ := (isCompact_closedBall (0 : Sq ps ℂ) (outputDim ps :
      ℝ)).exists_bound_of_continuousOn
    (price κ c.amplitude).continuous_of_finiteDimensional.continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨G, t, rfl⟩
  rw [h.price_eq]
  exact (le_abs_self _).trans (hm t.F (by simpa using t.norm_bound))

theorem Circuit.Inner.worst_upper (h : c.Inner) (hk : 0 < κ) (t : Tester ps G) :
    worstCost κ c ∈ upperBounds (dualValues κ t.F c.response.top) := by
  intro a ha
  exact (h.upper hk t ha).trans (le_csSup (h.costs_bdd κ) ⟨G, t, rfl⟩)

theorem Factors.worst_lub (f : Factors J) (h : J.Causal) (hk : 0 < κ)
    (hp : inputDim ps ≠ 0) :
    IsLUB (allDualValues κ J) (worstCost κ f.synthesize) := by
  constructor
  · rintro _ ⟨_, ⟨G, t, rfl⟩, ha⟩
    exact (((f.optimal h hk).2.2 t).2.1.1 ha).trans
      (le_csSup ((f.inner h).costs_bdd κ) ⟨G, t, rfl⟩)
  · intro a ha
    apply csSup_le (costs_nonempty hp κ _)
    rintro _ ⟨_, t, rfl⟩
    exact ((f.optimal h hk).2.2 t).2.1.2 (fun _ hb => ha ⟨t.F, t.mem, hb⟩)

/-- Uniform approximation on the entire boundary includes the reference
point. Every member of this class has a convergent worst-tester cost. -/
def attainable (κ : ℝ) (J : Response ps) : Set ℝ :=
  {a | ∃ d : ℕ → Circuit ps, (∀ n, (d n).Inner) ∧
    TendstoUniformlyOn (fun n => (d n).response.top) J.top atTop boundary ∧
    Tendsto (fun n => worstCost κ (d n)) atTop (𝓝 a)}

/-- For a factored target, the same circuit attains the worst-tester
dual supremum. Permitting uniform limits of other circuits cannot lower it. -/
theorem Factors.minimax (f : Factors J) (h : J.Causal) (hk : 0 < κ)
    (hp : inputDim ps ≠ 0) :
    IsLUB (allDualValues κ J) (worstCost κ f.synthesize) ∧
    IsLeast (attainable κ J) (worstCost κ f.synthesize) := by
  have hl := f.worst_lub h hk hp
  refine ⟨hl, ⟨fun _ => f.synthesize, fun _ => f.inner h, ?_, tendsto_const_nhds⟩, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards with _
    intro z hz
    rw [Circuit.response_top, (f.realize h).2 z (mem_boundary.mp hz), dist_self]
    exact hε
  · rintro _ ⟨d, hd, hu, he⟩
    apply hl.2
    rintro _ ⟨_, ⟨_, t, rfl⟩, ha⟩
    exact upperBound_limit hk t.F f.continuous (fun n => (hd n).continuous)
      hu he (fun n => (hd n).worst_upper hk t) ha

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
