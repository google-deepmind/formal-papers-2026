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

public import Papers.quantum_learning_and_measurement.CombFactorContinuous

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Worst-tester cost for arbitrary continuous quantum responses

At the analytic gate level the worst-tester minimum equals the dual
supremum. The circuit sequence converges to the individual dual optima
uniformly over all purified testers. Finiteness is needed only in the
construction. An unbounded dual precludes every finite-cost approximation.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Metric
open scoped Matrix Matrix.Norms.Elementwise Topology ComplexOrder

variable {P : List Port} {κ : ℝ} {J : Response P} {d : ℕ → Circuit P}

/-- `individualCosts` is given by `(fun F => dualCost κ F J.top) '' testers P`. -/
def individualCosts (κ : ℝ) (J : Response P) : Set ℝ :=
  (fun F => dualCost κ F J.top) '' testers P

theorem individual_lub_iff (hk : 0 < κ)
    (hb : ∀ F ∈ testers P, BddAbove (dualValues κ F J.top)) (a : ℝ) :
    IsLUB (individualCosts κ J) a ↔ IsLUB (allDualValues κ J) a := by
  have hub (b : ℝ) : b ∈ upperBounds (individualCosts κ J) ↔ b ∈ upperBounds (allDualValues κ J) :=
      by
    constructor
    · rintro h _ ⟨F, hf, hx⟩
      exact ((dualCost_lub hk (hb F hf)).1 hx).trans (h ⟨F, hf, rfl⟩)
    · rintro h _ ⟨F, hf, rfl⟩
      exact (dualCost_lub hk (hb F hf)).2 (fun _ hx => h ⟨F, hf, hx⟩)
  have he : upperBounds (individualCosts κ J) = upperBounds (allDualValues κ J) :=
    Set.ext hub
  rw [IsLUB, he]
  rfl

theorem Realization.bdd (h : Realization κ J d) : BddAbove (individualCosts κ J) := by
  obtain ⟨A, hA, _⟩ := h.linear
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Sq P ℂ) (outputDim P :
      ℝ)).exists_bound_of_continuousOn
    A.continuous_of_finiteDimensional.continuousOn
  refine ⟨C, ?_⟩
  rintro _ ⟨F, hf, rfl⟩
  rw [← hA hf]
  exact (le_abs_self _).trans (hC F (by simpa using testers_bounded F hf))

theorem Realization.worst_limit (h : Realization κ J d) (ha : inputDim P ≠ 0)
    {a : ℝ} (hl : IsLUB (individualCosts κ J) a) :
    Tendsto (fun n => worstCost κ (d n)) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.uniform_prices _ (half_pos hε)] with n hn
  have hup : worstCost κ (d n) ≤ a + ε / 2 := by
    apply csSup_le (costs_nonempty ha κ _)
    rintro _ ⟨_, t, rfl⟩
    rw [(h.inner n).price_eq]
    have hd := hn t.F t.mem
    rw [Real.dist_eq, abs_lt] at hd
    have ht : dualCost κ t.F J.top ≤ a := hl.1 ⟨t.F, t.mem, rfl⟩
    linarith only [hd, ht]
  have hlo : a ≤ worstCost κ (d n) + ε / 2 := by
    apply hl.2
    rintro _ ⟨_, ⟨G, t, rfl⟩, rfl⟩
    have ht : t.cost κ (d n) ≤ worstCost κ (d n) :=
      le_csSup ((h.inner n).costs_bdd κ) ⟨G, t, rfl⟩
    rw [(h.inner n).price_eq] at ht
    have hd := hn t.F t.mem
    rw [Real.dist_eq, abs_lt] at hd
    linarith only [hd, ht]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hup, hlo, hε]

theorem attainable_lower (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    {a : ℝ} (h : a ∈ attainable κ J) :
    a ∈ upperBounds (allDualValues κ J) := by
  obtain ⟨c, hc, hu, he⟩ := h
  rintro _ ⟨_, ⟨_, t, rfl⟩, hx⟩
  exact upperBound_limit hk t.F hj (fun n => (hc n).continuous)
    hu he (fun n => (hc n).worst_upper hk t) hx

theorem unbounded_no_realization (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (hu : ¬ BddAbove (allDualValues κ J)) : attainable κ J = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  exact fun _ h => hu ⟨_, attainable_lower hk hj h⟩

theorem Realization.minimax (h : Realization κ J d) (hk : 0 < κ) (ha : inputDim P ≠ 0)
    (hj : ContinuousOn J.top boundary)
    (hb : ∀ F ∈ testers P, BddAbove (dualValues κ F J.top)) :
    ∃ a, IsLUB (allDualValues κ J) a ∧ IsLUB (individualCosts κ J) a ∧
      Tendsto (fun n => worstCost κ (d n)) atTop (𝓝 a) ∧ IsLeast (attainable κ J) a := by
  obtain ⟨t, _⟩ := exists_bell_tester P ha
  have hl := isLUB_csSup (show (individualCosts κ J).Nonempty from ⟨_, t.F, t.mem, rfl⟩) h.bdd
  have hw := (individual_lub_iff hk hb _).mp hl
  have ht := h.worst_limit ha hl
  exact ⟨_, hw, hl, ht, ⟨d, h.inner, h.uniform, ht⟩,
    fun _ h' => hw.2 (attainable_lower hk hj h')⟩

/-- Continuous causal Choi family, including singular matrices and the
reference point. The factorization input concerns only positive-definite
matrix trigonometric polynomials. -/
theorem continuous_minimax (fr : MatrixFejerRiesz)
    (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef)
    (hb : ∀ F ∈ testers P, BddAbove (dualValues κ F J.top)) :
    ∃ (d : ℕ → Circuit P) (a : ℝ), (∀ n, (d n).Inner) ∧
      TendstoUniformlyOn (fun n => (d n).response.top) J.top atTop boundary ∧
      TendstoUniformlyOn (fun n F => price κ (d n).amplitude F)
        (fun F => dualCost κ F J.top) atTop (testers P) ∧
      Tendsto (fun n => worstCost κ (d n)) atTop (𝓝 a) ∧
      IsLUB (allDualValues κ J) a ∧ IsLUB (individualCosts κ J) a ∧
      IsLeast (attainable κ J) a := by
  obtain ⟨d, hd⟩ := continuous_realization fr hk ha ho h hj hs hb
  obtain ⟨a, hw, hl, ht, hm⟩ := hd.minimax hk ha hj hb
  exact ⟨d, a, hd.inner, hd.uniform, hd.uniform_prices, ht, hw, hl, hm⟩

theorem finite_iff_attainable (fr : MatrixFejerRiesz)
    (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef) :
    BddAbove (allDualValues κ J) ↔ (attainable κ J).Nonempty := by
  constructor
  · rintro ⟨a, ha'⟩
    obtain ⟨_, _, _, _, _, _, _, _, hm⟩ := continuous_minimax fr hk ha ho h hj hs
      (fun F hf => ⟨a, fun _ hx => ha' ⟨F, hf, hx⟩⟩)
    exact ⟨_, hm.1⟩
  · rintro ⟨a, he⟩
    exact ⟨a, attainable_lower hk hj he⟩

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
