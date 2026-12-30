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

public import Papers.quantum_learning_and_measurement.PulseExperiment
public import Papers.quantum_learning_and_measurement.PulseContinuous

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform physical synthesis in a fixed apparatus

A single auxiliary level and a fixed readout suffice. The controls are
concrete bounded, Borel measurable, finite schedules of truncated sech
pulses. The lower bound on their limiting cost comes from the detector
converse applied to the actual solutions.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Filter Topology Real Set MeasureTheory
open scoped InnerProductSpace

section Instrument

variable {ι : Type*} [Fintype ι]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {m : ι → V →L[ℂ] W}

lemma instrument_contraction (M : Band.Instrument m) (x : V) (i : ι) : ‖m i x‖ ≤ ‖x‖ := by
  have h : Band.law m x i ≤ ∑ j, Band.law m x j :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖m j x‖) (Finset.mem_univ i)
  rw [M.sum, Band.law] at h
  nlinarith [norm_nonneg x]

lemma instrument_error (M : Band.Instrument m) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (i : ι) : |Band.law m x i - Band.law m y i| ≤ 2 * ‖x - y‖ := by
  rw [Band.law, Band.law, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg
    (norm_nonneg _) (norm_nonneg _))]
  apply mul_le_mul _ _ (abs_nonneg _) (by norm_num)
  · linarith [instrument_contraction M x i, instrument_contraction M y i]
  · exact (abs_norm_sub_norm_le _ _).trans (by
      rw [← map_sub]
      exact instrument_contraction M _ _)

end Instrument

section Schedule
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The whole device uses this specified finite pulse schedule, with the
same empty auxiliary level before the first pulse and no resets. -/
def Scheduled (J : E →ₗᵢ[ℂ] V) (w : V) (hw : ‖w‖ = 1)
    (x : E) (D : Band.Dynamics V) (r : ℝ → V) : Prop :=
  ∃ (T : ℝ) (hT : 0 ≤ T) (l : SimpleTrain E),
    D = experiment J w hw hT l ∧ r = omitted J w T l x

lemma Scheduled.coefficients {J : E →ₗᵢ[ℂ] V} {w : V} {hw : ‖w‖ = 1}
    {x : E} {D : Band.Dynamics V} {r : ℝ → V} (h : Scheduled J w hw x D r)
    (ho : ∀ y, ⟪w, J y⟫_ℂ = 0) :
    (@Measurable _ _ _ (borel (V →L[ℂ] V)) D.K) ∧
    (∃ C : ℝ, ∀ t ∈ Icc 0 D.T, ‖D.K t‖ ≤ C) ∧
    (∀ t, D.A t = InnerProductSpace.rankOne ℂ w w) ∧
    (∀ t, D.G t = InnerProductSpace.rankOne ℂ w w) ∧
    (∀ t, D.G t (r t) = r t) := by
  obtain ⟨T, hT, l, rfl, rfl⟩ := h
  refine ⟨schedule_measurable J w T l, schedule_bounded J w T l _ _,
    fun _ => rfl, fun _ => rfl, fun t => ?_⟩
  exact schedule_reference J w hw ho T l x t

end Schedule

/-- Each ideal finite train is approximable in the specified laboratory.
The physical energy never exceeds the ideal value. -/
theorem approximate_physical_train {ι : Type*} [Fintype ι]
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (J : EuclideanSpace ℂ ι →ₗᵢ[ℂ] V) (w : V) (hw : ‖w‖ = 1)
    (ho : ∀ v, ⟪w, J v⟫_ℂ = 0)
    (m : ι → V →L[ℂ] W) (M : Band.Instrument m)
    (hm : ∀ (v : EuclideanSpace ℂ ι) (j : ι), Band.law m (J v) j = Complex.normSq (v j))
    (b : EuclideanSpace ℂ ι) (u : Train (EuclideanSpace ℂ ι)) (hb : ‖b‖ ^ 2 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Band.Dynamics V) (r : ℝ → V) (ψ : ℂ → ℝ → V),
      Scheduled J w hw b D r ∧ D.Reference (fun _ => J b) r (J b) ∧
      D.Solution ψ (J b) ∧
      (∀ i x, |D.records ψ m i x - trainLaw u b i x| ≤ ε) ∧
      D.cost r ≤ energy u b := by
  obtain ⟨l, hrun, hcost⟩ := simple_train u
  have hx : ‖b‖ = 1 := by nlinarith [norm_nonneg b]
  obtain ⟨T, hT, he⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((error_limit l).eventually_lt_const (half_pos hε))).exists
  obtain ⟨ψ, S, hs⟩ := experiment_solution J w hw ho hT l hx
  refine ⟨experiment J w hw hT l, omitted J w T l b, ψ, ⟨T, hT, l, rfl, rfl⟩,
    experiment_reference J w hw ho hT l hx, S, fun i x => ?_, ?_⟩
  · have hy : ‖J (run (expand l) x b)‖ = 1 := (J.norm_map _).trans (run_unit _ _ hx)
    have hi := (instrument_error M (S.edge_norm x) hy i).trans
      (mul_le_mul_of_nonneg_left (hs x) (by norm_num))
    rw [hm, hrun] at hi
    exact hi.trans (by linarith)
  · rw [experiment_cost J w hw ho, ← hcost]
    exact finiteEnergy_le T l b

/-- Synthesis with explicit finite schedules at each stage. In particular
the limit still holds for targets of infinite extended entropy cost. -/
theorem physical_synthesis_pulses {ι : Type*} [Fintype ι]
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {p : ι → ℝ} {q : ι → ℝ → ℝ} (L : Band.Laws p q)
    (haxis : ∀ j, Tendsto (q j) (cocompact ℝ) (𝓝 (p j)))
    (J : EuclideanSpace ℂ ι →ₗᵢ[ℂ] V) (w : V) (hw : ‖w‖ = 1)
    (ho : ∀ v, ⟪w, J v⟫_ℂ = 0)
    (m : ι → V →L[ℂ] W) (M : Band.Instrument m)
    (hm : ∀ (v : EuclideanSpace ℂ ι) (j : ι), Band.law m (J v) j = Complex.normSq (v j)) :
    ∃ (D : ℕ → Band.Dynamics V) (b : ℕ → EuclideanSpace ℂ ι)
      (r : ℕ → ℝ → V) (ψ : ℕ → ℂ → ℝ → V),
      (∀ n, Scheduled J w hw (b n) (D n) (r n)) ∧
      (∀ n, (D n).Reference (fun _ => J (b n)) (r n) (J (b n))) ∧
      (∀ n, (D n).Solution (ψ n) (J (b n))) ∧
      (∀ n t, (D n).G t = InnerProductSpace.rankOne ℂ w w) ∧
      (∀ n i, Band.law m (J (b n)) i = p i) ∧
      TendstoUniformly (fun n (a : ι × ℝ) => (D n).records (ψ n) m a.1 a.2)
        (fun a => q a.1 a.2) atTop ∧
      Tendsto (fun n => ENNReal.ofReal ((D n).cost (r n))) atTop (𝓝 (targetCost p q)) := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  obtain ⟨b, u, hb, hu, hc⟩ := continuous_synthesis L haxis
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hd (n) : 0 < δ n := by unfold δ; positivity
  have hd' : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose D r ψ hsch F S herr hcost using fun n =>
    approximate_physical_train J w hw ho m M hm (b n) (u n) (hb n).1 (hd n)
  have hp (n i) : Band.law m (J (b n)) i = p i := by
    rw [hm]
    exact congrFun (hb n).2.1 i
  have hq : TendstoUniformly (fun n (a : ι × ℝ) => (D n).records (ψ n) m a.1 a.2)
      (fun a => q a.1 a.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hd'.eventually_lt_const (half_pos hε),
      Metric.tendstoUniformly_iff.mp hu _ (half_pos hε)] with n hn hu' a
    have ha : dist (trainLaw (u n) (b n) a.1 a.2) ((D n).records (ψ n) m a.1 a.2) < ε / 2 := by
      rw [dist_comm, Real.dist_eq]
      exact (herr n a.1 a.2).trans_lt hn
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hu' a) ha).trans_eq (add_halves ε))
  refine ⟨D, b, r, ψ, hsch, F, S, fun n => ((hsch n).coefficients ho).2.2.2.1,
    hp, hq, normalized_cost_tendsto ?_⟩
  have hl := Band.Dynamics.detector_limit (U := fun _ => V) (Y := fun _ => W)
    (d := D) (r := fun n _ => J (b n)) (b := r) (a := fun n => J (b n))
    (ξ := ψ) (l := fun _ => m) F S (fun _ => M) (p := p) (q := q)
    (fun i => by simp only [hp]; exact tendsto_const_nhds)
    (fun i x => hq.tendsto_at (i,x))
  have hn : ENNReal.ofReal (2 * π) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hhigh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * π)) hc
    (Or.inr ENNReal.ofReal_ne_top)
  rw [targetCost, ENNReal.mul_div_cancel hn ENNReal.ofReal_ne_top] at hhigh
  apply tendsto_of_le_liminf_of_limsup_le hl
  refine (limsup_le_limsup ?_).trans hhigh.limsup_eq.le
  refine Eventually.of_forall fun n => ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hcost n)) _

/-- The synthesis half of the physical detector law, for any fixed
isometric realization of the register and coordinate readout. -/
theorem physical_synthesis {ι : Type*} [Fintype ι]
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {p : ι → ℝ} {q : ι → ℝ → ℝ} (L : Band.Laws p q)
    (haxis : ∀ j, Tendsto (q j) (cocompact ℝ) (𝓝 (p j)))
    (J : EuclideanSpace ℂ ι →ₗᵢ[ℂ] V) (w : V) (hw : ‖w‖ = 1)
    (ho : ∀ v, ⟪w, J v⟫_ℂ = 0)
    (m : ι → V →L[ℂ] W) (M : Band.Instrument m)
    (hm : ∀ (v : EuclideanSpace ℂ ι) (j : ι), Band.law m (J v) j = Complex.normSq (v j)) :
    ∃ (D : ℕ → Band.Dynamics V) (b : ℕ → EuclideanSpace ℂ ι)
      (r : ℕ → ℝ → V) (ψ : ℕ → ℂ → ℝ → V),
      (∀ n, (D n).Reference (fun _ => J (b n)) (r n) (J (b n))) ∧
      (∀ n, (D n).Solution (ψ n) (J (b n))) ∧
      (∀ n t, (D n).G t = InnerProductSpace.rankOne ℂ w w) ∧
      (∀ n i, Band.law m (J (b n)) i = p i) ∧
      TendstoUniformly (fun n (a : ι × ℝ) => (D n).records (ψ n) m a.1 a.2)
        (fun a => q a.1 a.2) atTop ∧
      Tendsto (fun n => ENNReal.ofReal ((D n).cost (r n))) atTop (𝓝 (targetCost p q)) := by
  obtain ⟨D, b, r, ψ, _, h⟩ := physical_synthesis_pulses L haxis J w hw ho m M hm
  exact ⟨D, b, r, ψ, h⟩

end QuantumLearning.Pulse

end

end Papers.quantum_learning_and_measurement
