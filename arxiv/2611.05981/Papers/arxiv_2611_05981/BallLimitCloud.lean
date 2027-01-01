module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.BallLimitSupport

/-!
# Uniformly marked rows of the infinite product tree
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

open SoftField MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {M : Type} [MeasurableSpace M] [MeasurableSingletonClass M]
  [Fintype M] [Nonempty M]

/-- One row of the underlying product defining the marked Poisson tree. -/
@[expose] def rowLaw (M : Type) [MeasurableSpace M] (D : ℝ≥0) : Measure (ℕ × (ℕ → M)) :=
  (poissonMeasure D).prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set M))

omit [Fintype M] in
instance row_probability [Finite M] (D : ℝ≥0) : IsProbabilityMeasure (rowLaw M D) := by
  unfold rowLaw
  infer_instance

omit [Fintype M] [Nonempty M] in
theorem row_meas (r : Cloud M) : MeasurableSet {ω | PoissonSupport.observed ω = r} := by
  rw [PoissonSupport.observed_eq]
  exact (measurableSet_singleton _).prod
    (MeasurableSet.pi (Set.toFinite _).countable
      (fun i _ ↦ by unfold PoissonSupport.restricts; split <;> measurability))

theorem row_mass (D : ℝ≥0) (r : Cloud M) :
    (rowLaw M D).real {ω | PoissonSupport.observed ω = r} =
      weight (fun _ : M ↦ (D : ℝ) * (Fintype.card M : ℝ)⁻¹) r := by
  have he (j : ℕ) (hj : j ∈ range r.1) :
      (uniformOn Set.univ : Measure M) (PoissonSupport.restricts r j) =
        (Fintype.card M : ℝ≥0∞)⁻¹ := by
    simp [PoissonSupport.restricts, mem_range.mp hj, uniformOn_univ]
  have ht : ∑' _ : M, (D : ℝ) * (Fintype.card M : ℝ)⁻¹ = D := by
    rw [tsum_fintype, sum_const, card_univ, nsmul_eq_mul, mul_left_comm,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]
  rw [PoissonSupport.observed_eq, rowLaw, Measure.real, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ ↦ by unfold PoissonSupport.restricts; split <;> measurability),
    prod_congr rfl he, prod_const, card_range, ENNReal.toReal_mul, ← Measure.real,
    poissonMeasure_real_singleton, SoftField.weight, ht]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    prod_const, card_fin, div_eq_mul_inv, inv_pow]
  ring

omit [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M] [Nonempty M] in
theorem event_union (Q : Cloud M → Prop) :
    {ω | Q (PoissonSupport.observed ω)} =
      ⋃ r : Cloud M, {ω | PoissonSupport.observed ω = r ∧ Q r} := by
  ext ω
  simp

omit [Fintype M] [Nonempty M] in
theorem event_meas [Finite M] (Q : Cloud M → Prop) :
    MeasurableSet {ω | Q (PoissonSupport.observed ω)} := by
  rw [event_union]
  refine MeasurableSet.iUnion fun r ↦ ?_
  by_cases h : Q r
  · simpa only [h, and_true] using row_meas r
  simp [h]

theorem row_event (D : ℝ≥0) (Q : Cloud M → Prop) :
    (rowLaw M D).real {ω | Q (PoissonSupport.observed ω)} =
      Neighborhood.avg (weight (fun _ : M ↦ (D : ℝ) * (Fintype.card M : ℝ)⁻¹))
        (PoissonSupport.hit Q) := by
  classical
  let X (r : Cloud M) := {ω | PoissonSupport.observed ω = r ∧ Q r}
  have hm (r) : MeasurableSet (X r) := by
    by_cases h : Q r
    · simpa only [X, h, and_true] using row_meas r
    simp [X, h]
  have hd : Pairwise (fun r s ↦ Disjoint (X r) (X s)) := by
    intro r s h
    exact Set.disjoint_left.mpr fun _ hr hs ↦ h (hr.1.symm.trans hs.1)
  rw [event_union, Measure.real, measure_iUnion hd hm,
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
  refine tsum_congr fun r ↦ ?_
  change (rowLaw M D).real (X r) = _
  by_cases h : Q r
  · simp only [X, h, and_true, row_mass, PoissonSupport.hit, ite_true, mul_one]
  simp [X, h, PoissonSupport.hit]

end

end

end Papers.arxiv_2611_05981.BallLimit
