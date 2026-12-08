/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.SpectralMinimal
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Metrizable.Urysohn

public section

/-! # Invariant probability for the native legal shift -/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction ENNReal Topology

/-- The legal shift of a primitive substitution carries an invariant probability.
An accumulation measure of the empirical orbit averages is invariant because
shifting an average replaces only its first and last terms. -/
theorem exists_native_shiftInvariantProbability
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (σ : Substitution)
    (hprim : IsPrimitive σ) :
    ∃ μ : Measure (Subshift σ), ShiftInvariantProbability σ μ := by
  obtain ⟨x⟩ := subshift_nonempty_of_primitive σ hprim
  have hshift : Continuous (shift σ) := continuous_shiftBy σ 1
  let orbit (i : ℕ) := (shift σ)^[i] x
  let P (n : ℕ) : ProbabilityMeasure (Subshift σ) :=
    ⟨((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (orbit i), ⟨by
      simp only [smul_apply, sum_apply, measure_univ,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩⟩
  have havg (g : Subshift σ →ᵇ ℝ) (n : ℕ) :
      (∫ y, g y ∂(P n : Measure _)) =
        ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), g (orbit i) := by
    change (∫ y, g y ∂(((n + 1 : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ i ∈ Finset.range (n + 1), Measure.dirac (orbit i))) = _
    rw [integral_smul_measure, integral_finsetSum_measure (fun i _ ↦ integrable_dirac (by simp))]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, integral_dirac]
    rw [Nat.cast_succ]
  let Pmap (ν : ProbabilityMeasure (Subshift σ)) := ν.map (shift σ)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let μ := (U.map P).lim
  have hlim : Tendsto P (U : Filter ℕ) (𝓝 μ) := (U.map P).le_nhds_lim
  have hlimMap : Tendsto (fun n ↦ Pmap (P n)) (U : Filter ℕ) (𝓝 (Pmap μ)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ hlim hshift
  refine ⟨μ, inferInstance, hshift.measurable, ?_⟩
  change (Pmap μ : Measure (Subshift σ)) = (μ : Measure (Subshift σ))
  let : SecondCountableTopology (Subshift σ) :=
    TopologicalSpace.secondCountableTopology_induced _ (ℤ → Letter) Subtype.val
  let : TopologicalSpace.PseudoMetrizableSpace (Subshift σ) :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  let diff (n : ℕ) :=
    (∫ y, g y ∂(Pmap (P n) : Measure _)) - (∫ y, g y ∂(P n : Measure _))
  have hdiff (n : ℕ) :
      diff n = ((n : ℝ) + 1)⁻¹ * (g (orbit (n + 1)) - g x) := by
    change (∫ y, g y ∂(Measure.map (shift σ) (P n : Measure _))) - _ = _
    rw [integral_map hshift.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    change (∫ y, (g.compContinuous ⟨shift σ, hshift⟩) y ∂(P n : Measure _)) - _ = _
    rw [havg, havg, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    change (∑ i ∈ Finset.range (n + 1), (g (shift σ (orbit i)) - g (orbit i))) = _
    have hsucc (i : ℕ) : shift σ (orbit i) = orbit (i + 1) :=
      (Function.iterate_succ_apply' (shift σ) i x).symm
    simp_rw [hsucc]
    exact Finset.sum_range_sub (fun i ↦ g (orbit i)) (n + 1)
  have hzero : Tendsto diff atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (‖g‖ + ‖g‖)) ?_ ?_
    · intro n
      rw [hdiff, norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)))
        (by positivity)
    · simpa only [one_div, zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖g‖ + ‖g‖)
  have hleft := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlimMap g
  have hright := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g
  exact sub_eq_zero.mp (tendsto_nhds_unique (hleft.sub hright)
    (hzero.mono_left (Ultrafilter.of_le atTop)))


end Papers.pisot.Pisot.Native
