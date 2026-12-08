/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.SpectralWordFrequencies
public import Papers.pisot.Pisot.SpectralInvariantProbability
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

public section

/-! # Cylinder frequencies determine the invariant probability

A uniform estimate on the frequency of a pattern in a common observation
window bounds its probability under every shift-invariant probability.
Equality for all words gives equality of all finite-coordinate marginals and
hence of the measures on the native two-sided legal shift.
-/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open MeasureTheory Set
open scoped BigOperators

private def window {σ : Substitution} (k : ℤ) (N : ℕ) (x : Subshift σ) (j : Fin N) : Letter :=
  x.val (k + (j : ℕ))

private theorem window_measurable {σ : Substitution} (k : ℤ) (N : ℕ) :
    Measurable (window (σ := σ) k N) :=
  Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_subtype_coe

private theorem block_eq_window {σ : Substitution} (x : Subshift σ) (k : ℤ) (N : ℕ) :
    block x.val k N = List.ofFn (window k N x) := by
  apply List.ext_getElem
  · simp [block]
  · intro i hi hi'
    simp [block, window, ← List.map_eq_flatMap]

private def wordEvent {σ : Substitution} (k : ℤ) (w : Word) : Set (Subshift σ) :=
  {x | block x.val k w.length = w}

private theorem wordEvent_measurable {σ : Substitution} (k : ℤ) (w : Word) :
    MeasurableSet (wordEvent (σ := σ) k w) := by
  have he : wordEvent (σ := σ) k w = window k w.length ⁻¹' {v | List.ofFn v = w} := by
    ext x
    exact (block_eq_window x k w.length).congr_left
  rw [he]
  exact window_measurable k w.length (to_countable _).measurableSet

private theorem wordEvent_shift {σ : Substitution} (k : ℤ) (w : Word) :
    shiftBy σ k ⁻¹' wordEvent 0 w = wordEvent k w := by
  ext x
  simp [wordEvent, block, shiftBy]

private theorem shiftBy_preserves_measure {σ : Substitution} {μ : Measure (Subshift σ)}
    (hμ : ShiftInvariantProbability σ μ) (k : ℤ) : MeasurePreserving (shiftBy σ k) μ μ := by
  have hn (n : ℕ) : MeasurePreserving (shiftBy σ (n : ℤ)) μ μ := by
    have he : (shift σ)^[n] = shiftBy σ (n : ℤ) := funext (shift_iterate_eq_shiftBy_nat σ n)
    exact he ▸ hμ.2.iterate n
  cases k with
  | ofNat n => exact hn n
  | negSucc n =>
    exact MeasurePreserving.symm (shiftHomeomorph σ ((n + 1 : ℕ) : ℤ)).toMeasurableEquiv
      (hn (n + 1))

private theorem measure_wordEvent_shift {σ : Substitution} {μ : Measure (Subshift σ)}
    (hμ : ShiftInvariantProbability σ μ) (k : ℤ) (w : Word) :
    μ (wordEvent k w) = μ (wordEvent 0 w) := by
  rw [← wordEvent_shift]
  exact (shiftBy_preserves_measure hμ k).measure_preimage
    (wordEvent_measurable _ _).nullMeasurableSet

private theorem frequency_integral_bound {σ : Substitution} {μ : Measure (Subshift σ)}
    (hμ : ShiftInvariantProbability σ μ) (w : Word) {ε c : ℝ} {n : ℕ} (hn : 0 < n)
    (hf : ∀ x : Subshift σ, |(∑ j ∈ Finset.range n,
      (if block x.val (j : ℤ) w.length = w then (1:ℝ) else 0)) / (n : ℝ) - c| ≤ ε) :
    |μ.real (wordEvent 0 w) - c| ≤ ε := by
  classical
  let : IsProbabilityMeasure μ := hμ.1
  let f (j : ℕ) : Subshift σ → ℝ := (wordEvent (j : ℤ) w).indicator 1
  let A (x : Subshift σ) := (∑ j ∈ Finset.range n, f j x) / (n : ℝ)
  have hfi (j : ℕ) : Integrable (f j) μ :=
    (integrable_const (1 : ℝ)).indicator (wordEvent_measurable _ _)
  have hAi : Integrable A μ := (integrable_finsetSum _ (fun j _ ↦ hfi j)).div_const _
  have hInt (j : ℕ) : ∫ x, f j x ∂μ = μ.real (wordEvent 0 w) := by
    simp only [f, integral_indicator_one (wordEvent_measurable _ _), measureReal_def,
      measure_wordEvent_shift hμ]
  have hA : ∫ x, A x ∂μ = μ.real (wordEvent 0 w) := by
    simp only [A, integral_div, integral_finsetSum _ (fun j _ ↦ hfi j), hInt, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp
  have hbounds (x : Subshift σ) : c - ε ≤ A x ∧ A x ≤ c + ε := by
    have he : |A x - c| ≤ ε := by simpa [A, f, wordEvent, Set.indicator] using hf x
    exact ⟨by linarith [(abs_le.mp he).1], by linarith [(abs_le.mp he).2]⟩
  have h₁ := integral_mono (μ := μ) (integrable_const (c-ε)) hAi (fun x ↦ (hbounds x).1)
  have h₂ := integral_mono (μ := μ) hAi (integrable_const (c+ε)) (fun x ↦ (hbounds x).2)
  simp [hA] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Agreement on words at integer positions determines every finite-coordinate
marginal of the ambient product and the measure on its legal subtype. -/
private theorem eq_of_wordEvent_eq {σ : Substitution} (μ ν : Measure (Subshift σ))
    [IsProbabilityMeasure μ]
    (h : ∀ (k : ℤ) (w : Word), μ (wordEvent k w) = ν (wordEvent k w)) : μ = ν := by
  classical
  have hw (k : ℤ) (N : ℕ) : μ.map (window k N) = ν.map (window k N) := by
    apply Measure.ext_of_singleton
    intro v
    rw [Measure.map_apply (window_measurable k N) (measurableSet_singleton v),
      Measure.map_apply (window_measurable k N) (measurableSet_singleton v)]
    have he : window (σ := σ) k N ⁻¹' {v} = wordEvent k (List.ofFn v) := by
      ext x
      simp only [wordEvent, List.length_ofFn, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, block_eq_window, List.ofFn_inj]
    rw [he, h]
  let inc : Subshift σ → ℤ → Letter := Subtype.val
  have hinc : MeasurableEmbedding inc :=
    MeasurableEmbedding.subtype_coe (nativeSubshift_isClosed σ).measurableSet
  apply hinc.map_injective
  let P (I : Finset ℤ) : Measure (I → Letter) := ((μ.map inc).map I.restrict)
  have hP (I : Finset ℤ) : IsFiniteMeasure (P I) := by dsimp [P]; infer_instance
  apply IsProjectiveLimit.unique (P := P) (fun _ ↦ rfl)
  intro I
  let r := I.sup Int.natAbs
  have hr (i : I) : i.val.natAbs ≤ r := Finset.le_sup (f := Int.natAbs) i.property
  let idx (i : I) : Fin (2*r+1) := ⟨(i.val + r).toNat, by have := hr i; omega⟩
  let extract (v : Fin (2*r+1) → Letter) (i : I) := v (idx i)
  have hm : Measurable extract := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hrestrict : Measurable (I.restrict (π := fun _ ↦ Letter)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have he : I.restrict ∘ inc = extract ∘ window (-(r : ℤ)) (2*r+1) := by
    funext x i
    change x.val i = x.val (-(r : ℤ) + (((i.val + r).toNat : ℕ) : ℤ))
    apply congrArg x.val
    have hir : i.val.natAbs ≤ r := hr i
    have hi0 : 0 ≤ (i.val + r : ℤ) := by omega
    rw [Int.toNat_of_nonneg hi0]
    omega
  simp only [P, Measure.map_map hrestrict hinc.measurable, he,
    ← Measure.map_map hm (window_measurable _ _), hw]

/-- Uniform approximation of one common finite-time frequency for each pattern
forces uniqueness among the native shift-invariant probabilities. -/
theorem shiftInvariantProbability_unique_of_pattern_averages (σ : Substitution)
    (havg : ∀ (w : Word) (ε : ℝ), 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ,
      ∀ x : Subshift σ, |(∑ j ∈ Finset.range n,
        (if block x.val (j : ℤ) w.length = w then (1 : ℝ) else 0)) / (n : ℝ) - c| ≤ ε)
    (μ ν : Measure (Subshift σ)) (hμ : ShiftInvariantProbability σ μ)
    (hν : ShiftInvariantProbability σ ν) : μ = ν := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  apply eq_of_wordEvent_eq μ ν
  intro k w
  rw [measure_wordEvent_shift hμ, measure_wordEvent_shift hν]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real (wordEvent 0 w) = ν.real (wordEvent 0 w)
  by_contra hne
  let d := μ.real (wordEvent 0 w) - ν.real (wordEvent 0 w)
  have hd : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn, c, hc⟩ := havg w (|d|/3) (by positivity)
  have hu := frequency_integral_bound hμ w hn hc
  have hv := frequency_integral_bound hν w hn hc
  have htri : |d| ≤ |μ.real (wordEvent 0 w) - c| + |ν.real (wordEvent 0 w) - c| := by
    simpa only [d, abs_sub_comm c] using
      abs_sub_le (μ.real (wordEvent 0 w)) c (ν.real (wordEvent 0 w))
  linarith

/-- The primitive irreducible Pisot hypotheses of the native conjecture give
uniqueness of the invariant probability of its symbolic shift. -/
theorem native_shiftInvariantProbability_unique
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (σ : Substitution) (β : ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) :
    ∀ μ ν, ShiftInvariantProbability σ μ → ShiftInvariantProbability σ ν → μ = ν :=
  shiftInvariantProbability_unique_of_pattern_averages σ
    (native_pattern_averages_close σ β hprim hP)

/-- The native legal shift has exactly one invariant probability. -/
theorem existsUnique_native_shiftInvariantProbability
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (σ : Substitution) (β : ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) :
    ∃! μ, ShiftInvariantProbability σ μ := by
  obtain ⟨μ, hμ⟩ := exists_native_shiftInvariantProbability σ hprim
  exact ⟨μ, hμ, fun ν hν ↦ native_shiftInvariantProbability_unique σ β hprim hP ν μ hν hμ⟩

end Papers.pisot.Pisot.Native
