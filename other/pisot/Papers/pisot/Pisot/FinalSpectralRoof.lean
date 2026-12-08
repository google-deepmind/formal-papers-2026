/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.FinalSpectralTransport
public import Papers.pisot.Pisot.SpectralFlowMeasureNative

public section

/-! # The symbolic shift as a factor of the time-mean-roof translation -/

noncomputable section
open MeasureTheory Function Set
open scoped Matrix
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]
open Papers.pisot.Pisot.SpectralTransport

/-- The conjugacy to constant roof followed by selection of the canonical
strip representative gives the symbolic sequence. It intertwines time
equal to the mean roof with one application of the shift. -/
theorem measurable_time_roof_shift_factor (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∃ q : Suspension σ ℓ → Subshift σ,
      Measurable q ∧ Semiconj q (translate σ ℓ c) (shift σ) := by
  obtain ⟨f, _, _, _, hc, _, _, _, e, _, he⟩ :=
    native_perron_suspension_conjugacy σ β ℓ hp hP hl
  let c := ℓ ⬝ᵥ f
  let r := constantRoofRepresentative σ c hc
  let q (z : Suspension σ ℓ) := (r (e z)).val.1
  refine ⟨c, hc, q, ?_, fun z => ?_⟩
  · exact ((measurable_subtype_coe.comp (measurable_constantRoofRepresentative σ c hc)).fst).comp
      e.continuous.measurable
  · simp only [q, he]
    exact congrArg Prod.fst (constantRoofRepresentative_translate_roof σ c hc (e z))

/-- Pure point spectrum of the Perron suspension implies the exact native
symbolic target. The time-c eigenvalue of frequency ω has complex norm one. -/
theorem symbolicPurePoint_of_tilingPurePoint
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ)
    (h : TilingPurePoint σ ℓ) : SymbolicPurePoint σ := by
  obtain ⟨ν, hν, _, hd⟩ := h
  let : IsProbabilityMeasure ν := hν.1
  obtain ⟨c, _, q, hq, he⟩ := measurable_time_roof_shift_factor σ β ℓ hp hP hl
  let μ := ν.map q
  have hqm : MeasurePreserving q ν μ := hq.measurePreserving ν
  have hμ : ShiftInvariantProbability σ μ := ⟨inferInstance,
    hqm.of_semiconj (hν.2 c) he (measurable_shiftBy σ 1)⟩
  refine ⟨μ, hμ, fun ξ hξ =>
    (existsUnique_native_shiftInvariantProbability σ β hp hP).unique hξ hμ, ?_⟩
  let T (_ : Unit) := translate σ ℓ c
  let S (_ : Unit) := shift σ
  let χ (ω : ℝ) (_ : Unit) := SpectralTransport.phase ω c
  have hsource : FlowEigenfunctions σ ℓ ν ⊆ eigenfunctions T χ ν := by
    rintro f ⟨hf, ω, hω⟩
    exact ⟨hf, ω, fun _ => hω c⟩
  have hξ := dense_eigenfunctions_factor (T := T) (S := S) χ hqm (fun _ => hν.2 c)
    (fun _ => hμ.2)
    (fun _ => pull_surjective_of_inverse hμ.2
      (MeasurePreserving.symm (shiftHomeomorph σ 1).toMeasurableEquiv hμ.2)
      (shiftHomeomorph σ 1).left_inv)
    (fun _ => ae_of_all _ he)
    (hd.mono (Submodule.span_mono hsource))
  apply hξ.mono
  apply Submodule.span_mono
  rintro f ⟨hf, ω, hω⟩
  exact ⟨hf, χ ω (), norm_phase ω c, hω ()⟩

end Papers.pisot.Pisot.Native
