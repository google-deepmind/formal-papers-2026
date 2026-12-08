/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.FinalSpectralCharacters
public import Papers.pisot.Pisot.FinalSpectralSingleton

public section

/-! # Spectral transport on the actual inverse history space -/

noncomputable section
open Function Set Filter MeasureTheory
open scoped Topology
namespace Papers.pisot.Pisot.SpectralTransport

/-- A weak limit of time averages gives an invariant Borel probability on
a nonempty compact metrizable real flow. -/
theorem exists_invariant_flow_probability {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : Flow ℝ X) (o : X) :
    ∃ μ : ProbabilityMeasure X, ∀ t, MeasurePreserving (φ t) (μ : Measure X) μ := by
  let L (n : ℕ) : ℝ := (n : ℝ) + 1
  have hL (n : ℕ) : 0 < L n := by dsimp [L]; positivity
  have hlim : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  let ν (n : ℕ) := Geometry.orbitEmpirical φ (L n) (hL n) o
  obtain ⟨μ, k, hk, hm⟩ := CompactSpace.tendsto_subseq ν
  exact ⟨μ, Geometry.measurePreserving_of_tendsto_orbitEmpirical φ (L := L ∘ k) (y := fun _ => o)
    (fun n => hL (k n)) (hlim.comp hk.tendsto_atTop) hm⟩

end Papers.pisot.Pisot.SpectralTransport
namespace Papers.pisot.Pisot.Native.NativeTorusLift

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]
open Papers.pisot.Pisot.SpectralTransport

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ} {hp : IsPrimitive σ}
  {hl : IsPerronLength σ β ℓ} (d : NativeTorusLift σ β ℓ)
  [MeasurableSpace d.historyGroup] [BorelSpace d.historyGroup]
  [MeasurableSpace (NativeHistory hp hl)] [BorelSpace (NativeHistory hp hl)]

/-- Every flow-invariant history probability projects to the normalized
Haar measure of the full history group. -/
theorem historyFactor_measurePreserving (hβ : β ≠ 0) (o : NativeHistory hp hl)
    (μ : ProbabilityMeasure (NativeHistory hp hl))
    (hμ : ∀ t, MeasurePreserving (NativeHistory.flow hp hl hβ t) (μ : Measure _) μ) :
    MeasurePreserving (d.historyFactor hβ o) (μ : Measure _) d.historyHaar := by
  let p := d.historyFactor hβ o
  let ν := μ.map p
  have hm : MeasurePreserving p (μ : Measure _) (ν : Measure _) :=
    p.continuous.measurable.measurePreserving _
  have he : ν = d.historyHaar := d.historyHaar_unique ν fun t =>
    hm.of_semiconj (hμ t) (d.historyFactor_flow hβ o t)
      (d.historyRotationFlow.continuous_toFun t).measurable
  exact he ▸ hm

/-- The measurable inverse makes pullback of the Haar eigenfunctions span
the L² space of the native histories. -/
theorem dense_history_eigenfunctions_of_ae_singleton (hβ : β ≠ 0) (o : NativeHistory hp hl)
    (hs : ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup), ∃! x, d.historyFactor hβ o x = g)
    (μ : ProbabilityMeasure (NativeHistory hp hl))
    (hμ : ∀ t, MeasurePreserving (NativeHistory.flow hp hl hβ t) (μ : Measure _) μ) :
    Dense (↑(Submodule.span ℂ (eigenfunctions (NativeHistory.flow hp hl hβ) SpectralTransport.phase
      (μ : Measure (NativeHistory hp hl)))) :
      Set (Lp ℂ 2 (μ : Measure (NativeHistory hp hl)))) := by
  let p := d.historyFactor hβ o
  have hm := d.historyFactor_measurePreserving hβ o μ hμ
  exact dense_eigenfunctions_pullback SpectralTransport.phase hm hμ
    d.measurePreserving_historyRotation
    (fun t => ae_of_all _ (d.historyFactor_flow hβ o t))
    (surjective_compMeasurePreserving_of_ae_singleton p (d.historyFactor_surjective hβ o) o hm hs)
    d.dense_historyRotation_eigenfunctions

end Papers.pisot.Pisot.Native.NativeTorusLift
