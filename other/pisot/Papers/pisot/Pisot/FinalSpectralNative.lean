/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.FinalSpectralHistory
public import Papers.pisot.Pisot.FinalSpectralRoof

public section

/-! # Native symbolic and tiling pure point spectrum from singleton history fibres -/

noncomputable section
open Function Set MeasureTheory
namespace Papers.pisot.Pisot.Native.NativeTorusLift

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]
open Papers.pisot.Pisot.SpectralTransport

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ} (d : NativeTorusLift σ β ℓ)
  [MeasurableSpace d.historyGroup] [BorelSpace d.historyGroup]

/-- The native history projects at level zero to the unique invariant
probability of the geometric suspension. Its pullback is a closed invariant
subspace of the history L² space. -/
theorem tilingPurePoint_of_ae_singleton_historyFactor
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ)
    (o : NativeHistory hp hl)
    (hs : ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup),
      ∃! x, d.historyFactor (zero_lt_one.trans hP.2.1).ne' o x = g) :
    TilingPurePoint σ ℓ := by
  let hb := (zero_lt_one.trans hP.2.1).ne'
  let : MeasurableSpace (NativeHistory hp hl) := borel _
  let : BorelSpace (NativeHistory hp hl) := ⟨rfl⟩
  let φ := NativeHistory.flow hp hl hb
  obtain ⟨m, hm⟩ := exists_invariant_flow_probability φ o
  have hd := d.dense_history_eigenfunctions_of_ae_singleton hb o hs m hm
  obtain ⟨ν, hν, huniq⟩ := existsUnique_native_flowInvariantProbability σ β hp hP ℓ hl
  let q := NativeHistory.projection hp hl
  have hq : Measurable q := q.continuous.measurable
  have he (t : ℝ) : Semiconj q (φ t) (translate σ ℓ t) :=
    (NativeHistory.projection_isSemiconjugacy hp hl hb).semiconj t
  have hqm : MeasurePreserving q (m : Measure _) ν := by
    have hi : FlowInvariantProbability σ ℓ ((m : Measure _).map q) :=
      ⟨inferInstance, fun t =>
        (hq.measurePreserving _).of_semiconj (hm t) (he t) (measurable_translate σ ℓ t)⟩
    exact ⟨hq, huniq _ hi⟩
  refine ⟨ν, hν, huniq, ?_⟩
  exact dense_eigenfunctions_factor SpectralTransport.phase hqm hm hν.2
    (fun t => pull_surjective_of_inverse (hν.2 t) (hν.2 (-t))
      (fun z => by rw [← translate_add, neg_add_cancel, translate_zero]))
    (fun t => ae_of_all _ (he t)) hd

/-- The only hypothesis beyond the original substitution data and the
specified full-phase factor is uniqueness of its fibre over Haar-almost
every phase. Both conclusions use the definitions in Pisot.Target. -/
theorem purePoint_of_ae_singleton_historyFactor
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ)
    (o : NativeHistory hp hl)
    (hs : ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup),
      ∃! x, d.historyFactor (zero_lt_one.trans hP.2.1).ne' o x = g) :
    SymbolicPurePoint σ ∧ TilingPurePoint σ ℓ := by
  have ht := d.tilingPurePoint_of_ae_singleton_historyFactor hp hP hl o hs
  exact ⟨symbolicPurePoint_of_tilingPurePoint σ β ℓ hp hP hl ht, ht⟩

/-- Cardinal form of the same interface for the geometric rank argument.
Surjectivity provides a history over every phase. -/
theorem purePoint_of_ae_historyFactor_encard_le_one
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ)
    (o : NativeHistory hp hl)
    (hs : ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup),
      ((d.historyFactor (zero_lt_one.trans hP.2.1).ne' o) ⁻¹' {g}).encard ≤ 1) :
    SymbolicPurePoint σ ∧ TilingPurePoint σ ℓ := by
  apply d.purePoint_of_ae_singleton_historyFactor hp hP hl o
  filter_upwards [hs] with g hg
  obtain ⟨x, hx⟩ := d.historyFactor_surjective (zero_lt_one.trans hP.2.1).ne' o g
  exact ⟨x, hx, fun y hy => (encard_le_one_iff.mp hg) y x hy hx⟩

end Papers.pisot.Pisot.Native.NativeTorusLift
