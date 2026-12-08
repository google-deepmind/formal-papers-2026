/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.MefAffine
public import Papers.pisot.Pisot.MefFinite

public section

/-! # A uniformly finite native history rotation factor from the original hypotheses -/

noncomputable section
open Set Function MeasureTheory TopologicalSpace
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}

namespace NativeTorusLift

variable (d : NativeTorusLift σ β ℓ) {hp : IsPrimitive σ} {hl : IsPerronLength σ β ℓ}

theorem historyFactor_fibre_bound (hβ : 1 < β) (o : NativeHistory hp hl) :
    ∃ B : ℕ, ∀ g : d.historyGroup,
      ((d.historyFactor (zero_lt_one.trans hβ).ne' o) ⁻¹' {g}).encard ≤ B := by
  let hb := (zero_lt_one.trans hβ).ne'
  obtain ⟨B,hB⟩ := d.uniform_finite_history_phases hp hl hβ
  refine ⟨B,fun g => ?_⟩
  obtain ⟨x,rfl⟩ := d.historyFactor_surjective hb o g
  have he : d.historyFactor hb o ⁻¹' {d.historyFactor hb o x} =
      {y : NativeHistory hp hl | ∀ n, d.phase (y.val n) = d.phase (x.val n)} := by
    ext y
    exact d.historyFactor_eq_iff hb o y x
  rw [he]
  exact hB _

theorem finite_historyFactor_fibre (hβ : 1 < β) (o : NativeHistory hp hl) (g : d.historyGroup) :
    ((d.historyFactor (zero_lt_one.trans hβ).ne' o) ⁻¹' {g}).Finite := by
  obtain ⟨B,hB⟩ := d.historyFactor_fibre_bound hβ o
  exact (encard_le_coe_iff_finite_ncard_le.mp (hB g)).1

/-- Raw phase histories of the inverse history inflation just drop coordinate zero. -/
theorem historyPhases_deflation (x : NativeHistory hp hl) :
    d.historyPhases ((NativeHistory.inflation hp hl).symm x) = phaseDrop (d.historyPhases x) := rfl

theorem historyFactor_deflation (hβ : β ≠ 0) (o x : NativeHistory hp hl) :
    d.historyFactor hβ o ((NativeHistory.inflation hp hl).symm x) =
      (d.affineInflation hβ o).symm (d.historyFactor hβ o x) := by
  apply (d.affineInflation hβ o).injective
  rw [← d.historyFactor_inflation, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

section Haar

variable [MeasurableSpace d.historyGroup] [BorelSpace d.historyGroup]

/-- Haar probability with normalization on the entire compact history group. -/
def historyHaar : ProbabilityMeasure d.historyGroup :=
  ⟨Measure.addHaarMeasure (⊤ : PositiveCompacts d.historyGroup),
    ⟨Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts d.historyGroup))⟩⟩

instance isAddHaarMeasure_historyHaar : Measure.IsAddHaarMeasure (d.historyHaar : Measure
    d.historyGroup) :=
  Measure.isAddHaarMeasure_addHaarMeasure _

theorem measurePreserving_historyRotation (t : ℝ) :
    MeasurePreserving (d.historyRotationFlow t) (d.historyHaar : Measure d.historyGroup)
        d.historyHaar :=
  measurePreserving_add_left _ _

theorem historyHaar_unique (ν : ProbabilityMeasure d.historyGroup)
    (hν : ∀ t, MeasurePreserving (d.historyRotationFlow t) (ν : Measure d.historyGroup) ν) :
    ν = d.historyHaar :=
  Papers.pisot.Pisot.Geometry.invariant_eq_haar_of_dense_translation_flow d.historyRotationFlow
    d.denseRange_historyRotation (fun _ _ => rfl) d.historyHaar ν hν

theorem historyHaar_inflation (hβ : β ≠ 0) (o : NativeHistory hp hl) :
    MeasurePreserving (d.affineInflation hβ o) (d.historyHaar : Measure d.historyGroup)
        d.historyHaar :=
  d.measurePreserving_affineInflation hβ o _

end Haar
end NativeTorusLift

/-- The nonempty history, full phase, onto rotation and uniform cardinal bound
are all obtained from primitivity, the Pisot condition and positive Perron lengths. -/
theorem exists_native_finite_history_rotation [Nat.AtLeastTwo
    Papers.pisot.Pisot.Native.AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hp : IsPrimitive σ)
    (hP : IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ) :
    ∃ (d : NativeTorusLift σ β ℓ) (o : NativeHistory hp hl) (B : ℕ),
      let hβ := (zero_lt_one.trans hP.2.1).ne'
      let p := d.historyFactor hβ o
      Surjective p ∧ DenseRange d.historyRotation ∧
        (∀ t x, p (NativeHistory.flow hp hl hβ t x) = d.historyRotation t + p x) ∧
        (∀ x, p (NativeHistory.inflation hp hl x) = d.affineInflation hβ o (p x)) ∧
        ∀ g, (p ⁻¹' {g}).encard ≤ B := by
  let hβ := (zero_lt_one.trans hP.2.1).ne'
  obtain ⟨d⟩ := exists_native_torus_lift σ β ℓ hp hP hl
  obtain ⟨o⟩ := NativeHistory.nonempty hp hl hβ
  obtain ⟨B,hB⟩ := d.historyFactor_fibre_bound hP.2.1 o
  exact ⟨d, o, B, d.historyFactor_surjective hβ o, d.denseRange_historyRotation,
    d.historyFactor_flow hβ o, d.historyFactor_inflation hβ o, hB⟩

open Papers.pisot.Pisot.Geometry

namespace NativeHistory

/-- The present tiling of a substitution history. -/
def projection (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ) :
    C(NativeHistory hp hl, Suspension σ ℓ) := ⟨fun x => x.val 0, continuous_level 0⟩

theorem projection_isSemiconjugacy (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ) (hβ : β ≠ 0) :
    Flow.IsSemiconjugacy (projection hp hl) (flow hp hl hβ) (nativeSuspensionFlow σ ℓ) :=
  ⟨(projection hp hl).continuous, level_surjective hp hl hβ 0, fun t x => by
    change translate σ ℓ (t/β^0) (x.val 0) = translate σ ℓ t (x.val 0)
    simp⟩

theorem projection_inflation (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ) :
    Semiconj (projection hp hl) (inflation hp hl) (nativeInflation σ β ℓ hp.nonerasing hl) :=
  fun _ => rfl

end NativeHistory

namespace NativeTorusLift
variable (d : NativeTorusLift σ β ℓ) {hp : IsPrimitive σ} {hl : IsPerronLength σ β ℓ}

/-- The unnormalized phase image is the coset of the closed physical subgroup
through the full phase of any chosen history. -/
theorem range_historyPhases (hβ : β ≠ 0) (o : NativeHistory hp hl) :
    range (d.historyPhases (hp := hp) (hl := hl)) =
      {v | v - d.historyPhases o ∈ d.historyGroup} := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact d.historyPhases_sub_mem hβ o x
  · intro hv
    obtain ⟨x,hx⟩ := d.historyFactor_surjective hβ o ⟨v - d.historyPhases o,hv⟩
    exact ⟨x, sub_left_inj.mp (show d.historyPhases x - d.historyPhases o = v - d.historyPhases o
      from congrArg Subtype.val hx)⟩

theorem historyFactor_isSemiconjugacy (hβ : β ≠ 0) (o : NativeHistory hp hl) :
    Flow.IsSemiconjugacy (d.historyFactor hβ o) (NativeHistory.flow hp hl hβ)
        d.historyRotationFlow :=
  ⟨(d.historyFactor hβ o).continuous, d.historyFactor_surjective hβ o, d.historyFactor_flow hβ o⟩

end NativeTorusLift

/-- Both native flow semiconjugacies, dense rotation, uniform finite fibres,
and preservation of the constructed Borel Haar probability under the
descended inflation, with only the original substitution assumptions. -/
theorem exists_native_finite_haar_history_factor [Nat.AtLeastTwo
    Papers.pisot.Pisot.Native.AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hp : IsPrimitive σ)
    (hP : IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ) :
    ∃ (d : NativeTorusLift σ β ℓ) (o : NativeHistory hp hl) (B : ℕ),
      letI : MeasurableSpace d.historyGroup := borel _
      letI : BorelSpace d.historyGroup := ⟨rfl⟩
      let hβ := (zero_lt_one.trans hP.2.1).ne'
      let p := d.historyFactor hβ o
      let φ := NativeHistory.flow hp hl hβ
      let A := d.affineInflation hβ o
      let μ := (d.historyHaar : Measure d.historyGroup)
      Flow.IsSemiconjugacy (NativeHistory.projection hp hl) φ (nativeSuspensionFlow σ ℓ) ∧
        Flow.IsSemiconjugacy p φ d.historyRotationFlow ∧ DenseRange d.historyRotation ∧
        (∀ g, (p ⁻¹' {g}).encard ≤ B) ∧
        Semiconj p (NativeHistory.inflation hp hl) A ∧ MeasurePreserving A μ μ := by
  let hβ := (zero_lt_one.trans hP.2.1).ne'
  obtain ⟨d,o,B,_,hd,_,hA,hB⟩ := exists_native_finite_history_rotation σ β ℓ hp hP hl
  let : MeasurableSpace d.historyGroup := borel _
  let : BorelSpace d.historyGroup := ⟨rfl⟩
  exact ⟨d,o,B,NativeHistory.projection_isSemiconjugacy hp hl hβ,
    d.historyFactor_isSemiconjugacy hβ o, hd, hB, hA, d.historyHaar_inflation hβ o⟩

end Papers.pisot.Pisot.Native
