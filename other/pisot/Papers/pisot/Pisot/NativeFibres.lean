/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.MefFactor
public import Papers.pisot.Pisot.FibreRank
public import Papers.pisot.Pisot.AlgebraHistoryCollision
public import Papers.pisot.Pisot.AlgebraRegularPackets
public import Papers.pisot.Pisot.ObservationEndpoints

public section

/-! Actual finite history fibres have constant positive Haar-a.e. cardinal.
Distinct histories in almost every fibre have no common level-zero tile.
The conclusions use the constructed native phase, its genuine affine
inflation and contraction of actual shared parent tiles. -/

noncomputable section
open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
  {hp : IsPrimitive σ} {hl : IsPerronLength σ β ℓ}

/-- Distinct histories whose level-zero rows share a tile containing zero in its interior. -/
def CentralHistoryCollision (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ)
    (x y : NativeHistory hp hl) : Prop :=
  x ≠ y ∧ ∃ a : ℝ, ∃ i : Letter, nativeTileAt σ ℓ (x.val 0) a i ∧
    nativeTileAt σ ℓ (y.val 0) a i ∧ a < 0 ∧ 0 < a+ℓ i

namespace NativeTorusLift
variable (d : NativeTorusLift σ β ℓ)
  [MeasurableSpace d.historyGroup] [BorelSpace d.historyGroup]

theorem null_central_history_collisions (hβ : 1 < β) (o : NativeHistory hp hl) :
    (d.historyHaar : Measure d.historyGroup)
      (Papers.pisot.Pisot.Fibres.relationPhases (d.historyFactor (zero_lt_one.trans hβ).ne' o)
        (CentralHistoryCollision hp hl)) = 0 := by
  let : MetricSpace (NativeHistory hp hl) := metrizableSpaceMetric (NativeHistory hp hl)
  let hb := (zero_lt_one.trans hβ).ne'
  apply Papers.pisot.Pisot.Fibres.null_relationPhases_of_contraction
    (d.historyFactor hb o) (d.historyFactor hb o).continuous
    (d.finite_historyFactor_fibre hβ o) (d.historyHaar : Measure d.historyGroup)
    (d.affineInflation hb o) (d.historyHaar_inflation hb o)
    (NativeHistory.inflation hp hl) (NativeHistory.inflation hp hl).injective
    (d.historyFactor_inflation hb o) (CentralHistoryCollision hp hl)
    (fun _ _ h => h.1)
  rintro x y ⟨_,a,i,hx,hy,ha,he⟩
  exact NativeHistory.shared_parent_distance_tendsto hβ x y hx hy ha he ⟨id,continuous_id⟩

theorem ae_history_noCommon (hβ : 1 < β) (o : NativeHistory hp hl) :
    let hb := (zero_lt_one.trans hβ).ne'
    ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup),
      ∀ x y : NativeHistory hp hl, d.historyFactor hb o x = g →
        d.historyFactor hb o y = g → x ≠ y →
        NoCommonNativeTile σ ℓ (x.val 0) (y.val 0) := by
  let hb := (zero_lt_one.trans hβ).ne'
  let p := d.historyFactor hb o
  let φ := NativeHistory.flow hp hl hb
  let ψ := d.historyRotationFlow
  let B := Papers.pisot.Pisot.Fibres.relationPhases p (CentralHistoryCollision hp hl)
  have hnull : (d.historyHaar : Measure d.historyGroup) B = 0 :=
    d.null_central_history_collisions hβ o
  have hq (q : ℚ) : ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup), ψ (q:ℝ) g ∉ B := by
    apply ae_iff.mpr
    simpa only [not_not,ψ,Set.preimage] using (d.measurePreserving_historyRotation
        (q:ℝ)).preimage_null hnull
  have hall : ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup),
      ∀ q : ℚ, ψ (q:ℝ) g ∉ B := ae_all_iff.mpr hq
  filter_upwards [hall] with g hg
  intro x y hx hy hne i a hxa hya
  obtain ⟨q,haq,hqe⟩ := exists_rat_btwn (show a < a+ℓ i by linarith [hl.1 i])
  have htiles (z : NativeHistory hp hl) (hz : nativeTileAt σ ℓ (z.val 0) a i) :
      nativeTileAt σ ℓ ((φ (q:ℝ) z).val 0) (a-(q:ℝ)) i := by
    change nativeTileAt σ ℓ (translate σ ℓ ((q:ℝ)/β^0) (z.val 0)) (a-(q:ℝ)) i
    rw [pow_zero,div_one,Papers.pisot.Pisot.Observation.nativeTileAt_translate_iff σ ℓ hl.1]
    simpa using hz
  apply hg q
  refine ⟨φ (q:ℝ) x,φ (q:ℝ) y,?_,?_,?_,a-(q:ℝ),i,
    htiles x hxa,htiles y hya,by linarith,by linarith⟩
  · change d.historyFactor hb o (NativeHistory.flow hp hl hb (q:ℝ) x) = _
    rw [d.historyFactor_flow,hx]
    rfl
  · change d.historyFactor hb o (NativeHistory.flow hp hl hb (q:ℝ) y) = _
    rw [d.historyFactor_flow,hy]
    rfl
  · exact (φ.toHomeomorph (q:ℝ)).injective.ne hne

theorem exists_ae_positive_history_card (hβ : 1 < β) (o : NativeHistory hp hl) :
    let hb := (zero_lt_one.trans hβ).ne'
    ∃ c : ℕ, 0 < c ∧ ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup),
      ((d.historyFactor hb o) ⁻¹' {g}).encard = c := by
  let : MetricSpace (NativeHistory hp hl) := metrizableSpaceMetric (NativeHistory hp hl)
  let hb := (zero_lt_one.trans hβ).ne'
  exact Papers.pisot.Pisot.Fibres.exists_ae_positive_fibre_card (d.historyFactor hb o)
    (d.historyFactor hb o).continuous (d.historyFactor_surjective hb o)
    (d.finite_historyFactor_fibre hβ o) (NativeHistory.flow hp hl hb) d.historyRotationFlow
    (d.historyFactor_flow hb o) d.historyHaar d.measurePreserving_historyRotation
        d.historyHaar_unique

/-- A dense set of complete finite fibres has pairwise disjoint native rows.
No finite-rank or disjointness hypothesis has been supplied from outside. -/
theorem exists_dense_disjoint_history_fibres (hβ : 1 < β) (o : NativeHistory hp hl) :
    let hb := (zero_lt_one.trans hβ).ne'
    let p := d.historyFactor hb o
    let u : C(NativeHistory hp hl,Suspension σ ℓ) :=
        ⟨fun x => x.val 0,NativeHistory.continuous_level 0⟩
    ∃ c : ℕ, 0 < c ∧
      (∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup), (p ⁻¹' {g}).encard = c) ∧
      Dense (disjointRegularPhases p u c) := by
  let hb := (zero_lt_one.trans hβ).ne'
  obtain ⟨c,hc,hcard⟩ := d.exists_ae_positive_history_card hβ o
  refine ⟨c,hc,hcard,?_⟩
  apply MeasureTheory.Measure.dense_of_ae (μ := (d.historyHaar : Measure d.historyGroup))
  filter_upwards [hcard,d.ae_history_noCommon hβ o] with g hcard hdis
  exact ⟨hcard,hdis⟩

end NativeTorusLift
end Papers.pisot.Pisot.Native
