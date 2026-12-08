/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeFibres
public import Papers.pisot.Pisot.NativePacketRank

public section

/-! The all-level comparison of native closed-chain norms forces the constructed
history phase to be Haar-almost-everywhere one-to-one. -/

noncomputable section
open Set Function MeasureTheory TopologicalSpace
namespace Papers.pisot.Pisot.Native.NativeTorusLift

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
  {hp : IsPrimitive σ} {hl : IsPerronLength σ β ℓ}
  (d : NativeTorusLift σ β ℓ)
  [MeasurableSpace d.historyGroup] [BorelSpace d.historyGroup]

theorem ae_history_fibre_encard_one [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (hP : IsIrreduciblePisot σ β) (hcompare : CycleNormComparison σ)
    (o : NativeHistory hp hl) :
    let hb := (zero_lt_one.trans hP.2.1).ne'
    ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup),
      ((d.historyFactor hb o) ⁻¹' {g}).encard = 1 := by
  let : MeasurableSpace (NativeHistory hp hl) := borel _
  let : BorelSpace (NativeHistory hp hl) := ⟨rfl⟩
  let hb := (zero_lt_one.trans hP.2.1).ne'
  let p := d.historyFactor hb o
  let u : C(NativeHistory hp hl,Suspension σ ℓ) :=
    ⟨fun x => x.val 0,NativeHistory.continuous_level 0⟩
  let φ := NativeHistory.flow hp hl hb
  let F : C(NativeHistory hp hl,NativeHistory hp hl) :=
    ⟨NativeHistory.inflation hp hl,(NativeHistory.inflation hp hl).continuous⟩
  let A : C(d.historyGroup,d.historyGroup) :=
    ⟨d.affineInflation hb o,(d.affineInflation hb o).continuous⟩
  have hfiner (x y : NativeHistory hp hl) (h : p x=p y) :
      d.phase (u x)=d.phase (u y) := (d.historyFactor_eq_iff hb o x y).mp h 0
  obtain ⟨c,hc,hcard,hgood⟩ := d.exists_dense_disjoint_history_fibres hP.2.1 o
  have hdis : RegularRowsTileDisjoint p c u := by
    intro w hw j k hjk
    exact ((d.regularEnumerations_subset_disjointPacketSet p u c hfiner hgood hw).2 j k hjk).2
  have hle := native_packet_rank_le_one σ β ℓ hp hP hl hcompare d u φ
    (fun t x => by change translate σ ℓ (t/β^0) (x.val 0) = _; simp [u])
    p d.historyRotation d.continuous_historyRotation d.denseRange_historyRotation
    (d.historyFactor_flow hb o) hfiner F A
    (NativeHistory.inflation hp hl).bijective (d.affineInflation hb o).injective
    (d.historyFactor_inflation hb o) (fun x => rfl)
    d.historyHaar c hcard hdis
  have hc1 : c=1 := by omega
  simpa only [hc1,Nat.cast_one] using hcard

theorem ae_unique_history [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (hP : IsIrreduciblePisot σ β) (hcompare : CycleNormComparison σ)
    (o : NativeHistory hp hl) :
    let hb := (zero_lt_one.trans hP.2.1).ne'
    ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup),
      ∃! x : NativeHistory hp hl, d.historyFactor hb o x = g := by
  let hb := (zero_lt_one.trans hP.2.1).ne'
  filter_upwards [d.ae_history_fibre_encard_one hP hcompare o] with g hg
  obtain ⟨x,hx⟩ := d.historyFactor_surjective hb o g
  refine ⟨x,hx,fun y hy => ?_⟩
  exact Set.encard_le_one_iff.mp hg.le y x hy hx

end Papers.pisot.Pisot.Native.NativeTorusLift
