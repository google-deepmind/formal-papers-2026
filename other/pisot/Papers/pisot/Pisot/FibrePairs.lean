/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Geometry

public section

/-!
# Vanishing measure of very close pairs in finite compact fibres

This is the measure-theoretic obstruction to positive-measure collapsing
pairs. No uniform lower bound on separation of all fibres is assumed.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace Papers.pisot.Pisot.Fibres

variable {X G : Type*} [MetricSpace X] [CompactSpace X]
  [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Phases whose fibre contains two points at distance in the closed interval from `a` to `b`.
-/
def pairBand (p : X → G) (a b : ℝ) : Set G :=
  {z | ∃ x y, p x = z ∧ p y = z ∧ a ≤ dist x y ∧ dist x y ≤ b}

/-- Phases whose fibre contains distinct points at distance at most `ε`. -/
def smallPairs (p : X → G) (ε : ℝ) : Set G :=
  {z | ∃ x y, p x = z ∧ p y = z ∧ x ≠ y ∧ dist x y ≤ ε}

omit [MeasurableSpace G] [BorelSpace G] in
theorem isClosed_pairBand (p : X → G) (hp : Continuous p) (a b : ℝ) :
    IsClosed (pairBand p a b) := by
  let C : Set (X × X) :=
    {v | p v.1 = p v.2 ∧ a ≤ dist v.1 v.2 ∧ dist v.1 v.2 ≤ b}
  have hC : IsClosed C :=
    (isClosed_eq (hp.comp continuous_fst) (hp.comp continuous_snd)).inter
      ((isClosed_le continuous_const (continuous_fst.dist continuous_snd)).inter
        (isClosed_le (continuous_fst.dist continuous_snd) continuous_const))
  have heq : pairBand p a b = (fun v : X × X => p v.1) '' C := by
    ext z
    constructor
    · rintro ⟨x,y,hx,hy,ha,hb⟩
      exact ⟨(x,y), ⟨hx.trans hy.symm,ha,hb⟩,hx⟩
    · rintro ⟨⟨x,y⟩,h,hx⟩
      exact ⟨x,y,hx,h.1.symm.trans hx,h.2.1,h.2.2⟩
  rw [heq]
  exact (hC.isCompact.image (hp.comp continuous_fst)).isClosed

omit [CompactSpace X] [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem smallPairs_eq_union (p : X → G) (ε : ℝ) :
    smallPairs p ε = ⋃ n : ℕ, pairBand p (1 / (n + 1 : ℝ)) ε := by
  ext z
  constructor
  · rintro ⟨x,y,hx,hy,hne,hd⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    exact mem_iUnion.mpr ⟨n,x,y,hx,hy,hn.le,hd⟩
  · intro h
    obtain ⟨n,x,y,hx,hy,ha,hb⟩ := mem_iUnion.mp h
    refine ⟨x,y,hx,hy,?_,hb⟩
    exact dist_pos.mp ((by positivity : (0 : ℝ) < 1/(n+1:ℝ)).trans_le ha)

theorem measurableSet_smallPairs (p : X → G) (hp : Continuous p) (ε : ℝ) :
    MeasurableSet (smallPairs p ε) := by
  rw [smallPairs_eq_union]
  exact MeasurableSet.iUnion (fun n => (isClosed_pairBand p hp _ _).measurableSet)

omit [CompactSpace X] [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem smallPairs_mono (p : X → G) {a b : ℝ} (h : a ≤ b) :
    smallPairs p a ⊆ smallPairs p b := by
  rintro z ⟨x,y,hx,hy,hne,hd⟩
  exact ⟨x,y,hx,hy,hne,hd.trans h⟩

omit [CompactSpace X] [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem iInter_smallPairs_eq_empty (p : X → G)
    (hfinite : ∀ z, (p ⁻¹' {z}).Finite) :
    (⋂ n : ℕ, smallPairs p (1/(n+1:ℝ))) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hall := mem_iInter.mp hz
  obtain ⟨x,y,hx,hy,hne,_⟩ := hall 0
  let s := (hfinite z).toFinset
  have hxmem : x ∈ s := by simpa [s] using hx
  have hymem : y ∈ s := by simpa [s] using hy
  have hs : s.offDiag.Nonempty := ⟨(x,y), Finset.mem_offDiag.mpr ⟨hxmem,hymem,hne⟩⟩
  let δ := s.offDiag.inf' hs (fun v => dist v.1 v.2)
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun v hv =>
    dist_pos.mpr (Finset.mem_offDiag.mp hv).2.2)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨a,b,ha,hb,hab,hd⟩ := hall n
  have hamin : a ∈ s := by simpa [s] using ha
  have hbmin : b ∈ s := by simpa [s] using hb
  have hlow : δ ≤ dist a b := Finset.inf'_le (fun v : X × X => dist v.1 v.2) (show
      (a,b) ∈ s.offDiag from Finset.mem_offDiag.mpr ⟨hamin,hbmin,hab⟩)
  exact (not_lt_of_ge hlow) (hd.trans_lt hn)

theorem measure_smallPairs_tendsto_zero (p : X → G) (hp : Continuous p)
    (hfinite : ∀ z, (p ⁻¹' {z}).Finite) (μ : Measure G) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ => μ (smallPairs p (1/(n+1:ℝ)))) atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ => smallPairs p (1/(n+1:ℝ))) := by
    intro n m hnm
    apply smallPairs_mono p
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  have hmeas (n : ℕ) : MeasurableSet (smallPairs p (1/(n+1:ℝ))) :=
    measurableSet_smallPairs p hp _
  simpa only [iInter_smallPairs_eq_empty p hfinite, measure_empty, Function.comp_def] using
    (MeasureTheory.tendsto_measure_iInter_atTop
      (fun n => (hmeas n).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩)



/-- Phases whose fibre contains an ordered pair satisfying `R`. -/
@[expose] def relationPhases (p : X → G) (R : X → X → Prop) : Set G :=
  {z | ∃ x y, p x = z ∧ p y = z ∧ R x y}

/-- A pair relation which contracts pointwise under an injective inflation
has zero phase measure whenever inflation preserves that measure. The
relation itself need not have been proved measurable. -/
theorem null_relationPhases_of_contraction
    (p : X → G) (hp : Continuous p) (hfinite : ∀ z, (p ⁻¹' {z}).Finite)
    (μ : Measure G) [IsFiniteMeasure μ] (A : G → G) (hA : MeasurePreserving A μ μ)
    (F : X → X) (hF : Function.Injective F) (he : ∀ x, p (F x) = A (p x))
    (R : X → X → Prop) (hne : ∀ x y, R x y → x ≠ y)
    (hcontract : ∀ x y, R x y →
      Tendsto (fun n : ℕ => dist (F^[n] x) (F^[n] y)) atTop (𝓝 0)) :
    μ (relationPhases p R) = 0 := by
  have hiter (n : ℕ) (x : X) : p (F^[n] x) = A^[n] (p x) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', he, ih]
  have hbound (k : ℕ) : μ (relationPhases p R) ≤ μ (smallPairs p (1/(k+1:ℝ))) := by
    let ε : ℝ := 1/(k+1:ℝ)
    have hε : 0 < ε := by dsimp [ε]; positivity
    let tail (N : ℕ) : Set G := ⋂ n : ℕ, ⋂ (_ : N ≤ n), (A^[n]) ⁻¹' smallPairs p ε
    have hmono : Monotone tail := by
      intro N M hNM z hz
      exact mem_iInter.mpr (fun n => mem_iInter.mpr
        (fun hn => mem_iInter.mp (mem_iInter.mp hz n) (hNM.trans hn)))
    have hsub : relationPhases p R ⊆ ⋃ N, tail N := by
      rintro z ⟨x,y,hx,hy,hR⟩
      have hev : ∀ᶠ n : ℕ in atTop, dist (F^[n] x) (F^[n] y) < ε :=
        (hcontract x y hR).eventually (gt_mem_nhds hε)
      obtain ⟨N,hN⟩ := eventually_atTop.mp hev
      refine mem_iUnion.mpr ⟨N, mem_iInter.mpr (fun n => mem_iInter.mpr (fun hn => ?_))⟩
      exact ⟨F^[n] x, F^[n] y, by rw [hiter,hx], by rw [hiter,hy],
        (hF.iterate n).ne (hne x y hR), (hN n hn).le⟩
    calc
      μ (relationPhases p R) ≤ μ (⋃ N, tail N) := measure_mono hsub
      _ = ⨆ N, μ (tail N) := hmono.measure_iUnion
      _ ≤ μ (smallPairs p ε) := iSup_le (fun N => by
        calc
          μ (tail N) ≤ μ ((A^[N]) ⁻¹' smallPairs p ε) :=
            measure_mono (fun z hz => mem_iInter.mp (mem_iInter.mp hz N) le_rfl)
          _ = μ (smallPairs p ε) :=
            (hA.iterate N).measure_preimage ((measurableSet_smallPairs p hp ε).nullMeasurableSet))
  have hz : μ (relationPhases p R) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (measure_smallPairs_tendsto_zero p hp hfinite μ)
      (Eventually.of_forall hbound)
  exact le_antisymm hz bot_le


end Papers.pisot.Pisot.Fibres
