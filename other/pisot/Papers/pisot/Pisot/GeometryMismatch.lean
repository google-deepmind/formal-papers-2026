/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.GeometryCompletePackets
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

public section

/-!
# Closed detection of mismatching tile starts

For each color record the signed difference of the two packets' counting
measures on a bounded window. A triangular test around an isolated unmatched
start detects at least half its height. Finitely many centers cover the compact
window in which a mismatch matters. Their superlevel sets give a closed event
that also detects starts exactly on the boundary of the window.
-/

open MeasureTheory Set Function
open scoped Topology BigOperators

namespace Papers.pisot.Pisot.Geometry

noncomputable section

/-- Finitely many allowed near offsets give a uniform gap for distinct
positions. The offset zero is allowed in the finite list. -/
theorem exists_spacing_of_finite_offsets {D : Set ℝ} (hD : D.Finite) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ a b : ℝ, a ≠ b → (dist a b < η → a - b ∈ D) → 2 * r ≤ dist a b := by
  have hopen : IsOpen ((D \ {0})ᶜ) := (hD.sdiff.isClosed).isOpen_compl
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simp)
  refine ⟨min η d / 2, by positivity, ?_⟩
  intro a b hab hlocal
  by_contra! hnear
  have hmin : dist a b < min η d := by linarith
  have hmem : a - b ∈ D \ {0} :=
    ⟨hlocal (hmin.trans_le (min_le_left _ _)), sub_ne_zero.mpr hab⟩
  apply hball _ hmem
  simpa [Metric.mem_ball, Real.dist_eq] using hmin.trans_le (min_le_right _ _)

/-- Test a finite signed counting measure against `max 0 (r - dist x center)`. -/
@[expose] def startProbe (r center : ℝ) : (ℝ →₀ ℤ) →+ ℝ :=
  Finsupp.liftAddHom fun u ↦
    { toFun := fun k ↦ (k : ℝ) * max 0 (r - dist u center)
      map_zero' := by simp
      map_add' := by intro a b; simp [add_mul] }

theorem startProbe_detects {r a b : ℝ} (hr : 0 < r) (hnear : dist a b < r / 2)
    (d : ℝ →₀ ℤ) (ha : d a ≠ 0)
    (hsep : ∀ u ∈ d.support, u ≠ a → 2 * r ≤ dist u a) :
    r / 2 ≤ |startProbe r b d| := by
  classical
  have hsum : startProbe r b d = (d a : ℝ) * max 0 (r - dist a b) := by
    change (∑ u ∈ d.support, (d u : ℝ) * max 0 (r - dist u b)) = _
    apply Finset.sum_eq_single a
    · intro u hu hua
      have htri := dist_triangle_right u a b
      have hfar := hsep u hu hua
      have huB : r - dist u b ≤ 0 := by linarith
      simp [max_eq_left huB]
    · intro hn
      exact (hn (Finsupp.mem_support_iff.mpr ha)).elim
  rw [hsum, abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) (r - dist a b))]
  have hcoeff : (1 : ℝ) ≤ |(d a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  calc
    r / 2 ≤ max 0 (r - dist a b) := le_max_of_le_right (by linarith)
    _ ≤ _ := le_mul_of_one_le_left (le_max_left _ _) hcoeff

/-- A finite collection of continuous start tests gives a closed superset of
all configurations with a nonzero multiplicity difference inside `I`. Every
configuration in the closed set has at least one nonzero color difference. -/
theorem exists_closed_mismatch_event {Y A : Type*} [TopologicalSpace Y] [Finite A]
    (D : Y → A → ℝ →₀ ℤ) {I : Set ℝ} (hI : IsCompact I) {r : ℝ} (hr : 0 < r)
    (htest : ∀ i b, b ∈ I → Continuous (fun w ↦ startProbe r b (D w i)))
    (hsep : ∀ w i a, a ∈ I → D w i a ≠ 0 →
      ∀ u ∈ (D w i).support, u ≠ a → 2 * r ≤ dist u a) :
    ∃ B : Set Y, IsClosed B ∧
      {w | ∃ i a, a ∈ I ∧ D w i a ≠ 0} ⊆ B ∧
      ∀ w ∈ B, ∃ i, D w i ≠ 0 := by
  obtain ⟨S, hSI, hfin, hcover⟩ := hI.finite_cover_balls (show 0 < r / 2 by positivity)
  let B : Set Y := ⋃ i : A, ⋃ b ∈ S, {w | r / 2 ≤ |startProbe r b (D w i)|}
  refine ⟨B, isClosed_iUnion_of_finite (fun i ↦ hfin.isClosed_biUnion (fun b hb ↦
    isClosed_le continuous_const (htest i b (hSI hb)).abs)), ?_, ?_⟩
  · rintro w ⟨i, a, haI, ha⟩
    obtain ⟨b, hbS, hab⟩ := mem_iUnion₂.mp (hcover haI)
    exact mem_iUnion_of_mem i (mem_iUnion₂_of_mem hbS
      (startProbe_detects hr hab (D w i) ha (hsep w i a haI ha)))
  · intro w hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    obtain ⟨b, _, hb⟩ := mem_iUnion₂.mp hi
    refine ⟨i, fun heq ↦ ?_⟩
    change r / 2 ≤ |startProbe r b (D w i)| at hb
    rw [heq, map_zero, abs_zero] at hb
    linarith

private theorem sum_rows_eq_of_range_eq {c : ℕ} {X M : Type*} [AddCommMonoid M]
    {a b : Fin c → X} (ha : Injective a) (hb : Injective b) (heq : range a = range b)
    (f : X → M) : ∑ j, f (a j) = ∑ j, f (b j) := by
  classical
  have himage : Finset.univ.image a = Finset.univ.image b := by
    apply Finset.coe_injective
    simpa using heq
  calc
    ∑ j, f (a j) = ∑ x ∈ Finset.univ.image a, f x :=
      (Finset.sum_image (fun _ _ _ _ h ↦ ha h)).symm
    _ = ∑ x ∈ Finset.univ.image b, f x := by rw [himage]
    _ = ∑ j, f (b j) := Finset.sum_image (fun _ _ _ _ h ↦ hb h)

section Packets

variable {X G A : Type*} [TopologicalSpace X] [TopologicalSpace G]

/-- Difference of positioned colored multiplicities on a bounded window,
summing over every row in each packet. -/
def packetDiscrepancy {p : C(X, G)} {c : ℕ} (atoms : X → A → ℝ →₀ ℤ)
    (w : samePhasePairs (packetPhase p c)) (i : A) : ℝ →₀ ℤ :=
  (∑ j, atoms (w.val.1.val.2 j) i) - ∑ j, atoms (w.val.2.val.2 j) i

theorem continuous_packet_startProbe {p : C(X, G)} {c : ℕ} (atoms : X → A → ℝ →₀ ℤ)
    {r b : ℝ} {i : A} (h : Continuous (fun x ↦ startProbe r b (atoms x i))) :
    Continuous (fun w : samePhasePairs (packetPhase p c) ↦
      startProbe r b (packetDiscrepancy atoms w i)) := by
  simp only [packetDiscrepancy, map_sub, map_sum]
  apply Continuous.sub
  · exact continuous_finsetSum _ (fun j _ ↦ h.comp (by fun_prop))
  · exact continuous_finsetSum _ (fun j _ ↦ h.comp (by fun_prop))

end Packets

section RowSpacing

variable {Ω H A : Type*} [MetricSpace Ω] [CompactSpace Ω] [TopologicalSpace H] [T2Space H]
  [Finite A] {p : C(Ω, H)} {c : ℕ}

/-- Distinct same-color starts in the same phase have a uniform gap near
the witness window. This condition compares rows from either packet. -/
@[expose]
def SeparatedStarts (p : C(Ω, H)) (atoms : Ω → A → ℝ →₀ ℤ) (I : Set ℝ) (r : ℝ) : Prop :=
  ∀ x y, p x = p y → ∀ i a u, a ∈ I → atoms x i a ≠ 0 → atoms y i u ≠ 0 →
    u ≠ a → 2 * r ≤ dist u a

/-- Tile-disjoint regular rows have a positive uniform metric separation
when every row has a visible tile, separated starts, and continuous tests. -/
theorem exists_regular_row_separation (atoms : Ω → A → ℝ →₀ ℤ) {I : Set ℝ} (hI : IsCompact I)
    {r : ℝ} (hr : 0 < r) (hspace : SeparatedStarts p atoms I r)
    (htest : ∀ i b, b ∈ I → Continuous (fun x ↦ startProbe r b (atoms x i)))
    (hvisible : ∀ x : Ω, ∃ i a, a ∈ I ∧ atoms x i a ≠ 0)
    (hdisjoint : ∀ v ∈ regularEnumerations p c, ∀ j k : Fin c, j ≠ k →
      ∀ i a, a ∈ I → atoms (v.2 j) i a ≠ 0 → atoms (v.2 k) i a = 0) :
    ∃ δ > 0, ∀ v ∈ regularEnumerations p c, ∀ i j : Fin c, i ≠ j → δ ≤ dist (v.2 i) (v.2 j) := by
  let : CompactSpace (samePhasePairs p) :=
    isCompact_iff_compactSpace.mp (isClosed_samePhasePairs p).isCompact
  let D (w : samePhasePairs p) (i : A) := atoms w.val.1 i - atoms w.val.2 i
  have hrow (w : samePhasePairs p) (i : A) (a : ℝ) (ha : D w i a ≠ 0) :
      ∃ x, p x = p w.val.1 ∧ atoms x i a ≠ 0 := by
    by_contra! hn
    exact ha (by simp [D, hn _ rfl, hn _ w.property.symm])
  have hprobe (i : A) (b : ℝ) (hb : b ∈ I) : Continuous (fun w ↦ startProbe r b (D w i)) := by
    simp only [D, map_sub]
    exact ((htest i b hb).comp continuous_subtype_val.fst).sub
      ((htest i b hb).comp continuous_subtype_val.snd)
  obtain ⟨B, hB, hcover, hdetect⟩ := exists_closed_mismatch_event D hI hr hprobe
    (fun w i a haI ha u hu hua ↦ by
      obtain ⟨x, hx, hxa⟩ := hrow w i a ha
      obtain ⟨y, hy, hyu⟩ := hrow w i u (Finsupp.mem_support_iff.mp hu)
      exact hspace x y (hx.trans hy.symm) i a u haI hxa hyu hua)
  have hpos (w : samePhasePairs p) (hw : w ∈ B) : 0 < dist w.val.1 w.val.2 := by
    obtain ⟨i, hi⟩ := hdetect w hw
    exact dist_pos.mpr fun h ↦ hi (by simp [D, h])
  obtain ⟨δ, hδ, hbound⟩ : ∃ δ > 0, ∀ w ∈ B, δ ≤ dist w.val.1 w.val.2 := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · have hcont : Continuous (fun w : samePhasePairs p ↦ dist w.val.1 w.val.2) :=
        continuous_subtype_val.fst.dist continuous_subtype_val.snd
      obtain ⟨w, hw, hmin⟩ := hB.isCompact.exists_isMinOn h hcont.continuousOn
      exact ⟨_, hpos w hw, isMinOn_iff.mp hmin⟩
  refine ⟨δ, hδ, ?_⟩
  intro v hv j k hjk
  have hphase (n : Fin c) : p (v.2 n) = v.1 := hv.2.subset (mem_range_self n)
  let w : samePhasePairs p := ⟨(v.2 j, v.2 k), (hphase j).trans (hphase k).symm⟩
  obtain ⟨i, a, ha, hja⟩ := hvisible (v.2 j)
  apply hbound w (hcover ?_)
  refine ⟨i, a, ha, ?_⟩
  change atoms (v.2 j) i a - atoms (v.2 k) i a ≠ 0
  simpa only [hdisjoint v hv j k hjk i a ha hja, sub_zero] using hja

omit [CompactSpace Ω] [Finite A] in
/-- A nonzero signed packet coefficient must come from a row at the common
phase, even when several row contributions cancel each other. -/
theorem exists_row_of_packetDiscrepancy_ne_zero (atoms : Ω → A → ℝ →₀ ℤ)
    (w : samePhasePairs (packetPhase p c)) (i : A) (a : ℝ)
    (ha : packetDiscrepancy atoms w i a ≠ 0) :
    ∃ x, p x = w.val.1.val.1 ∧ atoms x i a ≠ 0 := by
  by_contra! hn
  apply ha
  have hphase : w.val.1.val.1 = w.val.2.val.1 := w.property
  have hleft (j : Fin c) := hn _ (completePacket_row_phase w.val.1 j)
  have hright (j : Fin c) := hn _ ((completePacket_row_phase w.val.2 j).trans hphase.symm)
  simp [packetDiscrepancy, hleft, hright]

end RowSpacing

section Occupation

variable {Ω H A : Type*} [MetricSpace Ω] [CompactSpace Ω] [AddGroup H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [CompactSpace H] [TopologicalSpace.MetrizableSpace H]
  [MeasurableSpace H] [BorelSpace H] [Finite A]

/-- A closed event of uniformly vanishing occupation covers every local
multiplicity discrepancy. The row data enter through ordinary triangular
test sums on bounded windows and a positive spacing of distinct starts. -/
theorem exists_closed_uniform_packet_mismatch (p : C(Ω, H)) (c : ℕ)
    (φ : Flow ℝ Ω) (ψ : Flow ℝ H) (hp : ∀ t, Semiconj p (φ t) (ψ t))
    {ρ : ℝ → H} (hd : DenseRange ρ) (hrot : ∀ t x, ψ t x = ρ t + x)
    (m : ProbabilityMeasure H) [Measure.IsAddHaarMeasure (m : Measure H)]
    (hcard : ∀ᵐ g ∂(m : Measure H), (p ⁻¹' {g}).encard = c) {δ : ℝ} (hδ : 0 < δ)
    (hrows : ∀ v ∈ regularEnumerations p c, ∀ i j : Fin c, i ≠ j → δ ≤ dist (v.2 i) (v.2 j))
    (atoms : Ω → A → ℝ →₀ ℤ) {I : Set ℝ} (hI : IsCompact I) {r : ℝ} (hr : 0 < r)
    (htest : ∀ i b, b ∈ I → Continuous (fun x ↦ startProbe r b (atoms x i)))
    (hsep : ∀ (w : samePhasePairs (packetPhase p c)) i a, a ∈ I →
      packetDiscrepancy atoms w i a ≠ 0 → ∀ u ∈ (packetDiscrepancy atoms w i).support,
        u ≠ a → 2 * r ≤ dist u a) :
    ∃ B : Set (samePhasePairs (packetPhase p c)), IsClosed B ∧
      {w | ∃ i a, a ∈ I ∧ packetDiscrepancy atoms w i a ≠ 0} ⊆ B ∧
      ∀ ε > (0 : ℝ), ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ w : samePhasePairs (packetPhase p c),
        L⁻¹ * (∫ t in 0..L, B.indicator (fun _ ↦ (1 : ℝ))
          (samePhaseFlow (packetPhase p c) (completePacketFlow p c φ ψ hp) ψ
            (packetPhase_semiconj p c φ ψ hp) t w)) ≤ ε := by
  obtain ⟨B, hB, hcover, hdetect⟩ := exists_closed_mismatch_event (packetDiscrepancy atoms) hI hr
    (fun i b hb ↦ continuous_packet_startProbe atoms (htest i b hb)) hsep
  refine ⟨B, hB, hcover, fun ε hε ↦ ?_⟩
  apply uniform_completePacket_occupation p c φ ψ hp hd hrot m hcard hδ hrows hB _ hε
  intro w hw heq
  obtain ⟨i, hi⟩ := hdetect w hw
  apply hi
  exact sub_eq_zero.mpr (sum_rows_eq_of_range_eq (completePacket_injective hδ hrows w.val.1)
    (completePacket_injective hδ hrows w.val.2) heq (fun x ↦ atoms x i))

end Occupation

section FiniteOffsets

variable {Ω H A : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [TopologicalSpace.MetrizableSpace Ω]
  [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [CompactSpace H]
  [TopologicalSpace.MetrizableSpace H] [MeasurableSpace H] [BorelSpace H] [Finite A]

/-- The closed mismatch occupation conclusion from finite relative placements
and disjoint regular rows. There is no metric separation hypothesis on rows
or packets, and no assumed closedness or invariant mass of a mismatch event. -/
theorem exists_closed_uniform_packet_mismatch_of_finite_offsets (p : C(Ω, H)) (c : ℕ)
    (φ : Flow ℝ Ω) (ψ : Flow ℝ H) (hp : ∀ t, Semiconj p (φ t) (ψ t))
    {ρ : ℝ → H} (hd : DenseRange ρ) (hrot : ∀ t x, ψ t x = ρ t + x)
    (m : ProbabilityMeasure H) [Measure.IsAddHaarMeasure (m : Measure H)]
    (hcard : ∀ᵐ g ∂(m : Measure H), (p ⁻¹' {g}).encard = c)
    (atoms : Ω → A → ℝ →₀ ℤ) {I : Set ℝ} (hI : IsCompact I) {η : ℝ} (hη : 0 < η)
    (htest : ∀ r, 0 < r → r ≤ η → ∀ i b, b ∈ I →
      Continuous (fun x ↦ startProbe r b (atoms x i)))
    (hvisible : ∀ x : Ω, ∃ i a, a ∈ I ∧ atoms x i a ≠ 0)
    (hdisjoint : ∀ v ∈ regularEnumerations p c, ∀ j k : Fin c, j ≠ k →
      ∀ i a, a ∈ I → atoms (v.2 j) i a ≠ 0 → atoms (v.2 k) i a = 0)
    {offsets : Set ℝ} (hf : offsets.Finite)
    (hlocal : ∀ x y, p x = p y → ∀ i a u, a ∈ I → atoms x i a ≠ 0 → atoms y i u ≠ 0 →
      dist u a < η → u - a ∈ offsets) :
    ∃ B : Set (samePhasePairs (packetPhase p c)), IsClosed B ∧
      {w | ∃ i a, a ∈ I ∧ packetDiscrepancy atoms w i a ≠ 0} ⊆ B ∧
      ∀ ε > (0 : ℝ), ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ w : samePhasePairs (packetPhase p c),
        L⁻¹ * (∫ t in 0..L, B.indicator (fun _ ↦ (1 : ℝ))
          (samePhaseFlow (packetPhase p c) (completePacketFlow p c φ ψ hp) ψ
            (packetPhase_semiconj p c φ ψ hp) t w)) ≤ ε := by
  let : MetricSpace Ω := TopologicalSpace.metrizableSpaceMetric Ω
  obtain ⟨s, hs, hgap⟩ := exists_spacing_of_finite_offsets hf hη
  let r := min s η
  have hr : 0 < r := lt_min hs hη
  have htest' := htest r hr (min_le_right _ _)
  have hspace : SeparatedStarts p atoms I r := by
    intro x y hxy i a u haI hxa hyu hua
    exact (mul_le_mul_of_nonneg_left (min_le_left s η) zero_le_two).trans
      (hgap u a hua (hlocal x y hxy i a u haI hxa hyu))
  obtain ⟨δ, hδ, hrows⟩ :=
    exists_regular_row_separation atoms hI hr hspace htest' hvisible hdisjoint
  apply exists_closed_uniform_packet_mismatch p c φ ψ hp hd hrot m hcard hδ hrows atoms hI hr htest'
  intro w i a haI ha u hu hua
  obtain ⟨x, hx, hxa⟩ := exists_row_of_packetDiscrepancy_ne_zero atoms w i a ha
  obtain ⟨y, hy, hyu⟩ := exists_row_of_packetDiscrepancy_ne_zero atoms w i u
    (Finsupp.mem_support_iff.mp hu)
  exact hspace x y (hx.trans hy.symm) i a u haI hxa hyu hua

end FiniteOffsets


end

end Papers.pisot.Pisot.Geometry
