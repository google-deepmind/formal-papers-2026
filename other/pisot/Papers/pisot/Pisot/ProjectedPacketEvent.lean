/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ObservationNativePacket
public import Papers.pisot.Pisot.GeometryMismatch
public import Papers.pisot.Pisot.NativeResidualCover

public section

/-! # A closed null event detecting native covering-tile discrepancies -/

noncomputable section
namespace Papers.pisot.Pisot.Observation

variable {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize alphabetCard]

open Set Function MeasureTheory Papers.pisot.Pisot.Native Papers.pisot.Pisot.Geometry
open scoped Topology BigOperators

/-- Finite near offsets for actual tile occurrences in arbitrary native
rows of the same coarse torus phase. -/
theorem finite_native_tile_offsets {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) (η : ℝ) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ T U, d.phase T = d.phase U → ∀ s t i j,
      nativeTileAt σ ℓ T s i → nativeTileAt σ ℓ U t j → dist s t < η → s - t ∈ D := by
  obtain ⟨D,hf,hD⟩ := d.exists_finite_near_phase_offsets η
  refine ⟨D,hf,?_⟩
  rintro T U hTU s t i j ⟨⟨x,u⟩,hx,hu,_⟩ ⟨⟨y,v⟩,hy,hv,_⟩ hst
  change -u=s at hu
  change -v=t at hv
  have hphase := (congrArg d.phase hy).trans (hTU.symm.trans (congrArg d.phase hx).symm)
  have he : v-u = s-t := by linarith
  rw [← he]
  exact hD y x v u hphase (by simpa only [he,Real.dist_eq] using hst.le)

theorem zero_summedWindowAtoms_of_no_tile {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (R : ℝ) (rows : Fin c → Suspension σ ℓ) (i : Letter) (u : ℝ)
    (h : ∀ j, ¬ nativeTileAt σ ℓ (rows j) u i) : summedWindowAtoms σ ℓ R rows i u = 0 := by
  simp only [summedWindowAtoms, Finsupp.finsetSum_apply, ← nativeWindowAtoms_eq_return_sum σ ℓ hℓ,
    nativeWindowAtoms_apply, h, and_false, ite_false, Finset.sum_const_zero]

theorem continuous_summedWindowAtoms_probe_at {Y : Type*} [TopologicalSpace Y] {c : ℕ}
    (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (rows : Y → Fin c → Suspension σ ℓ) (hrows : ∀ j, Continuous (fun z ↦ rows z j))
    {R r b : ℝ} (hcap : |b| + r ≤ R) (i : Letter) :
    Continuous (fun z ↦ startProbe r b (summedWindowAtoms σ ℓ R (rows z) i)) := by
  simp only [summedWindowAtoms, map_sum]
  exact continuous_finsetSum _ (fun j _ ↦ (continuous_nativeWindowAtoms_probe σ ℓ hℓ hcap i).comp
      (hrows j))

/-- A closed event contains every real mismatch of a labelled tile through
the origin. It has zero mass for every invariant measure whenever the two
projected finite packets agree up to permutation almost surely. -/
theorem exists_closed_null_native_packet_event
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] (φ : Flow ℝ Y)
    {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ} (d : NativeTorusLift σ β ℓ)
    (hℓ : ∀ i, 0 < ℓ i) {c : ℕ} (P Q : Y → Fin c → Suspension σ ℓ)
    (hP : ∀ j, Continuous (fun y ↦ P y j)) (hQ : ∀ j, Continuous (fun y ↦ Q y j))
    (hphase : ∀ y, ∀ T ∈ range (P y) ∪ range (Q y), ∀ U ∈ range (P y) ∪ range (Q y),
      d.phase T = d.phase U)
    (hagrees : ∀ μ : ProbabilityMeasure Y,
      (∀ t : ℝ, MeasurePreserving (φ t) (μ : Measure Y) μ) →
      ∀ᵐ y ∂(μ : Measure Y), ∃ e : Equiv.Perm (Fin c), ∀ j, P y j = Q y (e j)) :
    ∃ B : Set Y, IsClosed B ∧
      (∀ μ : ProbabilityMeasure Y, (∀ t : ℝ, MeasurePreserving (φ t) (μ : Measure Y) μ) →
        (μ : Measure Y) B = 0) ∧ ∀ y i u, u ∈ Icc (-(ℓ i)) 0 →
      packetNativeProfile σ ℓ (P y) u i ≠ packetNativeProfile σ ℓ (Q y) u i → y ∈ B := by
  let H := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hH (i : Letter) : ℓ i ≤ H := Finset.le_sup' _ (Finset.mem_univ i)
  let I := Icc (-H) 0
  obtain ⟨D,hD,hnear⟩ := finite_native_tile_offsets d 1
  obtain ⟨r,hr,hgap⟩ := exists_spacing_of_finite_offsets hD zero_lt_one
  let R := H + r
  let Δ (y : Y) (i : Letter) := summedWindowAtoms σ ℓ R (P y) i - summedWindowAtoms σ ℓ R (Q y) i
  have hrow (y : Y) (i : Letter) (a : ℝ) (ha : Δ y i a ≠ 0) :
      ∃ T ∈ range (P y) ∪ range (Q y), nativeTileAt σ ℓ T a i := by
    by_contra! hn
    have hp := zero_summedWindowAtoms_of_no_tile σ ℓ hℓ R (P y) i a (fun j ↦ hn _ (Or.inl
        (mem_range_self j)))
    have hq := zero_summedWindowAtoms_of_no_tile σ ℓ hℓ R (Q y) i a (fun j ↦ hn _ (Or.inr
        (mem_range_self j)))
    exact ha (by simp [Δ,hp,hq])
  have htest (i : Letter) (b : ℝ) (hb : b ∈ I) : Continuous (fun y ↦ startProbe r b (Δ y i)) := by
    have hcap : |b|+r ≤ R := by rw [abs_of_nonpos hb.2]; dsimp [R]; linarith [hb.1]
    simp only [Δ,map_sub]
    exact (continuous_summedWindowAtoms_probe_at σ ℓ hℓ P hP hcap i).sub
      (continuous_summedWindowAtoms_probe_at σ ℓ hℓ Q hQ hcap i)
  obtain ⟨B,hB,hcover,hexcl⟩ := exists_closed_mismatch_event Δ (I := I) isCompact_Icc hr htest (by
    intro y i a _ ha u hu hne
    obtain ⟨T,hT,ht⟩ := hrow y i u (Finsupp.mem_support_iff.mp hu)
    obtain ⟨U,hU,hs⟩ := hrow y i a ha
    exact hgap _ _ hne (hnear _ _ (hphase y T hT U hU) _ _ i i ht hs))
  refine ⟨B,hB,?_,?_⟩
  · intro μ hμ
    have hev : ∀ᵐ y ∂(μ : Measure Y), y ∉ B := by
      filter_upwards [hagrees μ hμ] with y hy
      obtain ⟨e,he⟩ := hy
      intro hyB
      obtain ⟨i,hi⟩ := hexcl y hyB
      apply hi
      apply sub_eq_zero.mpr
      change (∑ j, Papers.pisot.Pisot.Geometry.nativeWindowAtoms σ ℓ R (P y j) i) = ∑ j,
          Papers.pisot.Pisot.Geometry.nativeWindowAtoms σ ℓ R (Q y j) i
      simp_rw [he]
      exact Equiv.sum_comp e (fun j ↦ Papers.pisot.Pisot.Geometry.nativeWindowAtoms σ ℓ R (Q y j) i)
    simpa only [ae_iff,not_not,ofPred_mem_eq] using hev
  · intro y i u hu hneq
    have huI : u ∈ I := ⟨(neg_le_neg (hH i)).trans hu.1,hu.2⟩
    have habs : |u| ≤ R := by rw [abs_of_nonpos hu.2]; dsimp [R]; linarith [huI.1]
    apply hcover
    refine ⟨i,u,huI,?_⟩
    change (summedWindowAtoms σ ℓ R (P y) i u - summedWindowAtoms σ ℓ R (Q y) i u) ≠ 0
    rw [summedWindowAtoms_eq_profile σ ℓ hℓ R (P y) u habs i, summedWindowAtoms_eq_profile σ ℓ hℓ
        R (Q y) u habs i]
    omega

end Papers.pisot.Pisot.Observation
