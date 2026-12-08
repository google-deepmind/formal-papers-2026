/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ProjectedPacketFast
public import Papers.pisot.Pisot.ProjectedPacketEvent

public section

/-! # Separation and almost-sure agreement for projected complete history packets -/

noncomputable section
namespace Papers.pisot.Pisot.Observation

open Set Function MeasureTheory Papers.pisot.Pisot.Geometry Papers.pisot.Pisot.Native
open scoped Topology

theorem projected_regular_row_separation {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize
    alphabetCard]
    {X G : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace G] [T2Space G]
    {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ} (d : NativeTorusLift σ β ℓ)
    (hℓ : ∀ i, 0 < ℓ i) (π : C(X, Suspension σ ℓ)) (p : C(X, G))
    (hfiner : ∀ x y, p x = p y → d.phase (π x) = d.phase (π y))
    {c : ℕ} (hdis : RegularRowsTileDisjoint p c π) :
    ∃ δ > 0, ∀ z ∈ regularEnumerations p c, ∀ j k : Fin c, j ≠ k → δ ≤ dist (z.2 j) (z.2 k) := by
  let H := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hH (i : Letter) : ℓ i ≤ H := Finset.le_sup' _ (Finset.mem_univ i)
  let I := Icc (-H) 0
  obtain ⟨D,hD,hnear⟩ := finite_native_tile_offsets d 1
  obtain ⟨r,hr,hgap⟩ := exists_spacing_of_finite_offsets hD zero_lt_one
  let R := H+r
  let atoms (x : X) (i : Letter) := Papers.pisot.Pisot.Geometry.nativeWindowAtoms σ ℓ R (π x) i
  have hat (x : X) (i : Letter) (s : ℝ) (h : atoms x i s ≠ 0) : nativeTileAt σ ℓ (π x) s i :=
    (nativeTileAt_iff_hasNativeTile σ ℓ (π x) s i).mpr
      ((nativeWindowAtoms_ne_zero_iff_hasNativeTile σ ℓ hℓ R (π x) i s).mp h).2
  apply exists_regular_row_separation atoms (I := I) isCompact_Icc hr
  · intro x y hxy i a u _ ha hu hne
    exact hgap u a hne (hnear (π y) (π x) (hfiner y x hxy.symm) u a i i (hat y i u hu)
        (hat x i a ha))
  · intro i b hb
    have hcap : |b|+r ≤ R := by rw [abs_of_nonpos hb.2]; dsimp [R]; linarith [hb.1]
    exact (continuous_nativeWindowAtoms_probe σ ℓ hℓ hcap i).comp π.continuous
  · intro x
    exact exists_nativeWindowAtoms_visible σ ℓ hℓ hH (by dsimp [R]; linarith) (π x)
  · intro z hz j k hjk i s _ hj
    by_contra hk
    exact hdis z hz j k hjk i s (hat _ _ _ hj) (hat _ _ _ hk)

theorem exists_perm_of_equal_ranges {X : Type*} {c : ℕ} (P Q : Fin c → X)
    (hP : Injective P) (h : range P = range Q) : ∃ e : Equiv.Perm (Fin c), ∀ j, P j = Q (e j) := by
  have hchoice (j : Fin c) : ∃ k, Q k = P j := h.subset (mem_range_self j)
  choose e he using hchoice
  have hinj : Injective e := fun i j hij ↦ hP ((he i).symm.trans ((congrArg Q hij).trans (he j)))
  exact ⟨Equiv.ofBijective e hinj.bijective_of_finite, fun j ↦ (he j).symm⟩

/-- Every invariant probability on the actual same-phase pair of complete
packets sees identical projected lists up to a permutation. -/
theorem invariant_ae_permuted_projected_rows
    {X G Ω : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (p : C(X, G)) (c : ℕ) (π : X → Ω) (φ : Flow ℝ X) (ψ : Flow ℝ G)
    (hs : ∀ t, Semiconj p (φ t) (ψ t)) {ρ : ℝ → G} (hd : DenseRange ρ)
    (hrot : ∀ t g, ψ t g = ρ t + g) (m : ProbabilityMeasure G) [Measure.IsAddHaarMeasure
        (m : Measure G)]
    (hcard : ∀ᵐ g ∂(m : Measure G), (p ⁻¹' {g}).encard = c)
    {δ : ℝ} (hδ : 0 < δ)
    (hrows : ∀ v ∈ regularEnumerations p c, ∀ i j : Fin c, i ≠ j → δ ≤ dist (v.2 i) (v.2 j))
    (μ : ProbabilityMeasure (samePhasePairs (packetPhase p c)))
    (hinv : ∀ t : ℝ, MeasurePreserving (samePhaseFlow (packetPhase p c) (completePacketFlow p c
        φ ψ hs) ψ
      (packetPhase_semiconj p c φ ψ hs) t) (μ : Measure _) μ) :
    ∀ᵐ w ∂(μ : Measure (samePhasePairs (packetPhase p c))), ∃ e : Equiv.Perm (Fin c),
      ∀ j, π (w.val.1.val.2 j) = π (w.val.2.val.2 (e j)) := by
  filter_upwards [ae_sameRows_of_invariant_packetPair p c φ ψ hs hd hrot m hcard hδ hrows μ
      hinv] with w hw
  obtain ⟨e,he⟩ := exists_perm_of_equal_ranges _ _ (completePacket_injective hδ hrows w.val.1) hw
  exact ⟨e,fun j ↦ congrArg π (he j)⟩

end Papers.pisot.Pisot.Observation
