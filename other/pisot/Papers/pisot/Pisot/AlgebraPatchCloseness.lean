/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraPatchSeparation

public section

/-! Quantitative uniform continuity of the inverse from exact native patches:
an arbitrary continuous metric-valued observation is uniformly close on two
rows agreeing in a sufficiently large central window. -/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Papers.pisot.Pisot.Geometry

theorem windowAtoms_eq_of_agreeOnStarts (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (R : ℝ) (p q : Suspension σ ℓ) (h : agreeOnStarts σ ℓ p q R)
    (i : Letter) : Papers.pisot.Pisot.Native.nativeWindowAtoms σ ℓ hℓ R p i =
        Papers.pisot.Pisot.Native.nativeWindowAtoms σ ℓ hℓ R q i := by
  classical
  ext s
  rw [nativeWindowAtoms_apply σ ℓ hℓ R p i s,nativeWindowAtoms_apply σ ℓ hℓ R q i s]
  by_cases hs : |s| ≤ R
  · simp [hs,h i s hs]
  · simp [hs]

theorem exists_separating_patch_probe (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (z w : Suspension σ ℓ) (hne : z ≠ w) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ f : C(Suspension σ ℓ,ℝ), f z ≠ f w ∧
      ∀ p q, agreeOnStarts σ ℓ p q R → f p = f q := by
  classical
  obtain ⟨i,s,hs⟩ : ∃ i s, ¬(nativeTileAt σ ℓ z s i ↔ nativeTileAt σ ℓ w s i) := by
    by_contra! h
    exact hne (native_starts_ext σ ℓ hℓ z w h)
  let R := |s|+1
  let A := fun v ↦ Papers.pisot.Pisot.Native.nativeWindowAtoms σ ℓ hℓ R v i
  let D := A z - A w
  have hsR : |s| ≤ R := by dsimp [R]; linarith
  have hds : D s ≠ 0 := by
    change (Papers.pisot.Pisot.Native.nativeWindowAtoms σ ℓ hℓ R z i) s -
        (Papers.pisot.Pisot.Native.nativeWindowAtoms σ ℓ hℓ R w i) s ≠ 0
    rw [nativeWindowAtoms_apply,nativeWindowAtoms_apply]
    by_cases ha : nativeTileAt σ ℓ z s i
    · have hb : ¬ nativeTileAt σ ℓ w s i := fun hb ↦ hs (iff_of_true ha hb)
      simp [hsR,ha,hb]
    · have hb : nativeTileAt σ ℓ w s i := by by_contra hh; exact hs (iff_of_false ha hh)
      simp [hsR,ha,hb]
  let S : Set ℝ := (fun t ↦ t-s) '' (D.support : Set ℝ)
  have hS : S.Finite := D.support.finite_toSet.image _
  obtain ⟨r,hr,hsep⟩ := exists_spacing_of_finite_offsets hS (η := 1) zero_lt_one
  let u := min r 1
  have hu : 0 < u := lt_min hr zero_lt_one
  have hcap : |s|+u ≤ R := by dsimp [u,R]; linarith [min_le_right r (1:ℝ)]
  have hdetect := startProbe_detects hu (a := s) (b := s)
    (by simp only [dist_self]; positivity) D hds
    (fun t ht hne ↦ (mul_le_mul_of_nonneg_left (min_le_left r 1) (by positivity)).trans
      (hsep t s hne fun _ ↦ ⟨t,ht,rfl⟩))
  let f : C(Suspension σ ℓ,ℝ) := ⟨fun v ↦ startProbe u s (A v),
    continuous_nativeWindowAtoms_startProbe σ ℓ hℓ R u s hcap i⟩
  refine ⟨R,by dsimp [R]; positivity,f,?_,?_⟩
  · intro he
    have hz : startProbe u s D=0 := by
      change startProbe u s (A z-A w)=0
      rw [map_sub]
      exact sub_eq_zero.mpr he
    rw [hz,abs_zero] at hdetect
    linarith
  · intro p q h
    exact congrArg (startProbe u s) (windowAtoms_eq_of_agreeOnStarts σ ℓ hℓ R p q h i)

/-- Taking `f` to be the identity in any compatible native metric gives the
uniform large-window estimate. The map formulation also handles compact
metric factors without introducing a second topology on the suspension. -/
theorem uniform_closeness_of_agreeOnStarts {E : Type*} [PseudoMetricSpace E]
    (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (f : C(Suspension σ ℓ, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z w, agreeOnStarts σ ℓ z w R → dist (f z) (f w) < ε := by
  classical
  let X := Suspension σ ℓ
  let : CompactSpace X := compactSpace_nativeSuspension σ ℓ hℓ
  let K : Set (X × X) := {p | ε ≤ dist (f p.1) (f p.2)}
  have hK : IsCompact K := (isClosed_le continuous_const
    ((f.continuous.comp continuous_fst).dist (f.continuous.comp continuous_snd))).isCompact
  have hsep (p : K) := exists_separating_patch_probe σ ℓ hℓ p.val.1 p.val.2
    (by intro he; have hp := p.property; change ε ≤ dist (f p.val.1) (f p.val.2) at hp;
        rw [he,dist_self] at hp; linarith)
  choose R hR g hne hag using hsep
  let U (p : K) : Set (X × X) := {q | g p q.1 ≠ g p q.2}
  have hU (p : K) : IsOpen (U p) := (isClosed_eq ((g p).continuous.comp continuous_fst)
    ((g p).continuous.comp continuous_snd)).isOpen_compl
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover U hU (fun q hq ↦ mem_iUnion.mpr ⟨⟨q,hq⟩,hne _⟩)
  let W := ∑ p ∈ T, R p
  refine ⟨W,Finset.sum_nonneg (fun p _ ↦ hR p),fun z w h ↦ ?_⟩
  by_contra! hdist
  obtain ⟨p,hp,hd⟩ := mem_iUnion₂.mp (hT (show (z,w) ∈ K from hdist))
  have hle : R p ≤ W := Finset.single_le_sum (fun p _ ↦ hR p) hp
  exact hd (hag p z w (fun i s hs ↦ h i s (hs.trans hle)))

end Papers.pisot.Pisot.Native
