/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraPatchPacking

public section

/-! Closedness of the absence of a common positioned tile among rows with
the same constructed coarse torus phase. -/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Filter Papers.pisot.Pisot.Geometry
open scoped Topology

/-- No tile of either row has the same start and label in the other row. -/
@[expose]
def NoCommonNativeTile (σ : Substitution) (ℓ : Letter → ℝ) (z w : Suspension σ ℓ) : Prop :=
  ∀ i a, nativeTileAt σ ℓ z a i → ¬nativeTileAt σ ℓ w a i

theorem NoCommonNativeTile.ne {σ : Substitution} {ℓ : Letter → ℝ} {z w : Suspension σ ℓ}
    (h : NoCommonNativeTile σ ℓ z w) : z ≠ w := by
  rintro rfl
  obtain ⟨p,hp⟩ : ∃ p : CoverRow σ, Quot.mk (roofRelation σ ℓ) p = z := Quot.exists_rep _
  have ht : nativeTileAt σ ℓ z (-p.2) (p.1.val 0) := ⟨p,hp,rfl,rfl⟩
  exact h _ _ ht ht

/-- An actual vertex of a native row persists nearby with its specified label
in an open neighbourhood of that row. The starting position can move. -/
theorem exists_open_nearby_native_start {σ : Substitution} {ℓ : Letter → ℝ}
    {z : Suspension σ ℓ} {a : ℝ} {i : Letter} (h : nativeTileAt σ ℓ z a i) {r : ℝ} (hr : 0 < r) :
    ∃ U : Set (Suspension σ ℓ), IsOpen U ∧ z ∈ U ∧
      ∀ y ∈ U, ∃ b : ℝ, dist b a < r ∧ nativeTileAt σ ℓ y b i := by
  let C : Set (CoverRow σ) := {p | dist (-p.2) a < r ∧ p.1.val 0 = i}
  have hc : Continuous (fun p : CoverRow σ ↦ p.1.val 0) :=
    (continuous_apply (0:ℤ)).comp (continuous_subtype_val.comp continuous_fst)
  have hC : IsOpen C := (isOpen_lt (continuous_snd.neg.dist continuous_const)
      continuous_const).inter
    ((isOpen_discrete ({i} : Set Letter)).preimage hc)
  let Q : CoverRow σ → Suspension σ ℓ := Quot.mk (roofRelation σ ℓ)
  refine ⟨Q '' C,(isOpenQuotientMap_nativeSuspension σ ℓ).isOpenMap _ hC,?_,?_⟩
  · obtain ⟨p,hp,ha,hi⟩ := h
    exact ⟨p,⟨by simpa [ha] using hr,hi⟩,hp⟩
  · rintro y ⟨p,hp,rfl⟩
    exact ⟨-p.2,hp.1,p,rfl,rfl,hp.2⟩

theorem NativeTorusLift.isClosed_phase_noCommon {σ : Substitution} {β : ℝ}
    {ℓ : Letter → ℝ} (d : NativeTorusLift σ β ℓ) :
    IsClosed {p : Suspension σ ℓ × Suspension σ ℓ |
      d.phase p.1 = d.phase p.2 ∧ NoCommonNativeTile σ ℓ p.1 p.2} := by
  classical
  obtain ⟨D,hD,hnear⟩ := d.finite_native_start_offsets 1
  obtain ⟨r,hr,hsep⟩ := exists_spacing_of_finite_offsets hD (η:=1) zero_lt_one
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨z,w⟩ hbad
  by_cases hd : d.phase z=d.phase w
  · have hn : ¬NoCommonNativeTile σ ℓ z w := fun h ↦ hbad ⟨hd,h⟩
    simp only [NoCommonNativeTile, not_forall, not_not] at hn
    obtain ⟨i,a,hz,hw⟩ := hn
    obtain ⟨U,hU,hzU,hnearU⟩ := exists_open_nearby_native_start hz hr
    obtain ⟨V,hV,hwV,hnearV⟩ := exists_open_nearby_native_start hw hr
    apply Filter.mem_of_superset (prod_mem_nhds (hU.mem_nhds hzU) (hV.mem_nhds hwV))
    intro q hq hqbad
    obtain ⟨u,hu,hzu⟩ := hnearU q.1 hq.1
    obtain ⟨v,hv,hwv⟩ := hnearV q.2 hq.2
    have heq : u=v := by
      by_contra hne
      have hfar := hsep u v hne (fun hlt ↦ hnear hqbad.1 hzu hwv (by
        simpa only [Real.dist_eq] using hlt.le))
      have htri := dist_triangle_right u v a
      linarith
    exact hqbad.2 i u hzu (heq ▸ hwv)
  · have hopen : IsOpen {p : Suspension σ ℓ × Suspension σ ℓ | d.phase p.1 ≠ d.phase p.2} :=
      (isClosed_eq (d.continuous_phase.comp continuous_fst) (d.continuous_phase.comp
          continuous_snd)).isOpen_compl
    exact Filter.mem_of_superset (hopen.mem_nhds hd) (fun q hq hb ↦ hq hb.1)

end Papers.pisot.Pisot.Native
