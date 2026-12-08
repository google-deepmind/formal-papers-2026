/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ProjectedPacketInflation
public import Papers.pisot.Pisot.NativeObservedSmallCycle

public section

/-! # A disjoint pair of actual parents from two distinct regular history rows -/

noncomputable section
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Function Papers.pisot.Pisot.Geometry

/-- In each genuine complete regular fibre, different histories have no
common projected native tile of the same letter and physical start. -/
@[expose] def RegularRowsTileDisjoint {X G : Type*} [TopologicalSpace X]
    [TopologicalSpace G]
    {σ : Substitution} {ℓ : Letter → ℝ} (p : C(X, G)) (c : ℕ) (π : X → Suspension σ ℓ) : Prop :=
  ∀ w ∈ regularEnumerations p c, ∀ j k : Fin c, j ≠ k → ∀ i s,
    nativeTileAt σ ℓ (π (w.2 j)) s i → ¬ nativeTileAt σ ℓ (π (w.2 k)) s i

/-- At time zero the parent crossing each row's cut has a strictly negative
start and a nonnegative end. Their overlap therefore has positive length.
All child occurrences in a common prefix position are literal common tiles. -/
theorem exists_disjoint_parents_of_rows
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hσ : Nonerasing σ)
    (hlen : IsPerronLength σ β ℓ) (d : NativeTorusLift σ β ℓ) (T U : Suspension σ ℓ)
    (hphase : d.phase T = d.phase U)
    (hdis : ∀ n i s, nativeTileAt σ ℓ ((nativeInflation σ β ℓ hσ hlen)^[n] T) s i →
      ¬ nativeTileAt σ ℓ ((nativeInflation σ β ℓ hσ hlen)^[n] U) s i) :
    ∃ i j z, PositiveParentOverlap ℓ i j z ∧ DisjointParentDescendants σ i j z := by
  obtain ⟨x,rfl⟩ := Quot.exists_rep T
  obtain ⟨y,rfl⟩ := Quot.exists_rep U
  let A := crossingParent σ ℓ hlen.1 x 0
  let B := crossingParent σ ℓ hlen.1 y 0
  have hA := (crossingParent_eq_iff σ ℓ hlen.1 x 0 A.1 A.2).mp (by rfl)
  have hB := (crossingParent_eq_iff σ ℓ hlen.1 y 0 B.1 B.2).mp (by rfl)
  obtain ⟨z,hz⟩ := onPopulationGrid_of_same_phase d hphase hA.1 hB.1
  refine ⟨A.2,B.2,z,⟨max 0 (physicalHeight ℓ z),-A.1,?_,le_max_left _ _,?_,le_max_right _ _,?_⟩,?_⟩
  · apply max_lt
    · linarith [hA.2.1]
    · linarith [hB.2.1]
  · linarith [hA.2.2]
  · linarith [hB.2.2]
  intro n e heA heB
  obtain ⟨v,i⟩ := e
  obtain ⟨p,q,hp,hv⟩ := (mem_occurrences_iff _ _ _ _).mp heA
  obtain ⟨p',q',hp',hv'⟩ := (mem_occurrences_iff _ _ _ _).mp heB
  let s := β^n*A.1 + physicalHeight ℓ v
  apply hdis n i s
  · apply (nativeTileAt_iff_hasNativeTile σ ℓ _ s i).mpr
    apply (hasNativeTile_iterate_nativeInflation_iff σ β ℓ hσ hlen _ n i s).mpr
    refine ⟨A.2,A.1,p,q,(nativeTileAt_iff_hasNativeTile σ ℓ _ _ _).mp hA.1,hp,?_⟩
    simp [s,hv]
  · apply (nativeTileAt_iff_hasNativeTile σ ℓ _ s i).mpr
    apply (hasNativeTile_iterate_nativeInflation_iff σ β ℓ hσ hlen _ n i s).mpr
    refine ⟨B.2,B.1,p',q',(nativeTileAt_iff_hasNativeTile σ ℓ _ _ _).mp hB.1,hp',?_⟩
    rw [show s=β^n*A.1+physicalHeight ℓ v from rfl, hv', map_add,
        physicalHeight_iterate_pushPopulation σ β ℓ hlen, ← hz]
    ring

/-- Bijectivity of the history inflation sends every regular enumeration
onto a regular enumeration. Thus regular tile disjointness at one level
supplies all positive levels of the disjoint-parent condition. -/
theorem exists_disjoint_parents_of_regular_packet
    {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hσ : Nonerasing σ)
    (hlen : IsPerronLength σ β ℓ) (d : NativeTorusLift σ β ℓ) (p : C(X, G))
    (π : X → Suspension σ ℓ) (hfiner : ∀ x y, p x = p y → d.phase (π x) = d.phase (π y))
    (F : C(X, X)) (A : C(G, G)) (hF : Bijective F) (hA : Injective A) (hs : Semiconj p F A)
    (hπ : Semiconj π F (nativeInflation σ β ℓ hσ hlen)) {c : ℕ} (hc : 1 < c)
    (hreg : (regularEnumerations p c).Nonempty) (hdis : RegularRowsTileDisjoint p c π) :
    ∃ i j z, PositiveParentOverlap ℓ i j z ∧ DisjointParentDescendants σ i j z := by
  obtain ⟨w,hw⟩ := hreg
  let j : Fin c := ⟨0,by omega⟩
  let k : Fin c := ⟨1,hc⟩
  have hjk : j ≠ k := by intro h; have hh := congrArg Fin.val h; change 0=1 at hh; omega
  have hphase (a : Fin c) : p (w.2 a) = w.1 := hw.2.subset (mem_range_self a)
  have hiter (n : ℕ) : ((A^[n]) w.1, fun t ↦ (F^[n]) (w.2 t)) ∈ regularEnumerations p c := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      simpa only [iterate_succ_apply', Function.comp_def] using
        (mapsTo_regular_packet_image p c F A hF hA hs ih)
  refine exists_disjoint_parents_of_rows σ β ℓ hσ hlen d _ _
    (hfiner _ _ ((hphase j).trans (hphase k).symm)) ?_
  intro n i s
  rw [← (hπ.iterate_right n) (w.2 j), ← (hπ.iterate_right n) (w.2 k)]
  exact hdis _ (hiter n) j k hjk i s

end Papers.pisot.Pisot.Native
