/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraClosedDisjoint
public import Papers.pisot.Pisot.GeometryCompletePackets

public section

/-! Disjoint rows over a dense set of regular phases extend to every phase
by compactness. In exact-cardinality fibres this exhausts the entire fibre,
and disjointness also holds in the closure of the full regular packets. -/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Function Papers.pisot.Pisot.Geometry

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
variable {X G : Type*} [TopologicalSpace X] [CompactSpace X]
variable [TopologicalSpace G] [CompactSpace G] [T2Space G]

/-- Packets in a single fibre whose distinct rows have equal phase and no common tile. -/
@[expose] def disjointPacketSet (d : NativeTorusLift σ β ℓ) (p : C(X, G))
    (u : C(X, Suspension σ ℓ)) (c : ℕ) :
    Set (G × (Fin c → X)) := {v | (∀ i, p (v.2 i) = v.1) ∧ ∀ i j, i ≠ j →
      d.phase (u (v.2 i)) = d.phase (u (v.2 j)) ∧ NoCommonNativeTile σ ℓ (u (v.2 i)) (u (v.2 j))}

omit [CompactSpace X] [CompactSpace G] in
theorem isClosed_disjointPacketSet (d : NativeTorusLift σ β ℓ) (p : C(X, G))
    (u : C(X, Suspension σ ℓ)) (c : ℕ) : IsClosed (disjointPacketSet d p u c) := by
  let Z := G × (Fin c → X)
  let C : Set (Suspension σ ℓ × Suspension σ ℓ) := {w |
    d.phase w.1 = d.phase w.2 ∧ NoCommonNativeTile σ ℓ w.1 w.2}
  let f (i j : Fin c) : Z → Suspension σ ℓ × Suspension σ ℓ := fun v ↦ (u (v.2 i),u (v.2 j))
  have hf (i j) : Continuous (f i j) := (u.continuous.comp ((continuous_apply i).comp
      continuous_snd)).prodMk
    (u.continuous.comp ((continuous_apply j).comp continuous_snd))
  have he : disjointPacketSet d p u c = (⋂ i : Fin c, {v : Z | p (v.2 i) = v.1}) ∩
      ⋂ i : Fin c, ⋂ j : Fin c, ⋂ (_ : i ≠ j), (f i j) ⁻¹' C := by
    ext v
    simp only [disjointPacketSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_ofPred_eq]
    rfl
  rw [he]
  refine (isClosed_iInter (fun i ↦ isClosed_eq (p.continuous.comp
    ((continuous_apply i).comp continuous_snd)) continuous_fst)).inter ?_
  exact isClosed_iInter (fun i ↦ isClosed_iInter (fun j ↦ isClosed_iInter
    (fun _ ↦ d.isClosed_phase_noCommon.preimage (hf i j))))

/-- The dense input contains full fibres with their actual cardinality and
the absence of a positioned common tile between distinct observations. -/
@[expose] def disjointRegularPhases (p : C(X, G)) (u : C(X, Suspension σ ℓ))
    (c : ℕ) : Set G :=
  {g | (p ⁻¹' {g}).encard = c ∧ ∀ x y, p x=g → p y=g → x≠y → NoCommonNativeTile σ ℓ (u x) (u y)}

theorem NativeTorusLift.exists_disjoint_packet_every_phase (d : NativeTorusLift σ β ℓ)
    (p : C(X, G)) (u : C(X, Suspension σ ℓ)) (c : ℕ)
    (hphase : ∀ x y, p x = p y → d.phase (u x) = d.phase (u y))
    (hgood : Dense (disjointRegularPhases p u c)) (g : G) :
    ∃ v : Fin c → X, (g, v) ∈ disjointPacketSet d p u c := by
  classical
  let S := disjointPacketSet d p u c
  have hclosed : IsClosed (Prod.fst '' S) := ((isClosed_disjointPacketSet d p u c).isCompact.image
    continuous_fst).isClosed
  have hsub : disjointRegularPhases p u c ⊆ Prod.fst '' S := by
    rintro t ⟨hcard,hdis⟩
    let T := p ⁻¹' {t}
    change T.encard = c at hcard
    let : Fintype T := (encard_ne_top_iff.mp (by rw [hcard]; simp)).fintype
    have hT : Fintype.card T = c := by exact_mod_cast T.coe_fintypeCard.trans hcard
    let e : Fin c ≃ T := (Fintype.equivFinOfCardEq hT).symm
    let rows := fun i ↦ (e i).val
    have hrow (i : Fin c) : p (rows i)=t := (e i).property
    have hinj : Injective rows := Subtype.val_injective.comp e.injective
    refine ⟨(t,rows),⟨hrow,fun i j hij ↦ ?_⟩,rfl⟩
    exact ⟨hphase _ _ ((hrow i).trans (hrow j).symm),hdis _ _ (hrow i) (hrow j) (hinj.ne hij)⟩
  obtain ⟨⟨t,rows⟩,hrows,ht⟩ := closure_minimal hsub hclosed (hgood g)
  exact ⟨rows,ht ▸ hrows⟩

theorem NativeTorusLift.regularEnumerations_subset_disjointPacketSet (d : NativeTorusLift σ β ℓ)
    (p : C(X, G)) (u : C(X, Suspension σ ℓ)) (c : ℕ)
    (hphase : ∀ x y, p x = p y → d.phase (u x) = d.phase (u y))
    (hgood : Dense (disjointRegularPhases p u c)) :
    regularEnumerations p c ⊆ disjointPacketSet d p u c := by
  classical
  intro v hv
  obtain ⟨b,hb⟩ := d.exists_disjoint_packet_every_phase p u c hphase hgood v.1
  obtain ⟨hbphase,hbdis⟩ := hb
  have hbi : Injective b := by
    intro i j he
    by_contra hij
    exact (hbdis i j hij).2.ne (congrArg u he)
  have heq : Set.range b = p ⁻¹' {v.1} := by
    apply (finite_range b).eq_of_subset_of_encard_le
    · rintro _ ⟨j,rfl⟩
      exact hbphase j
    · rw [← hv.2,← Set.image_univ (f := v.2),hv.1.encard_image,encard_univ]
      exact hbi.encard_range.ge
  have hph (i : Fin c) : p (v.2 i)=v.1 := hv.2.subset (mem_range_self i)
  refine ⟨hph,fun i j hij ↦ ?_⟩
  obtain ⟨s,hs⟩ : v.2 i ∈ Set.range b := heq.symm ▸ hph i
  obtain ⟨t,ht⟩ : v.2 j ∈ Set.range b := heq.symm ▸ hph j
  have hst : s ≠ t := by
    rintro rfl
    exact hij (hv.1 (hs.symm.trans ht))
  exact hs ▸ ht ▸ hbdis s t hst

theorem NativeTorusLift.completePacket_noCommon (d : NativeTorusLift σ β ℓ)
    (p : C(X, G)) (u : C(X, Suspension σ ℓ)) (c : ℕ)
    (hphase : ∀ x y, p x = p y → d.phase (u x) = d.phase (u y))
    (hgood : Dense (disjointRegularPhases p u c)) (v : completePackets p c)
    {i j : Fin c} (hij : i ≠ j) : NoCommonNativeTile σ ℓ (u (v.val.2 i)) (u (v.val.2 j)) := by
  have hv := closure_minimal (d.regularEnumerations_subset_disjointPacketSet p u c hphase hgood)
    (isClosed_disjointPacketSet d p u c) v.property
  exact (hv.2 i j hij).2

end Papers.pisot.Pisot.Native
