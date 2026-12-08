/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ProjectedPacketRegular

public section

/-! # The coincidence-rank bound for a native history realization -/

noncomputable section
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Function Filter MeasureTheory Papers.pisot.Pisot.Geometry Papers.pisot.Pisot.Observation
open scoped Topology

/-- A finite almost-everywhere fibre rank of an inflating compact history
realization of the native Pisot flow is at most one when different
regular histories have tile-disjoint projections. Both signed cycles are
constructed in the native group algebra. -/
theorem native_packet_rank_le_one [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    {X G : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hprim : IsPrimitive σ)
    (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ)
    (hcompare : CycleNormComparison σ)
    (d : NativeTorusLift σ β ℓ) (π : C(X, Suspension σ ℓ)) (φ : Flow ℝ X)
    (hπflow : ∀ t x, π (φ t x) = translate σ ℓ t (π x))
    (p : C(X, G)) (ρ : ℝ →+ G) (hρ : Continuous ρ) (hd : DenseRange ρ)
    (hequiv : ∀ t z, p (φ t z) = ρ t + p z)
    (hfiner : ∀ x y, p x = p y → d.phase (π x) = d.phase (π y))
    (F : C(X, X)) (A : C(G, G)) (hF : Bijective F) (hA : Injective A)
    (hs : Semiconj p F A) (hπ : Semiconj π F (nativeInflation σ β ℓ hprim.nonerasing hlen))
    (m : ProbabilityMeasure G) [Measure.IsAddHaarMeasure (m : Measure G)] (c : ℕ)
    (hcard : ∀ᵐ g ∂(m : Measure G), (p ⁻¹' {g}).encard = c)
    (hdis : RegularRowsTileDisjoint p c π) : c ≤ 1 := by
  classical
  by_contra! hc
  have hpos : 0<c := by omega
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hdense : Dense {g : G | (p ⁻¹' {g}).encard = c} := (m : Measure G).dense_of_ae hcard
  obtain ⟨P,Q,hPQ,i,u,_,hneq⟩ := exists_projected_complete_packets_unequal_tile_multiplicity
    σ β hprim hP ℓ hlen.1 d π φ hπflow p ρ hρ hequiv hfiner hpos hdense 1 zero_lt_one
  have hreg : (regularEnumerations p c).Nonempty := by
    by_contra! h
    have hx := P.property
    simp [completePackets,h] at hx
  obtain ⟨i₁,i₂,z,hover,hfast⟩ := exists_disjoint_parents_of_regular_packet σ β ℓ hprim.nonerasing
    hlen d p π hfiner F A hF hA hs hπ hc hreg hdis
  let : CompactSpace (completePackets p c) :=
    isCompact_iff_compactSpace.mp (isClosed_closure (s := regularEnumerations p c)).isCompact
  let Y := samePhasePairs (packetPhase p c)
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (isClosed_samePhasePairs (packetPhase p
      c)).isCompact
  let ψ : Flow ℝ G :=
    { toFun := fun t g ↦ ρ t+g
      cont' := (hρ.comp continuous_fst).add continuous_snd
      map_add' := fun t s g ↦ by simp [add_assoc]
      map_zero' := fun g ↦ by simp }
  have hψ (t : ℝ) : Semiconj p (φ t) (ψ t) := hequiv t
  let flow := samePhaseFlow (packetPhase p c) (completePacketFlow p c φ ψ hψ) ψ
    (packetPhase_semiconj p c φ ψ hψ)
  let L (w : Y) := π ∘ w.val.1.val.2
  let R (w : Y) := π ∘ w.val.2.val.2
  have hL (j : Fin c) : Continuous (fun w ↦ L w j) := by
    change Continuous (fun w : Y ↦ π (w.val.1.val.2 j))
    fun_prop
  have hR (j : Fin c) : Continuous (fun w ↦ R w j) := by
    change Continuous (fun w : Y ↦ π (w.val.2.val.2 j))
    fun_prop
  have hphase (w : Y) (T : Suspension σ ℓ) (hT : T ∈ range (L w) ∪ range (R w)) :
      ∃ x, π x=T ∧ p x=w.val.1.val.1 := by
    rcases hT with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨_,rfl,completePacket_row_phase w.val.1 j⟩
    · exact ⟨_,rfl,(completePacket_row_phase w.val.2 j).trans w.property.symm⟩
  have hcom (w : Y) (T : Suspension σ ℓ) (hT : T ∈ range (L w) ∪ range (R w))
      (U : Suspension σ ℓ) (hU : U ∈ range (L w) ∪ range (R w)) : d.phase T = d.phase U := by
    obtain ⟨x,rfl,hx⟩ := hphase w T hT
    obtain ⟨y,rfl,hy⟩ := hphase w U hU
    exact hfiner _ _ (hx.trans hy.symm)
  obtain ⟨δ,hδ,hsep⟩ := projected_regular_row_separation d hlen.1 π p hfiner hdis
  obtain ⟨B,hB,hnull,hdet⟩ := exists_closed_null_native_packet_event flow d hlen.1 L R hL hR hcom
    (fun μ hμ ↦ invariant_ae_permuted_projected_rows p c π φ ψ hψ hd (fun _ _ ↦ rfl)
      m hcard hδ hsep μ hμ)
  let w : Y := ⟨(P,Q),hPQ⟩
  let pair := projectedPacketImageIterate p c F A hF hA hs w
  have hi (n : ℕ) (j : Fin c) := projectedPacketImageIterate_rows p c F A hF hA hs π
    (nativeInflation σ β ℓ hprim.nonerasing hlen) hπ w n j
  obtain ⟨C,hne,hcl,hsmall⟩ := exists_small_cycle_of_observed_packet_pair flow hB hnull σ β ℓ hprim
    hP hlen d hpos (L w) (R w)
    (fun j ↦ hcom w _ (Or.inl (mem_range_self _)) _ (Or.inl (mem_range_self j)))
    (fun j ↦ hcom w _ (Or.inl (mem_range_self _)) _ (Or.inr (mem_range_self j)))
    u i hneq L R pair (fun t y j ↦ hπflow t (y.val.1.val.2 j))
    (fun t y j ↦ hπflow t (y.val.2.val.2 j)) (fun n j ↦ (hi n j).1) (fun n j ↦ (hi n j).2) hdet
  exact cut_cycle_excludes_disjoint_overlapping_parents σ β ℓ hP hlen hcompare C hne hcl hsmall
      i₁ i₂ z hover hfast

end Papers.pisot.Pisot.Native
