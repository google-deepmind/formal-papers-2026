/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.GeometryPackets
public import Papers.pisot.Pisot.GeometryRotation
public import Mathlib.Data.Set.Card

public section

/-!
# Closures of complete regular fibers

Use all enumerations by `Fin c` of each regular fiber. The closure lives in
`G × (Fin c → X)`. Equal row sets in this model represent the same unordered
packet. A uniform separation between distinct regular rows prevents collisions
in the closure.
-/

open Set MeasureTheory Function
open scoped Topology

namespace Papers.pisot.Pisot.Geometry

noncomputable section

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]

/-- Enumerations of whole fibers of the specified cardinality. -/
@[expose] def regularEnumerations (p : C(X, G)) (c : ℕ) : Set (G × (Fin c → X)) :=
  {w | Injective w.2 ∧ range w.2 = p ⁻¹' {w.1}}

/-- Ordered representatives of limits of complete regular packets. -/
@[expose] def completePackets (p : C(X, G)) (c : ℕ) : Set (G × (Fin c → X)) :=
  closure (regularEnumerations p c)

/-- The phase coordinate is retained under passage to the closure. -/
@[expose] def packetPhase (p : C(X, G)) (c : ℕ) : C(completePackets p c, G) :=
  ⟨fun w ↦ w.val.1, continuous_fst.comp continuous_subtype_val⟩

/-- Each regular phase occurs already among the generators. Compactness then
puts every phase in the image when the regular phases are dense. -/
theorem packetPhase_surjective_of_dense_regular [CompactSpace X] [CompactSpace G] [T2Space G]
    (p : C(X, G)) (c : ℕ) (hreg : Dense {g : G | (p ⁻¹' {g}).encard = c}) :
    Surjective (packetPhase p c) := by
  classical
  let : CompactSpace (completePackets p c) :=
    isCompact_iff_compactSpace.mp (isClosed_closure (s := regularEnumerations p c)).isCompact
  have hclosed := (isCompact_range (packetPhase p c).continuous).isClosed
  have hsub : {g : G | (p ⁻¹' {g}).encard = c} ⊆ range (packetPhase p c) := by
    intro g hg
    let F := p ⁻¹' {g}
    change F.encard = c at hg
    let : Fintype F := (encard_ne_top_iff.mp (by rw [hg]; simp)).fintype
    have hcard : Fintype.card F = c := by exact_mod_cast F.coe_fintypeCard.trans hg
    let e : Fin c ≃ F := (Fintype.equivFinOfCardEq hcard).symm
    let v := (g, fun i : Fin c ↦ (e i).val)
    have hv : v ∈ regularEnumerations p c := by
      refine ⟨Subtype.val_injective.comp e.injective, ?_⟩
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).property
      · intro hx
        obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
        exact ⟨j, congrArg Subtype.val hj⟩
    exact ⟨⟨v, subset_closure hv⟩, rfl⟩
  exact fun g ↦ closure_minimal hsub hclosed (hreg g)

theorem completePacket_row_phase [T2Space G] {p : C(X, G)} {c : ℕ}
    (w : completePackets p c) (i : Fin c) : p (w.val.2 i) = w.val.1 := by
  have hclosed : IsClosed {v : G × (Fin c → X) | p (v.2 i) = v.1} :=
    isClosed_eq (p.continuous.comp ((continuous_apply i).comp continuous_snd)) continuous_fst
  apply closure_minimal _ hclosed w.property
  intro v hv
  exact hv.2.subset (mem_range_self i)

/-- Joint translation of the phase and the finite family of rows. -/
@[expose] def enumerationFlow (c : ℕ) (φ : Flow ℝ X) (ψ : Flow ℝ G) : Flow ℝ (G × (Fin c → X)) where
  toFun t w := (ψ t w.1, fun i ↦ φ t (w.2 i))
  cont' := (ψ.continuous continuous_fst continuous_snd.fst).prodMk
    (continuous_pi fun i ↦ φ.continuous continuous_fst
      ((continuous_apply i).comp continuous_snd.snd))
  map_add' s t w := Prod.ext (ψ.map_add s t w.1) (funext fun i ↦ φ.map_add s t (w.2 i))
  map_zero' w := Prod.ext (ψ.map_zero_apply w.1) (funext fun i ↦ φ.map_zero_apply (w.2 i))

theorem isInvariant_regularEnumerations (p : C(X, G)) (c : ℕ) (φ : Flow ℝ X) (ψ : Flow ℝ G)
    (hp : ∀ t, Semiconj p (φ t) (ψ t)) :
    IsInvariant (enumerationFlow c φ ψ) (regularEnumerations p c) := by
  intro t w hw
  obtain ⟨hinj, hcover⟩ := hw
  refine ⟨(φ.toHomeomorph t).injective.comp hinj, ?_⟩
  ext x
  change (∃ i, φ t (w.2 i) = x) ↔ p x = ψ t w.1
  constructor
  · rintro ⟨i, rfl⟩
    exact (hp t _).trans (congrArg (ψ t) (hcover.subset (mem_range_self i)))
  · intro hx
    have hback : p (φ (-t) x) = w.1 := by
      rw [hp (-t) x, hx, ← ψ.map_add, neg_add_cancel, ψ.map_zero_apply]
    obtain ⟨i, hi⟩ := hcover.symm.subset (show φ (-t) x ∈ p ⁻¹' {w.1} from hback)
    exact ⟨i, by rw [hi, ← φ.map_add, add_neg_cancel, φ.map_zero_apply]⟩

/-- The flow on limits exists because each time map preserves the generating
enumerations and is continuous. -/
@[expose] def completePacketFlow (p : C(X, G)) (c : ℕ) (φ : Flow ℝ X) (ψ : Flow ℝ G)
    (hp : ∀ t, Semiconj p (φ t) (ψ t)) : Flow ℝ (completePackets p c) :=
  (enumerationFlow c φ ψ).restrict (fun t ↦
    (isInvariant_regularEnumerations p c φ ψ hp t).closure
      ((enumerationFlow c φ ψ).continuous_toFun t))

theorem packetPhase_semiconj (p : C(X, G)) (c : ℕ) (φ : Flow ℝ X) (ψ : Flow ℝ G)
    (hp : ∀ t, Semiconj p (φ t) (ψ t)) (t : ℝ) :
    Semiconj (packetPhase p c) (completePacketFlow p c φ ψ hp t) (ψ t) := fun _ ↦ rfl

section Separated

variable {Ω : Type*} [MetricSpace Ω] {p : C(Ω, G)} {c : ℕ} {δ : ℝ}

/-- Separation of distinct rows in generating packets persists in the closure. -/
theorem completePacket_row_dist
    (hsep : ∀ v ∈ regularEnumerations p c, ∀ i j : Fin c, i ≠ j → δ ≤ dist (v.2 i) (v.2 j))
    (w : completePackets p c) {i j : Fin c} (hij : i ≠ j) :
    δ ≤ dist (w.val.2 i) (w.val.2 j) := by
  have hclosed : IsClosed {v : G × (Fin c → Ω) | δ ≤ dist (v.2 i) (v.2 j)} :=
    isClosed_le continuous_const (((continuous_apply i).comp continuous_snd).dist
      ((continuous_apply j).comp continuous_snd))
  exact closure_minimal (fun v hv ↦ hsep v hv i j hij) hclosed w.property

theorem completePacket_injective (hδ : 0 < δ)
    (hsep : ∀ v ∈ regularEnumerations p c, ∀ i j : Fin c, i ≠ j → δ ≤ dist (v.2 i) (v.2 j))
    (w : completePackets p c) : Injective w.val.2 := by
  intro i j heq
  by_contra hij
  have h := completePacket_row_dist hsep w hij
  rw [heq, dist_self] at h
  exact hδ.not_ge h

/-- Over a regular phase even a limit packet enumerates its entire fiber. -/
theorem completePacket_range [T2Space G] (hδ : 0 < δ)
    (hsep : ∀ v ∈ regularEnumerations p c, ∀ i j : Fin c, i ≠ j → δ ≤ dist (v.2 i) (v.2 j))
    (w : completePackets p c) (hcard : (p ⁻¹' {w.val.1}).encard = c) :
    range w.val.2 = p ⁻¹' {w.val.1} := by
  apply (finite_range w.val.2).eq_of_subset_of_encard_le
  · rintro _ ⟨i, rfl⟩
    exact completePacket_row_phase w i
  · rw [hcard]
    simpa using (completePacket_injective hδ hsep w).encard_range.ge

theorem ae_sameRows_over_phase [T2Space G] [MeasurableSpace G] {m : Measure G}
    (hcard : ∀ᵐ g ∂m, (p ⁻¹' {g}).encard = c) (hδ : 0 < δ)
    (hsep : ∀ v ∈ regularEnumerations p c, ∀ i j : Fin c, i ≠ j → δ ≤ dist (v.2 i) (v.2 j)) :
    ∀ᵐ g ∂m, ∀ a b : completePackets p c, packetPhase p c a = g → packetPhase p c b = g →
      range a.val.2 = range b.val.2 := by
  filter_upwards [hcard] with g hg
  intro a b ha hb
  change a.val.1 = g at ha
  change b.val.1 = g at hb
  rw [completePacket_range hδ hsep a (by rwa [ha]), completePacket_range hδ hsep b (by rwa [hb]),
    ha, hb]

end Separated

section Rotation

variable {Ω H : Type*} [MetricSpace Ω] [CompactSpace Ω] [AddGroup H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [CompactSpace H] [TopologicalSpace.MetrizableSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- The packet-pair occupation theorem starting with a compact row space, a
dense phase rotation, Haar-a.e. fiber cardinality, and separated regular rows.
No measure on the pair space or on the packet space is an input. -/
theorem uniform_completePacket_occupation (p : C(Ω, H)) (c : ℕ)
    (φ : Flow ℝ Ω) (ψ : Flow ℝ H) (hp : ∀ t, Semiconj p (φ t) (ψ t))
    {ρ : ℝ → H} (hd : DenseRange ρ) (hrot : ∀ t x, ψ t x = ρ t + x)
    (m : ProbabilityMeasure H) [Measure.IsAddHaarMeasure (m : Measure H)]
    (hcard : ∀ᵐ g ∂(m : Measure H), (p ⁻¹' {g}).encard = c) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ v ∈ regularEnumerations p c, ∀ i j : Fin c, i ≠ j → δ ≤ dist (v.2 i) (v.2 j))
    {B : Set (samePhasePairs (packetPhase p c))} (hB : IsClosed B)
    (hexcl : ∀ w ∈ B, range w.val.1.val.2 ≠ range w.val.2.val.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ w : samePhasePairs (packetPhase p c),
      L⁻¹ * (∫ t in 0..L, B.indicator (fun _ ↦ (1 : ℝ))
        (samePhaseFlow (packetPhase p c) (completePacketFlow p c φ ψ hp) ψ
          (packetPhase_semiconj p c φ ψ hp) t w)) ≤ ε := by
  let : CompactSpace (completePackets p c) :=
    isCompact_iff_compactSpace.mp (isClosed_closure (s := regularEnumerations p c)).isCompact
  let : MeasurableSpace (completePackets p c) := borel _
  let : BorelSpace (completePackets p c) := ⟨rfl⟩
  apply uniform_samePhasePairs_occupation (packetPhase p c) (completePacketFlow p c φ ψ hp) ψ
    (packetPhase_semiconj p c φ ψ hp) m (invariant_eq_haar_of_dense_translation_flow ψ hd hrot m)
    (R := fun a b ↦ range a.val.2 = range b.val.2) _ hB hexcl hε
  exact ae_sameRows_over_phase hcard hδ hsep

/-- In every invariant probability on the complete-packet fiber product the
two unordered row sets agree almost surely. -/
theorem ae_sameRows_of_invariant_packetPair [MeasurableSpace Ω] [BorelSpace Ω]
    (p : C(Ω, H)) (c : ℕ) (φ : Flow ℝ Ω) (ψ : Flow ℝ H) (hp : ∀ t, Semiconj p (φ t) (ψ t))
    {ρ : ℝ → H} (hd : DenseRange ρ) (hrot : ∀ t x, ψ t x = ρ t + x)
    (m : ProbabilityMeasure H) [Measure.IsAddHaarMeasure (m : Measure H)]
    (hcard : ∀ᵐ g ∂(m : Measure H), (p ⁻¹' {g}).encard = c) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ v ∈ regularEnumerations p c, ∀ i j : Fin c, i ≠ j → δ ≤ dist (v.2 i) (v.2 j))
    (μ : ProbabilityMeasure (samePhasePairs (packetPhase p c)))
    (hinv : ∀ t : ℝ, MeasurePreserving (samePhaseFlow (packetPhase p c)
      (completePacketFlow p c φ ψ hp) ψ (packetPhase_semiconj p c φ ψ hp) t) (μ : Measure _) μ) :
    ∀ᵐ w ∂(μ : Measure (samePhasePairs (packetPhase p c))),
      range w.val.1.val.2 = range w.val.2.val.2 :=
  ae_relation_samePhasePairs (packetPhase p c) (completePacketFlow p c φ ψ hp) ψ
    (packetPhase_semiconj p c φ ψ hp) m (invariant_eq_haar_of_dense_translation_flow ψ hd hrot m)
    (ae_sameRows_over_phase hcard hδ hsep) μ hinv

end Rotation


end

end Papers.pisot.Pisot.Geometry
