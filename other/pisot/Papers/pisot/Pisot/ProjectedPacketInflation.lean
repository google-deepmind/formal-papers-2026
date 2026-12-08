/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ObservationProjectedPackets
public import Papers.pisot.Pisot.ExpansionFlow

public section

/-! # Inflating complete packets in a compact history extension -/

noncomputable section
namespace Papers.pisot.Pisot.Geometry

open Set Function Papers.pisot.Pisot.Native

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]

/-- A bijective map of history rows over an injective phase map sends each
complete regular fibre to the entire new fibre. -/
theorem mapsTo_regular_packet_image (p : C(X, G)) (c : ℕ) (F : C(X, X)) (A : C(G, G))
    (hF : Bijective F) (hA : Injective A) (h : Semiconj p F A) :
    MapsTo (fun w : G × (Fin c → X) ↦ (A w.1, F ∘ w.2))
      (regularEnumerations p c) (regularEnumerations p c) := by
  intro w hw
  refine ⟨hF.1.comp hw.1, ?_⟩
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact (h (w.2 j)).trans (congrArg A (show p (w.2 j) = w.1 from hw.2.subset (mem_range_self j)))
  · intro hx
    obtain ⟨y,rfl⟩ := hF.2 x
    have hy : p y = w.1 := hA ((h y).symm.trans hx)
    obtain ⟨j,hj⟩ := hw.2.symm.subset (show y ∈ p ⁻¹' {w.1} from hy)
    exact ⟨j,congrArg F hj⟩

/-- Images of regular enumerations extend to the closure by continuity. -/
def completePacketImage (p : C(X, G)) (c : ℕ) (F : C(X, X)) (A : C(G, G))
    (hF : Bijective F) (hA : Injective A) (h : Semiconj p F A)
    (w : completePackets p c) : completePackets p c :=
  ⟨(A w.val.1,F ∘ w.val.2), (mapsTo_regular_packet_image p c F A hF hA h).closure
    ((A.continuous.comp continuous_fst).prodMk (continuous_pi fun j ↦
      F.continuous.comp ((continuous_apply j).comp continuous_snd))) w.property⟩

/-- An iterated pair of genuine observation packets, using only bijectivity
on the history space. The projected inflation itself may be noninvertible. -/
def projectedPacketImageIterate (p : C(X, G)) (c : ℕ) (F : C(X, X)) (A : C(G, G))
    (hF : Bijective F) (hA : Injective A) (h : Semiconj p F A)
    (w : samePhasePairs (packetPhase p c)) : ℕ → samePhasePairs (packetPhase p c)
  | 0 => w
  | n + 1 =>
    let v := projectedPacketImageIterate p c F A hF hA h w n
    ⟨(completePacketImage p c F A hF hA h v.val.1,completePacketImage p c F A hF hA h v.val.2),
      congrArg A v.property⟩

theorem projectedPacketImageIterate_rows {Ω : Type*}
    (p : C(X, G)) (c : ℕ) (F : C(X, X)) (A : C(G, G))
    (hF : Bijective F) (hA : Injective A) (h : Semiconj p F A)
    (π : X → Ω) (Φ : Ω → Ω) (hπ : Semiconj π F Φ)
    (w : samePhasePairs (packetPhase p c)) (n : ℕ) (j : Fin c) :
    let z := projectedPacketImageIterate p c F A hF hA h w n
    π (z.val.1.val.2 j) = Φ^[n] (π (w.val.1.val.2 j)) ∧
      π (z.val.2.val.2 j) = Φ^[n] (π (w.val.2.val.2 j)) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    let z := projectedPacketImageIterate p c F A hF hA h w n
    change π (F (z.val.1.val.2 j)) = _ ∧ π (F (z.val.2.val.2 j)) = _
    simp only [iterate_succ_apply']
    exact ⟨(hπ _).trans (congrArg Φ ih.1), (hπ _).trans (congrArg Φ ih.2)⟩

end Papers.pisot.Pisot.Geometry
