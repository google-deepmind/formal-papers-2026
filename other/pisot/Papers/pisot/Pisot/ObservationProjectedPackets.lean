/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ObservationNativePacket
public import Papers.pisot.Pisot.GeometryCompletePackets

public section

/-! # Projecting complete packets to actual native tilings -/

noncomputable section
namespace Papers.pisot.Pisot.Observation

variable {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize alphabetCard]

open Set Function Papers.pisot.Pisot.Native Papers.pisot.Pisot.Geometry
open scoped Topology

/-- In the closure of the enumerations of actual complete regular fibres,
two native packets over a common phase differ at a labelled native endpoint.
The compact phase factor and its dense set of finite regular fibres are
explicit inputs. The packet space, orbit, finite geometry, continuous
observations and physical label densities are all constructed here. -/
theorem exists_projected_complete_packets_unequal_tile_multiplicity [Nat.AtLeastTwo
    Papers.pisot.Pisot.Native.AlphabetSize.card]
    {X G : Type*} [TopologicalSpace X] [CompactSpace X] [AddCommGroup G] [TopologicalSpace G]
        [IsTopologicalAddGroup G] [T2Space G]
    [CompactSpace G] [FirstCountableTopology G]
    (σ : Substitution) (β : ℝ) (hprim : IsPrimitive σ) (hPisot : IsIrreduciblePisot σ β)
    (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i) (d : NativeTorusLift σ β ℓ)
    (π : C(X, Suspension σ ℓ)) (φ : Flow ℝ X)
    (hπ : ∀ t x, π (φ t x) = translate σ ℓ t (π x))
    (p : C(X, G)) (ρ : ℝ →+ G) (hρ : Continuous ρ)
    (hequiv : ∀ t z, p (φ t z) = ρ t + p z)
    (hfactor : ∀ T U, p T = p U → d.phase (π T) = d.phase (π U))
    {c : ℕ} (hc : 0 < c) (hreg : Dense {g : G | (p ⁻¹' {g}).encard = c})
    (η : ℝ) (hη : 0 < η) :
    ∃ P Q : completePackets p c, packetPhase p c P = packetPhase p c Q ∧
      ∃ i : Letter, ∃ u, |u| < η ∧
        packetNativeProfile σ ℓ (π ∘ P.val.2) u i ≠ packetNativeProfile σ ℓ (π ∘ Q.val.2) u i := by
  let : CompactSpace (completePackets p c) :=
    isCompact_iff_compactSpace.mp (isClosed_closure (s := regularEnumerations p c)).isCompact
  let ψ : Flow ℝ G :=
    { toFun := fun t g ↦ ρ t + g
      cont' := (hρ.comp continuous_fst).add continuous_snd
      map_add' := fun s t g ↦ by simp [add_assoc]
      map_zero' := fun g ↦ by simp }
  have hs (t : ℝ) : Semiconj p (φ t) (ψ t) := hequiv t
  let F := completePacketFlow p c φ ψ hs
  have hp := packetPhase_surjective_of_dense_regular p c hreg
  obtain ⟨P₀, _⟩ := hp 0
  exact exists_same_phase_distinct_native_packet σ β hprim hPisot ℓ hℓ d hc (packetPhase p c)
    hp ρ (packetPhase p c P₀) (fun P ↦ π ∘ P.val.2)
    (fun j ↦ π.continuous.comp ((continuous_apply j).comp (continuous_snd.comp
        continuous_subtype_val)))
    (π ∘ P₀.val.2) (fun i j ↦ hfactor _ _ ((completePacket_row_phase P₀ i).trans
      (completePacket_row_phase P₀ j).symm))
    (fun t ↦ F t P₀) (fun t ↦ packetPhase_semiconj p c φ ψ hs t P₀)
    (fun t j ↦ hπ t (P₀.val.2 j)) η hη

end Papers.pisot.Pisot.Observation
