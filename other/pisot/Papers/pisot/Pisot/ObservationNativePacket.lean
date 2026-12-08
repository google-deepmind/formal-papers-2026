/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ObservationEndpoints
public import Papers.pisot.Pisot.AlgebraPacketFrequencies

public section

/-! # Distinct native tile multiplicities in a single phase of packet space -/

noncomputable section
namespace Papers.pisot.Pisot.Observation

variable {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize alphabetCard]

open Set Function Papers.pisot.Pisot.Native Papers.pisot.Pisot.Geometry
open scoped Topology BigOperators Matrix

/-- A sum of actual window atom probes varies continuously in a continuously
indexed finite packet of native rows. -/
theorem continuous_summedWindowAtoms_probe {K : Type*} [TopologicalSpace K] {c : ℕ}
    (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (rows : K → Fin c → Suspension σ ℓ) (hrows : ∀ j, Continuous (fun P ↦ rows P j))
    {R r : ℝ} (hr : r ≤ R) (i : Letter) :
    Continuous (fun P ↦ startProbe r 0 (summedWindowAtoms σ ℓ R (rows P) i)) := by
  classical
  simp only [summedWindowAtoms, map_sum]
  apply continuous_finsetSum
  intro j _
  exact (continuous_nativeWindowAtoms_probe σ ℓ hℓ (b := 0) (by simpa using hr) i).comp (hrows j)

/-- In its defining physical window the packet atom is exactly the native
integer row multiplicity. -/
theorem summedWindowAtoms_eq_profile {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (R : ℝ) (rows : Fin c → Suspension σ ℓ) (u : ℝ)
    (hu : |u| ≤ R) (i : Letter) :
    summedWindowAtoms σ ℓ R rows i u = (packetNativeProfile σ ℓ rows u i : ℤ) := by
  simpa only [translate_zero, add_zero] using
    translated_summedWindowAtoms_eq σ ℓ hℓ R rows 0 u hu i

/-- Given a compact packet space with a compact group rotation as phase and
one genuine translated orbit of a finite same-torus-phase row packet, two
packets of equal phase disagree in an actual integer label multiplicity.
All spacing, finite local geometry, and independent label densities follow
from the native substitution. -/
theorem exists_same_phase_distinct_native_packet [Nat.AtLeastTwo
    Papers.pisot.Pisot.Native.AlphabetSize.card]
    {K G : Type*} [TopologicalSpace K] [CompactSpace K]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    [CompactSpace G] [FirstCountableTopology G]
    (σ : Substitution) (β : ℝ) (hprim : IsPrimitive σ) (hPisot : IsIrreduciblePisot σ β)
    (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i) (d : NativeTorusLift σ β ℓ)
    {c : ℕ} (hc : 0 < c) (p : C(K, G)) (hp : Surjective p) (ρ : ℝ →+ G) (g₀ : G)
    (rows : K → Fin c → Suspension σ ℓ) (hrows : ∀ j, Continuous (fun P ↦ rows P j))
    (R₀ : Fin c → Suspension σ ℓ) (hcommon : ∀ i j, d.phase (R₀ i) = d.phase (R₀ j))
    (orbit : ℝ → K) (hphase : ∀ t, p (orbit t) = ρ t + g₀)
    (horbit : ∀ t j, rows (orbit t) j = translate σ ℓ t (R₀ j))
    (η : ℝ) (hη : 0 < η) :
    ∃ P Q : K, p P = p Q ∧ ∃ i : Letter, ∃ u, |u| < η ∧
      packetNativeProfile σ ℓ (rows P) u i ≠ packetNativeProfile σ ℓ (rows Q) u i := by
  obtain ⟨x, hx, hfull, ⟨w, hw, hsep⟩, hg, hvis⟩ :=
    native_finite_gap_enumeration d hℓ hc R₀ hcommon
  obtain ⟨f, _, _, _, hf, hli⟩ :=
    actual_packet_marked_densities σ β hprim hPisot ℓ hℓ hc R₀ x hx hfull
  let atoms (P : K) (i : Letter) := summedWindowAtoms σ ℓ η (rows P) i
  have hco (t u : ℝ) (hu : |u| ≤ η) (i : Letter) : atoms (orbit t) i u =
      (packetNativeProfile σ ℓ R₀ (u+t) i : ℤ) := by
    change summedWindowAtoms σ ℓ η (rows (orbit t)) i u = _
    rw [show rows (orbit t) = (fun j ↦ translate σ ℓ t (R₀ j)) from funext (horbit t)]
    exact translated_summedWindowAtoms_eq σ ℓ hℓ η R₀ t u hu i
  obtain ⟨P, Q, hPQ, i, u, hu, hne⟩ := exists_same_phase_unequal_native_atoms p hp ρ g₀
    orbit hphase x (fun n ↦ packetNativeProfile σ ℓ R₀ (x n)) hx hw hη hsep hg hvis _ hf hli
    atoms (fun r _ hr i ↦ continuous_summedWindowAtoms_probe σ ℓ hℓ rows hrows hr i) (by
      intro t i u hu hd
      have hu' : |u| ≤ η := by simpa [Real.dist_eq] using hu.le
      rw [hco t u hu' i] at hd
      have hpos : 0 < packetNativeProfile σ ℓ R₀ (u+t) i := Nat.pos_of_ne_zero (by
        intro he
        exact hd (by rw [he]; norm_num))
      change u+t ∈ Set.range x
      rw [hfull]
      exact (profile_pos_iff σ ℓ R₀ _).mp ⟨i, hpos⟩) (by
      intro t i n hn
      have hxn : |x n - t| ≤ η := by simpa [Real.dist_eq] using hn.le
      simpa only [sub_add_cancel] using hco t (x n-t) hxn i)
  have hu' : |u| < η := by simpa [Real.dist_eq] using hu
  refine ⟨P, Q, hPQ, i, u, hu', ?_⟩
  intro he
  apply hne
  exact (summedWindowAtoms_eq_profile σ ℓ hℓ η (rows P) u hu'.le i).trans
    ((congrArg (fun k : ℕ ↦ (k : ℤ)) he).trans
      (summedWindowAtoms_eq_profile σ ℓ hℓ η (rows Q) u hu'.le i).symm)

end Papers.pisot.Pisot.Observation
