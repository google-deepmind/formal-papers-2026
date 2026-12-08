/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativePacketMass
public import Papers.pisot.Pisot.CycleComparisonGrowth

public section

/-!
# Exact small-cycle extraction from cut packet observations

This theorem constructs the fixed nonzero closed chain from the actual cut
words. It does not claim that the original matrix hypotheses supply the
phase factor, the two packet observations, or their residual-tile cover.
The latter is stated with literal descendant occurrence counts.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]

theorem native_cut_cycle_small_growth
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hPisot : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ)
    (P Q : List RegisteredSegment)
    (hStart : (P.map RegisteredSegment.start).Perm (Q.map RegisteredSegment.start))
    (hEnd : (P.map RegisteredSegment.finish).Perm (Q.map RegisteredSegment.finish))
    (u₀ : Population) (i₀ : Letter)
    (hmismatch : (packetOccurrences P).count (u₀, i₀) ≠ (packetOccurrences Q).count (u₀, i₀))
    (φ : Flow ℝ Y) {B : Set Y} (hB : IsClosed B)
    (hnull : ∀ μ : ProbabilityMeasure Y,
      (∀ s : ℝ, MeasurePreserving (φ s) (μ : Measure Y) μ) →
        (μ : Measure Y) B = 0)
    (L : ℝ) (hL : 0 < L) (y : ℕ → Y)
    (hcover : ∀ n, ∀ᵐ t ∂volume, ∀ u i,
      (packetOccurrences (inflateSegments σ n P)).count (u,i) ≠
        (packetOccurrences (inflateSegments σ n Q)).count (u,i) →
      t ∈ tileInterval ℓ u i → t ∈ orbitWindowEvent φ B (L * β ^ n) (y n)) :
    packetCutCycle P Q ≠ 0 ∧ boundary (packetCutCycle P Q) = 0 ∧
      Tendsto (fun n : ℕ => Strip.chainL1 ((edgeSubstitution σ)^[n] (packetCutCycle P Q)) /
        β ^ n) atTop (𝓝 0) := by
  refine ⟨packetCutCycle_ne_zero hmismatch, packetCutCycle_closed hStart hEnd, ?_⟩
  let m := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun i _ => hℓ.1 i)
  have hlo (i : Letter) : m ≤ ℓ i := Finset.inf'_le _ (Finset.mem_univ i)
  let N : ℝ := 1 + P.length + Q.length
  have hN : 0 < N := by dsimp [N]; positivity
  apply normalized_native_mass_tendsto_zero_ae φ hB hnull ℓ m N hm hN hlo
    β L hPisot.2.1 hL _ y
  intro n
  have hnative : ∀ᵐ t ∂volume, ∀ u i,
      (((edgeSubstitution σ)^[n] (packetCutCycle P Q)) i).coeff u ≠ 0 →
      t ∈ tileInterval ℓ u i → t ∈ orbitWindowEvent φ B (L * β ^ n) (y n) := by
    filter_upwards [hcover n] with t ht
    intro u i hcoeff hin
    apply ht u i _ hin
    intro hcount
    rw [inflate_packetCutCycle_coeff, hcount, sub_self] at hcoeff
    exact hcoeff rfl
  have hbase := ae_tileMass_inflate_packetCutCycle_domination σ ℓ (fun i => (hℓ.1 i).le)
    P Q n (orbitWindowEvent φ B (L * β ^ n) (y n)) hnative
  filter_upwards [hbase] with t ht
  apply ht.trans
  by_cases he : t ∈ orbitWindowEvent φ B (L * β ^ n) (y n)
  · simp only [indicator_of_mem he]
    dsimp [N]
    linarith
  · simp [indicator_of_notMem he]

/-- This is the precise contradiction supplied by the checked core. The
geometric realization and residual-cover hypotheses above still have to
be established for the native substitution system. -/
theorem cut_cycle_excludes_disjoint_overlapping_parents
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hPisot : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ)
    (hcompare : CycleNormComparison σ)
    (C : Chain) (hne : C ≠ 0) (hclosed : boundary C = 0)
    (hsmall : Tendsto (fun n : ℕ => Strip.chainL1 ((edgeSubstitution σ)^[n] C) /
      β ^ n) atTop (𝓝 0))
    (i j : Letter) (z : Population) (hoverlap : PositiveParentOverlap ℓ i j z) :
    ¬ DisjointParentDescendants σ i j z := by
  intro hdis
  obtain ⟨n,e,hi,hj⟩ := exists_common_descendant_of_small_cycle
    σ β ℓ hPisot hℓ hcompare C hne hclosed hsmall i j z hoverlap
  exact hdis n e hi hj

end Papers.pisot.Pisot.Native
