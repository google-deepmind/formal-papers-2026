/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.LearnBridgeMomentCompact

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equivalence of metric nets and compact closure of each L¹ family
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {M : X → Device.{u} a} {d : X → X → ℝ}
  {K : Letters q} {J : Letters p}

theorem partitions_partial (ha : 0 < a) (hc : CompactMoments ha T M) (n : ℕ) :
    Partitioned (fun x y => partialGap T (M x).bath (M y).bath n) := by
  apply partitioned_sum (range n) (fun i x y => orderGap T (M x).bath (M y).bath (i+1))
  intro i
  exact partitioned_sum (range (i+1+1)) (fun q x y =>
    ∑ K : Letters q, ∑ J : Letters (i+1-q), discrepancy T M K J x y)
    (fun q => partitioned_sum univ (fun K : Letters q => fun x y =>
      ∑ J : Letters (i+1-q), discrepancy T M K J x y)
        (fun K => partitioned_sum univ (fun J : Letters (i+1-q) => discrepancy T M K J)
          (fun J => hc.partitioned ha K J)))

theorem bounded_of_compact (ha : 0 < a) (hc : CompactMoments ha T M)
    (ht : ∀ x y, Truncation T (M x).bath (M y).bath (d x y)) :
    Covered d := by
  apply Partitioned.covered
  apply Partitioned.limit
  intro ε he
  obtain ⟨n,hn⟩ := ((tailError_limit a T).eventually (gt_mem_nhds he)).exists
  exact ⟨_, partitions_partial ha hc n,
    fun x y => (ht x y n).trans (add_le_add_right (le_of_lt hn) _)⟩

theorem compact_of_bounded (ha : 0 < a) (hT : 0 < T) (hp : Contractive (binary T M) d)
    (hc : Covered d) : CompactMoments ha T M := by
  rw [compact_iff_covered]
  intro q p K J ε he
  by_cases hn : 1 ≤ q+p
  · have hevent : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with δ h₁ h₂
      exact ⟨h₁,h₂⟩
    obtain ⟨δ,hg,hδ,hδ'⟩ := (((rate_limit_zero (price a T (2*a*T)) hn).eventually
      (gt_mem_nhds he)).and hevent).exists
    have hδ₀ : 0 < δ := hδ
    obtain ⟨A,hA⟩ := hc δ hδ₀
    refine ⟨A,?_⟩
    intro x
    obtain ⟨y,hy,hxy⟩ := hA x
    have hgap : oneBit T (M x).bath (M y).bath ≤ δ :=
      oneBit_le hδ₀.le fun s => (hp s x y).trans hxy
    exact ⟨y,hy,(moment_rate ha hT hn hδ₀.le (le_of_lt hδ')
      (finite_tests ha.le hT hgap q p hn K J)).trans (le_of_lt hg)⟩
  obtain rfl : q = 0 := by omega
  obtain rfl : p = 0 := by omega
  obtain ⟨A,hA⟩ := hc ε he
  refine ⟨A,?_⟩
  intro x
  obtain ⟨y,hy,_⟩ := hA x
  exact ⟨y,hy,by simpa [discrepancy,gap,moment_empty] using he.le⟩

theorem compact_equivalence (ha : 0 < a) (hT : 0 < T) (h : Comparison T M d) :
    Covered d ↔ CompactMoments ha T M :=
  ⟨compact_of_bounded ha hT h.1,fun hc => bounded_of_compact ha hc h.2⟩


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
