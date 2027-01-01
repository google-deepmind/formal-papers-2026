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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqLaw
public import Papers.quantum_learning_and_measurement.LearnBridgeAdaptiveNecessary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Disjoint success events are impossible along a Cauchy sequence of adaptive transcript laws
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

open scoped Classical in
theorem Variation.incompatible [∀ x, IsProbabilityMeasure (μ x)] (h : Variation z μ)
    {p : ℝ} (hp : 1 / 2 < p)
    (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n))
    (hd : ∀ i j, i < j → Disjoint (s i) (s j))
    (hgood : ∀ n, p ≤ (μ (z n)).real (s n)) : False := by
  obtain ⟨N,hN⟩ := h (2*p-1) (by linarith)
  have hr := (abs_lt.mp (hN (N+1) (Nat.le_succ _) N le_rfl _ (hs (N+1)))).2
  have hsum := measureReal_mono (μ := μ (z N)) (Set.subset_univ (s N ∪ s (N+1)))
  rw [measureReal_union (hd N (N+1) (Nat.lt_succ_self _)) (hs _),
    show (μ (z N)).real Set.univ = 1 by simp] at hsum
  linarith [hgood N,hgood (N+1)]

open scoped Classical in
/-- `CompactLaws` is given by `∀ z : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (Ω : Type)
[MeasurableSpace Ω] (μ : X → Measure Ω), P μ → Variation (z ∘ φ) μ`. -/
def CompactLaws (P : Rule.{_, 0} X) :=
  ∀ z : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : X → Measure Ω), P μ → Variation (z ∘ φ) μ

open scoped Classical in
theorem CompactLaws.necessary {P : Rule.{_, 0} X} (hc : CompactLaws P)
    {d : X → X → ℝ} (h : UniformCalibration P d)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) : Covered d := by
  by_contra hf
  obtain ⟨ε,he,z,hz⟩ := separated hf
  obtain ⟨φ,hφ,hm⟩ := hc z
  obtain ⟨Y,mY,ν,out,hp,hv,hu⟩ := h _ (half_pos he)
  let E (i : ℕ) := {t | d (z (φ i)) (out t) ≤ ε/2}
  refine (hm Y ν hv).incompatible (p := 2/3) (by norm_num) E (fun i => (hu _).1) ?_ ?_
  · intro i j hij
    refine Set.disjoint_left.mpr fun t hi hj => (hz _ _ (hφ hij)).not_ge ?_
    refine (ht _ (out t) _).trans ?_
    rw [hs (out t)]
    exact (add_le_add hj hi).trans_eq (add_halves ε)
  intro i
  exact (ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2/3)).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) (hu _).2)


end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
