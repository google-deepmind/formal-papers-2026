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

public import Papers.quantum_learning_and_measurement.StopBridgeMinimum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set (E →L[ℝ] ℝ)} {F : E → ℝ}

/-- Homogeneity follows from the attainment and the two-sided response bound. -/
theorem Supports.homogeneous (h : Supports K F) (r : ℝ) (v : E) :
    F (r • v) = r ^ 2 * F v := by
  apply le_antisymm
  · obtain ⟨z, hz, he⟩ := h.attained (r • v)
    calc
      F (r • v) = (z (r • v)) ^ 2 := by rw [he, Real.sq_sqrt (h.nonneg _)]
      _ = r ^ 2 * (z v) ^ 2 := by rw [map_smul, smul_eq_mul, mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.upper z hz v) (sq_nonneg _)
  · obtain ⟨z, hz, he⟩ := h.attained v
    have ht := h.upper z hz (r • v)
    rw [map_smul, smul_eq_mul, mul_pow, he, Real.sq_sqrt (h.nonneg _)] at ht
    exact ht

theorem Supports.directional (h : Supports K F) (g : E →L[ℝ] ℝ) {p : ℝ}
    (hp : ∀ v, g v = 1 → p ≤ F v) (v : E) : p * (g v) ^ 2 ≤ F v := by
  by_cases hv : g v = 0
  · simpa [hv] using h.nonneg v
  have ht := hp ((g v)⁻¹ • v) (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv])
  rw [h.homogeneous, inv_pow, ← div_eq_inv_mul] at ht
  exact (le_div_iff₀ (sq_pos_of_ne_zero hv)).mp ht

variable [FiniteDimensional ℝ E]

/-- The compact convex hull is exactly the polar defined by the directional
bound. No continuity assumption on the numerical objective is needed. -/
theorem Supports.mem_hull_iff (h : Supports K F) (g : E →L[ℝ] ℝ) :
    g ∈ convexHull ℝ K ↔ ∀ v, g v ≤ √(F v) := by
  constructor
  · intro hg v
    obtain ⟨ι, _, z, w, _, hz, hw, ht, he⟩ := positive_mixture hg
    change ContinuousLinearMap.apply ℝ ℝ v g ≤ _
    rw [← he, map_sum]
    calc
      _ ≤ ∑ i, w i * √(F v) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (h.upper (z i) (hz i) v)) (hw i).le
      _ = _ := by rw [← sum_mul, ht, one_mul]
  · intro hg
    by_contra hn
    obtain ⟨l, a, hu, hl⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ K) (compact_hull h.compact).isClosed hn
    obtain ⟨v, he⟩ := eval_exists l
    obtain ⟨z, hz, ht⟩ := h.attained v
    have hs := (hu z (subset_convexHull ℝ K hz)).trans hl
    rw [he z, he g, ht] at hs
    exact hs.not_ge (hg v)

theorem Supports.scaled_mem (h : Supports K F) (g : E →L[ℝ] ℝ) {p : ℝ}
    (hp : ∀ v, g v = 1 → p ≤ F v) : √p • g ∈ convexHull ℝ K := by
  apply (h.mem_hull_iff _).mpr
  intro v
  change √p * g v ≤ _
  rcases le_total p 0 with hl | hl
  · rw [Real.sqrt_eq_zero_of_nonpos hl, zero_mul]
    exact Real.sqrt_nonneg _
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hl]
  exact h.directional g hp v

/-- Any lower bound on the normalized slice yields a finite recorded lottery
of responses with the target gradient after rescaling. -/
theorem Supports.mixture (h : Supports K F) (g : E →L[ℝ] ℝ) {p : ℝ}
    (hp : ∀ v, g v = 1 → p ≤ F v) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → E →L[ℝ] ℝ) (w : ι → ℝ),
      Fintype.card ι ≤ Module.finrank ℝ E + 1 ∧ (∀ i, z i ∈ K) ∧
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • z i = √p • g := by
  obtain ⟨ι, f, z, w, hc, rest⟩ := positive_mixture (h.scaled_mem g hp)
  rw [dual_dimension] at hc
  exact ⟨ι, f, z, w, hc, rest⟩

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
