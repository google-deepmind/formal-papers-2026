/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalExteriorLimit
import Mathlib.Tactic

/-! # Probability bounds for the four effective traces above one -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory Set
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- If the replacement error has vanishing first absolute moment, the empirical
trace and the replacement have the same limit in probability. -/
theorem trace_tendsto_of_mean_replacement
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (A B : ∀ n, Ω n → ℝ) (c : ℝ)
    (hI : ∀ᶠ n in atTop, Integrable (fun ω ↦ |A n ω - B n ω|) (P n))
    (hmean : Tendsto (fun n ↦ ∫ ω, |A n ω-B n ω| ∂P n) atTop (𝓝 0))
    (hB : TendsToZeroInProbability P (fun n ω ↦ B n ω-c)) :
    TendsToZeroInProbability P (fun n ω ↦ A n ω-c) := by
  intro ε hε
  let bad n := {ω | ε/2 ≤ |A n ω - B n ω|}
  have ht : Tendsto (fun n ↦ P n (bad n)) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (bad n))).mp
    have hh := hmean.div_const (ε/2)
    rw [zero_div] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [hI] with n hn
    apply (le_div_iff₀ (half_pos hε)).mpr
    rw [mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hn (ε/2)
  have hsum := ht.add (hB (ε/2) (half_pos hε))
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  change ε ≤ |A n ω-c| at hω
  change ε/2 ≤ |A n ω-B n ω| ∨ ε/2 ≤ |B n ω-c|
  by_contra! h
  have habs := abs_add_le (A n ω-B n ω) (B n ω-c)
  rw [sub_add_sub_cancel] at habs
  linarith only [h.1, h.2, habs, hω]

/-- The error in all four entries is small on the same event. -/
theorem four_trace_tails (P : ∀ n, Measure (Ω n))
    (err : ∀ n, Ω n → Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i j, TendsToZeroInProbability P (fun n ω ↦ err n ω i j)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ∃ i j, ε ≤ |err n ω i j|}) atTop (𝓝 0) := by
  let bad (k : Fin 2 × Fin 2) n := {ω | ε ≤ |err n ω k.1 k.2|}
  have hs : Tendsto (fun n ↦ ∑ k, P n (bad k n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun (k : Fin 2 × Fin 2) _ ↦ h k.1 k.2 ε hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ zero_le)
  intro n
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le (P n) (fun k ↦ bad k n))
  rintro ω ⟨i,j,hij⟩
  exact mem_iUnion.mpr ⟨(i,j),hij⟩

/-- Above one, all bulk roots lie below the threshold with margin t−1.
The Gram divisor may differ from the number of rows. -/
theorem bulkExterior_above_one {p q m : ℕ} (n : ℕ) (Z : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 < t) :
    0 < t-1 ∧ BulkExterior n x y t (t-1) Z := by
  refine ⟨sub_pos.mpr ht, ?_⟩
  let S := bulkGram n Z
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self Z).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  obtain ⟨G,hr,_⟩ := selectedRidgeBasis_spec S hS hx hy
  intro k
  have hroot := (isRidgeRoot_iff_exists_ordered_root S G).2 ⟨k,rfl⟩
  have hu := (ridgeRoot_mem_Icc S hS hx hy hroot).2
  change selectedRidgeRoot x y k S + (t-1) ≤ t
  rw [← hr k]
  linarith only [hu]

end Papers.arxiv_2612_50207.SphericalDesign
