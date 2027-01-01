module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SymmetricMoment
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Collision probability for ordered intervals under an arbitrary Borel law
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

open Finset

variable {ν : Measure ℝ} {T : ℝ} {N : ℕ}

/-- Indicators of half-open bins, with the first bin extended below zero. -/
@[expose] def cell (T : ℝ) (i : ℕ) (x : ℝ) : ℝ := if ⌊x / T⌋₊ = i then 1 else 0

theorem cell_meas (T : ℝ) (i : ℕ) : Measurable (cell T i) :=
  Measurable.ite ((Nat.measurable_floor.comp (measurable_id.div_const T))
    (measurableSet_singleton i)) measurable_const measurable_const

theorem cell_int (ν : Measure ℝ) [IsFiniteMeasure ν] (T : ℝ) (i : ℕ) :
    Integrable (cell T i) ν :=
  (integrable_const (1 : ℝ)).mono' (cell_meas T i).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by unfold cell; split <;> norm_num)

theorem cell_pair_int (ν : Measure ℝ) [IsFiniteMeasure ν] (T : ℝ) (i : ℕ) :
    Integrable (fun p ↦ cell T i p.1 * cell T i p.2) (ν.prod ν) := by
  have hg : Measurable (fun p : ℝ × ℝ ↦ cell T i p.1 * cell T i p.2) :=
    ((cell_meas T i).comp measurable_fst).mul ((cell_meas T i).comp measurable_snd)
  refine (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  unfold cell
  split_ifs <;> norm_num

theorem cell_sum (x T : ℝ) (N : ℕ) :
    (∑ i ∈ range N, cell T i x) = if ⌊x / T⌋₊ ∈ range N then 1 else 0 :=
  sum_ite_eq _ _ (fun _ ↦ (1 : ℝ))

theorem cell_cover [IsProbabilityMeasure ν] (hp : ∀ᵐ x ∂ν, 0 ≤ x)
    (hi : Integrable (fun x ↦ x) ν) (ht : 0 < T) (hn : 0 < N)
    (he : 2 * (∫ x, x ∂ν) ≤ N * T) :
    1 / 2 ≤ ∑ i ∈ range N, ∫ x, cell T i x ∂ν := by
  have hb (x : ℝ) (hx : 0 ≤ x) : N * T ≤ N * T * (∑ i ∈ range N, cell T i x) + x := by
    rw [cell_sum]
    split
    · simpa using hx
    · next hh =>
      rw [mem_range, Nat.floor_lt (div_nonneg hx ht.le), div_lt_iff₀ ht] at hh
      simpa using le_of_not_gt hh
  have hh := integrable_finsetSum (range N) (fun i _ ↦ cell_int ν T i)
  have hu := integral_mono_ae (integrable_const _) ((hh.const_mul ((N : ℝ) * T)).add hi)
    (hp.mono hb)
  simp only [Pi.add_apply, integral_add (hh.const_mul _) hi, integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ cell_int ν T i), integral_const, probReal_univ, one_smul] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N : ℝ) * T)
  linarith only [he, hu]

theorem same_interval (ht : 0 < T) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : ⌊x / T⌋₊ = ⌊y / T⌋₊) : |x - y| ≤ T := by
  have h₁ := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hx ht.le))
  have h₂ := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hy ht.le))
  have h₃ := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (x / T))
  have h₄ := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (y / T))
  rw [he] at h₁ h₃
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

theorem cell_collision (ht : 0 < T) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (N : ℕ) :
    ∑ i ∈ range N, cell T i x * cell T i y ≤
      Set.indicator (Set.Icc (-T) T) (1 : ℝ → ℝ) (x - y) := by
  have he (i : ℕ) : cell T i x * cell T i y =
      if ⌊x / T⌋₊ = i then cell T i y else 0 := by
    simp only [cell, ite_mul, zero_mul, one_mul]
  simp only [he, sum_ite_eq]
  split
  · unfold cell
    split
    · next h =>
      have hm : x - y ∈ Set.Icc (-T) T := abs_le.mp (same_interval ht hx hy h.symm)
      rw [Set.indicator_of_mem hm]
      exact le_rfl
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

end

end

end Papers.arxiv_2611_05981.Symmetric
