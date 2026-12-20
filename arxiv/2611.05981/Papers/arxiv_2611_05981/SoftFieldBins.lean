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

public import Papers.arxiv_2611_05981.SoftFieldWindow
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A collision estimate for the difference of two independent shifts
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Finset

variable {A : Type} {p u : A → ℝ} {d T : ℝ} {N : ℕ}

/-- Weight contributed to bin i by one outcome. -/
@[expose] def bin (p u : A → ℝ) (T : ℝ) (i : ℕ) (x : A) :=
  if ⌊u x / T⌋₊ = i then p x else 0

theorem bin_sum (hp : ∀ x, 0 ≤ p x) (hs : Summable p) (u : A → ℝ) (T : ℝ) (i : ℕ) :
    Summable (bin p u T i) := by
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · intro x
    unfold bin
    split <;> simp [hp]
  · intro x
    unfold bin
    split <;> simp [hp]

/-- The first N bins cover at least half of the mass as soon as the
right endpoint exceeds twice the mean, including when the mean is zero. -/
theorem bin_cover (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1) (hu : ∀ x, 0 ≤ u x)
    (hd : HasSum (fun x ↦ p x * u x) d) (ht : 0 < T) (hn : 0 < N)
    (h : 2 * d ≤ N * T) : 1 / 2 ≤ ∑ i ∈ range N, ∑' x, bin p u T i x := by
  have hb := hasSum_sum (s := range N) (fun i _ ↦ (bin_sum hp hs.summable u T i).hasSum)
  have h₁ := hs.mul_left (N * T)
  have h₂ := (hb.mul_left (N * T)).add hd
  have hv (x : A) : (N : ℝ) * T * p x ≤
      N * T * (∑ i ∈ range N, bin p u T i x) + p x * u x := by
    rw [show (∑ i ∈ range N, bin p u T i x) =
        if ⌊u x / T⌋₊ ∈ range N then p x else 0 from sum_ite_eq _ _ (fun _ ↦ p x)]
    split
    · exact le_add_of_nonneg_right (mul_nonneg (hp _) (hu _))
    · next he =>
      rw [mem_range, Nat.floor_lt (div_nonneg (hu _) ht.le), div_lt_iff₀ ht] at he
      rw [mul_zero, zero_add, mul_comm (p x)]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt he) (hp x)
  have hh := h₁.summable.tsum_le_tsum hv h₂.summable
  rw [h₁.tsum_eq, h₂.tsum_eq] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N : ℝ) * T)
  linarith only [hh, h]

private theorem same_bin (ht : 0 < T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ⌊a / T⌋₊ = ⌊b / T⌋₊) : |a - b| ≤ T := by
  have h1 := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg ha ht.le))
  have h2 := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hb ht.le))
  have h3 := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (a / T))
  have h4 := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (b / T))
  rw [he] at h1 h3
  rw [abs_le]
  constructor <;> linarith only [h1, h2, h3, h4]

private theorem bin_collision (hp : ∀ x, 0 ≤ p x) (hu : ∀ x, 0 ≤ u x) (ht : 0 < T)
    (N : ℕ) (x y : A) :
    ∑ i ∈ range N, bin p u T i x * bin p u T i y ≤
      if |u x - u y| ≤ T then p x * p y else 0 := by
  have he (i : ℕ) : bin p u T i x * bin p u T i y =
      if ⌊u x / T⌋₊ = i then p x * bin p u T i y else 0 := by
    unfold bin
    rw [ite_mul, zero_mul]
  simp only [he, sum_ite_eq]
  split
  · unfold bin
    split
    · next h => rw [ite_eq_left (same_bin ht (hu _) (hu _) h.symm)]
    · rw [mul_zero]
      split <;> first | exact mul_nonneg (hp _) (hp _) | exact le_rfl
  · split <;> first | exact mul_nonneg (hp _) (hp _) | exact le_rfl

/-- The probability that the difference of two independent samples
lies in the symmetric interval of radius T. -/
@[expose] def central (p u : A → ℝ) (T : ℝ) :=
  ∑' x : A × A, if |u x.1 - u x.2| ≤ T then p x.1 * p x.2 else 0

theorem bin_bound (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1) (hu : ∀ x, 0 ≤ u x)
    (hd : HasSum (fun x ↦ p x * u x) d) (ht : 0 < T) (hn : 0 < N)
    (h : 2 * d ≤ N * T) : 1 / (4 * N : ℝ) ≤ central p u T := by
  let b (i : ℕ) := ∑' x, bin p u T i x
  let V (x : A × A) := if |u x.1 - u x.2| ≤ T then p x.1 * p x.2 else 0
  have hv : Summable V := by
    have h' := summable_mul_of_summable_norm hs.summable.norm hs.summable.norm
    refine Summable.of_nonneg_of_le ?_ ?_ h'
    · intro x
      unfold V
      split <;> first | exact mul_nonneg (hp _) (hp _) | exact le_rfl
    · intro x
      unfold V
      split <;> first | exact mul_nonneg (hp _) (hp _) | exact le_rfl
  have hu' (i : ℕ) : HasSum
      (fun x : A × A ↦ bin p u T i x.1 * bin p u T i x.2) (b i ^ 2) := by
    rw [sq]
    have hh := bin_sum hp hs.summable u T i
    exact hh.hasSum.mul hh.hasSum (summable_mul_of_summable_norm hh.norm hh.norm)
  have ha := hasSum_sum (s := range N) (fun i _ ↦ hu' i)
  have hl : ∑ i ∈ range N, b i ^ 2 ≤ central p u T := by
    rw [← ha.tsum_eq]
    exact ha.summable.tsum_le_tsum (fun x ↦ bin_collision hp hu ht N x.1 x.2) hv
  have hc := sum_mul_sq_le_sq_mul_sq (range N) (fun _ ↦ (1 : ℝ)) b
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hc
  have h₁ : 1 / 2 ≤ ∑ i ∈ range N, b i := bin_cover hp hs hu hd ht hn h
  have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h₁ 2
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₂, hc, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)]

end

end

end Papers.arxiv_2611_05981.SoftField
