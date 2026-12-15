/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2609_07802.Elementary
import Mathlib.Analysis.PSeries
import Papers.arxiv_2609_07802.Common

/-!
# Tail sums `Σ_{k≥d} (log k + c)/(k^{3/2}(k+1)^{3/2})`

`2d² Σ_{k≥d} (log k + c)/(k^{3/2}(k+1)^{3/2}) − log d → c + 1/2`, proved by a discrete
Stolz–Cesàro squeeze against `(log d + c + 1/2)/(2d²)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset Filter Topology

/-- The weight `ν_k = k^{-3/2}(k+1)^{-3/2}` times `(log k + c)`. -/
def wt (c : ℝ) (k : ℕ) : ℝ :=
  (Real.log k + c) / ((k : ℝ) ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2))

theorem wt_def (c : ℝ) (k : ℕ) : wt c k =
    (Real.log k + c) / ((k : ℝ) ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := (rfl)

/-- `k^{3/2}(k+1)^{3/2} = k(k+1) g` with `g = √(k(k+1))`. -/
private theorem denom_eq (k : ℕ) :
    (k : ℝ) ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) =
      (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) := by
  rw [rpow_three_halves (by positivity), rpow_three_halves (by positivity),
    Real.sqrt_mul (by positivity)]
  ring

theorem abs_wt_le (c : ℝ) (k : ℕ) : |wt c k| ≤ (1 + |c|) * (1 / (k : ℝ) ^ 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [wt_def]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  rw [wt_def, denom_eq, abs_div]
  have hg : (k : ℝ) ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hlog : |Real.log k + c| ≤ (1 + |c|) * k := by
    have h1 := Real.log_le_sub_one_of_pos hk0
    have h2 := Real.log_nonneg hk'
    rw [abs_le]; constructor <;> nlinarith [abs_nonneg c, neg_abs_le c, le_abs_self c]
  rw [abs_of_pos (show (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) by
    positivity)]
  rw [div_le_iff₀ (by positivity)]
  calc |Real.log k + c| ≤ (1 + |c|) * k := hlog
    _ ≤ (1 + |c|) * (1 / (k : ℝ) ^ 2) * ((k : ℝ) * ((k : ℝ) + 1) * (k : ℝ)) := by
        field_simp; nlinarith [abs_nonneg c]
    _ ≤ (1 + |c|) * (1 / (k : ℝ) ^ 2) *
          ((k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))) := by
        gcongr

theorem summable_wt (c : ℝ) : Summable (wt c) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (1 + |c|) * (1 / (k : ℝ) ^ 2)) ?_ ?_
  · exact (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
  · intro k; rw [Real.norm_eq_abs]; exact abs_wt_le c k

/-- The tail `τ_c(d) = Σ_{j≥0} w_c(d+j)`. -/
def tailWt (c : ℝ) (d : ℕ) : ℝ := ∑' j, wt c (d + j)

theorem tailWt_def (c : ℝ) (d : ℕ) : tailWt c d = ∑' j, wt c (d + j) := (rfl)

theorem summable_wt_shift (c : ℝ) (d : ℕ) : Summable fun j ↦ wt c (d + j) := by
  have := (summable_nat_add_iff d).mpr (summable_wt c)
  simpa [add_comm] using this

theorem tailWt_succ (c : ℝ) (d : ℕ) : tailWt c d = wt c d + tailWt c (d + 1) := by
  rw [tailWt_def, tailWt_def, (summable_wt_shift c d).tsum_eq_zero_add]
  simp only [add_zero]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [show d + (j + 1) = d + 1 + j by ring]

theorem hasSum_wt_shift (c : ℝ) (d : ℕ) : HasSum (fun j ↦ wt c (d + j)) (tailWt c d) :=
  (summable_wt_shift c d).hasSum

theorem tendsto_tailWt_zero (c : ℝ) : Tendsto (tailWt c) atTop (𝓝 0) := by
  have := tendsto_sum_nat_add (wt c)
  refine this.congr fun d ↦ ?_
  rw [tailWt_def]
  congr 1; funext j; rw [add_comm]

/-- Discrete squeeze: if `a → 0`, `b` is antitone with `b → 0`, and
`|a_d − a_{d+1}| ≤ ε (b_d − b_{d+1})` from `D` on, then `|a_d| ≤ ε b_d` from `D` on. -/
theorem abs_le_of_diff_le {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) {ε : ℝ} {D : ℕ}
    (h : ∀ d, D ≤ d → |a d - a (d + 1)| ≤ ε * (b d - b (d + 1))) :
    ∀ d, D ≤ d → |a d| ≤ ε * b d := by
  intro d hd
  have hpart : ∀ M, |a d - a (d + M)| ≤ ε * (b d - b (d + M)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have h1 := h (d + M) (by omega)
      rw [show d + (M + 1) = d + M + 1 by ring]
      calc |a d - a (d + M + 1)| = |(a d - a (d + M)) + (a (d + M) - a (d + M + 1))| := by
            ring_nf
        _ ≤ |a d - a (d + M)| + |a (d + M) - a (d + M + 1)| := abs_add_le _ _
        _ ≤ ε * (b d - b (d + M)) + ε * (b (d + M) - b (d + M + 1)) := add_le_add ih h1
        _ = ε * (b d - b (d + M + 1)) := by ring
  have ha1 : Tendsto (fun M ↦ a (d + M)) atTop (𝓝 0) := by
    have := ha.comp (tendsto_add_atTop_nat d)
    refine this.congr fun M ↦ ?_
    simp [Function.comp, add_comm]
  have hb1 : Tendsto (fun M ↦ b (d + M)) atTop (𝓝 0) := by
    have := hb.comp (tendsto_add_atTop_nat d)
    refine this.congr fun M ↦ ?_
    simp [Function.comp, add_comm]
  have ha' : Tendsto (fun M ↦ |a d - a (d + M)|) atTop (𝓝 (|a d - 0|)) :=
    ((tendsto_const_nhds (x := a d)).sub ha1).abs
  have hb' : Tendsto (fun M ↦ ε * (b d - b (d + M))) atTop (𝓝 (ε * (b d - 0))) :=
    (tendsto_const_nhds.mul ((tendsto_const_nhds (x := b d)).sub hb1))
  have := le_of_tendsto_of_tendsto' ha' hb' hpart
  simpa using this

private theorem tendsto_inv_nat' : Tendsto (fun d : ℕ ↦ 1 / (d : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

/-- With `g = √(x(x+1))` and `x ≥ 1`: `|(2x + 1 − 2g)/(2x²(x+1)²)| ≤ (1/8)/(x²(x+1)²)`. -/
private theorem local_gap_bound {x : ℝ} (hx : 1 ≤ x) :
    |(2 * x + 1 - 2 * Real.sqrt (x * (x + 1))) / (2 * x ^ 2 * (x + 1) ^ 2)| ≤
      1 / 8 * (1 / (x ^ 2 * (x + 1) ^ 2)) := by
  have hx0 : 0 < x := by linarith
  set g := Real.sqrt (x * (x + 1))
  have hg2 : g ^ 2 = x * (x + 1) := Real.sq_sqrt (by positivity)
  have hg0 : 0 < g := Real.sqrt_pos.mpr (by positivity)
  have hgd : x ≤ g := Real.le_sqrt_of_sq_le (by nlinarith)
  have hgu : 2 * g ≤ 2 * x + 1 := by nlinarith
  -- `0 ≤ 2x + 1 − 2g ≤ 1/(4x)`
  have hgap : (2 * x + 1 - 2 * g) * (2 * x + 1 + 2 * g) = 1 := by nlinarith
  have hgap' : 2 * x + 1 - 2 * g ≤ 1 / (4 * x) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  rw [abs_of_nonneg (by apply div_nonneg <;> nlinarith)]
  rw [div_le_iff₀ (by positivity)]
  have : 2 * x + 1 - 2 * g ≤ 1 / 4 := by
    calc 2 * x + 1 - 2 * g ≤ 1 / (4 * x) := hgap'
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  field_simp
  linarith

/-- With `ℓ = log(1 + 1/x)` and `x ≥ 1`: `|(2x²ℓ − (2x+1))/(4x²(x+1)²)| ≤ (3/4)/(x²(x+1)²)`. -/
private theorem local_log_bound {x : ℝ} (hx : 1 ≤ x) :
    |(2 * x ^ 2 * Real.log (1 + 1 / x) - (2 * x + 1)) / (4 * x ^ 2 * (x + 1) ^ 2)| ≤
      3 / 4 * (1 / (x ^ 2 * (x + 1) ^ 2)) := by
  have hx0 : 0 < x := by linarith
  set ℓ := Real.log (1 + 1 / x)
  have hℓ1 : ℓ ≤ 1 / x := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / x); linarith
  have hℓ2 : 1 / (x + 1) < ℓ := by
    have := div_one_add_lt_log_one_add (show (0 : ℝ) < 1 / x by positivity)
    rwa [show 1 / x / (1 + 1 / x) = 1 / (x + 1) by field_simp] at this
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * x ^ 2 * (x + 1) ^ 2),
    div_le_iff₀ (by positivity)]
  have h1 : 2 * x ^ 2 * ℓ ≤ 2 * x := by
    calc 2 * x ^ 2 * ℓ ≤ 2 * x ^ 2 * (1 / x) := by gcongr
      _ = 2 * x := by field_simp
  have h2 : 2 * x - 2 ≤ 2 * x ^ 2 * ℓ := by
    have : 2 * x ^ 2 * (1 / (x + 1)) ≤ 2 * x ^ 2 * ℓ := by gcongr
    refine le_trans ?_ this
    rw [mul_one_div, le_div_iff₀ (by positivity)]; nlinarith
  rw [abs_le]
  field_simp
  constructor <;> nlinarith

/-- Algebraic decomposition of the local error, given `g² = x(x+1)`. -/
private theorem local_decomp {x g L ℓ c : ℝ} (hx : 0 < x) (hg0 : 0 < g)
    (hg2 : g ^ 2 = x * (x + 1)) :
    (L + c) / (x * (x + 1) * g) -
        ((L + c + 1 / 2) / (2 * x ^ 2) - (L + ℓ + c + 1 / 2) / (2 * (x + 1) ^ 2)) =
      -(L + c) * ((2 * x + 1 - 2 * g) / (2 * x ^ 2 * (x + 1) ^ 2)) +
        (2 * x ^ 2 * ℓ - (2 * x + 1)) / (4 * x ^ 2 * (x + 1) ^ 2) := by
  have hν : (L + c) / (x * (x + 1) * g) = (L + c) * g / (x ^ 2 * (x + 1) ^ 2) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(L + c) * x * (x + 1)) * hg2
  rw [hν]
  field_simp
  ring

/-- The key local estimate: `|w_c(d) − (B_d − B_{d+1})| ≤ (|log d + c|/8 + 3/4)/(d²(d+1)²)`
where `B_d = (log d + c + 1/2)/(2d²)`, so `(d+1)³ |w_c(d) − (B_d − B_{d+1})| → 0`. -/
private theorem local_estimate (c : ℝ) (d : ℕ) (hd : 1 ≤ d) :
    |wt c d - ((Real.log d + c + 1 / 2) / (2 * (d : ℝ) ^ 2) -
        (Real.log ((d + 1 : ℕ) : ℝ) + c + 1 / 2) / (2 * ((d + 1 : ℕ) : ℝ) ^ 2))| ≤
      (|Real.log d + c| / 8 + 3 / 4) * (1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hA := local_gap_bound hd'
  have hB := local_log_bound hd'
  have hg2 : Real.sqrt ((d : ℝ) * ((d : ℝ) + 1)) ^ 2 = (d : ℝ) * ((d : ℝ) + 1) :=
    Real.sq_sqrt (by positivity)
  have hg0 : 0 < Real.sqrt ((d : ℝ) * ((d : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  set L := Real.log d
  set g := Real.sqrt ((d : ℝ) * ((d : ℝ) + 1)) with hg_def
  set ℓ := Real.log (1 + 1 / (d : ℝ)) with hℓ_def
  have hlog1 : Real.log ((d + 1 : ℕ) : ℝ) = L + ℓ := by
    rw [hℓ_def, ← Real.log_mul hd0.ne' (by positivity)]
    congr 1; push_cast; field_simp
  rw [hlog1, wt_def, denom_eq, ← hg_def]
  push_cast
  rw [local_decomp hd0 hg0 hg2]
  calc |-(L + c) * ((2 * (d : ℝ) + 1 - 2 * g) / (2 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)) +
        (2 * (d : ℝ) ^ 2 * ℓ - (2 * (d : ℝ) + 1)) / (4 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)|
      ≤ |L + c| * |(2 * (d : ℝ) + 1 - 2 * g) / (2 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)| +
        |(2 * (d : ℝ) ^ 2 * ℓ - (2 * (d : ℝ) + 1)) / (4 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)| := by
        rw [← abs_neg (L + c), ← abs_mul]; exact abs_add_le _ _
    _ ≤ |L + c| * (1 / 8 * (1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2))) +
        3 / 4 * (1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)) := by
        gcongr
    _ = (|L + c| / 8 + 3 / 4) * (1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2)) := by ring

/-- The coefficient `(|log d + c|/8 + 3/4)·(2/d)` of the local estimate tends to zero. -/
private theorem tendsto_local_coeff (c : ℝ) :
    Tendsto (fun d : ℕ ↦ (|Real.log d + c| / 8 + 3 / 4) * (2 / (d : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ ↦ (Real.log d / 8 + |c| / 8 + 3 / 4) * (2 / (d : ℝ))) atTop
      (𝓝 0) := by
    have hl : Tendsto (fun d : ℕ ↦ Real.log d / (d : ℝ)) atTop (𝓝 0) := by
      have := (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero
      refine (this.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards with d; simp [Function.comp]
    have := (hl.const_mul (1 / 4)).add (tendsto_inv_nat'.const_mul (|c| / 4 + 3 / 2))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun d ↦ ?_
    ring
  refine squeeze_zero' (Eventually.of_forall fun d ↦ by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl0 := Real.log_nonneg hd'
  gcongr
  calc |Real.log d + c| / 8 ≤ (|Real.log d| + |c|) / 8 := by gcongr; exact abs_add_le _ _
    _ = Real.log d / 8 + |c| / 8 := by rw [abs_of_nonneg hl0]; ring

/-- One squeeze step: once the coefficient of `local_estimate` is at most `ε`, the local error
is at most `ε (1/d² − 1/(d+1)²)`. -/
private theorem local_step (c : ℝ) {ε : ℝ} {d : ℕ} (hd1 : 1 ≤ d)
    (hε' : (|Real.log d + c| / 8 + 3 / 4) * (2 / (d : ℝ)) ≤ ε) :
    |wt c d - ((Real.log d + c + 1 / 2) / (2 * (d : ℝ) ^ 2) -
        (Real.log ((d + 1 : ℕ) : ℝ) + c + 1 / 2) / (2 * ((d + 1 : ℕ) : ℝ) ^ 2))| ≤
      ε * (1 / (d : ℝ) ^ 2 - 1 / ((d + 1 : ℕ) : ℝ) ^ 2) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε'
  refine (local_estimate c d hd1).trans ?_
  have hbd : 1 / (d : ℝ) ^ 2 - 1 / ((d + 1 : ℕ) : ℝ) ^ 2 =
      (2 * (d : ℝ) + 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) := by
    push_cast; field_simp; ring
  rw [hbd]
  -- `(X) * 1/(d²(d+1)²) ≤ ε (2d+1)/(d²(d+1)²)` from `X·(2/d) ≤ ε` and `2d+1 ≥ 2/d·...`
  have hX : 0 ≤ |Real.log d + c| / 8 + 3 / 4 := by positivity
  have hden : (0 : ℝ) < (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 := by positivity
  rw [mul_one_div, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ hden.le
  have h2 : (|Real.log d + c| / 8 + 3 / 4) * (2 / (d : ℝ)) * (d : ℝ) ≤ ε * (2 * (d : ℝ) + 1) := by
    calc (|Real.log d + c| / 8 + 3 / 4) * (2 / (d : ℝ)) * (d : ℝ) ≤ ε * d := by
          gcongr
      _ ≤ ε * (2 * (d : ℝ) + 1) := by gcongr; linarith
  calc |Real.log d + c| / 8 + 3 / 4 ≤ (|Real.log d + c| / 8 + 3 / 4) * 2 := by linarith
    _ = (|Real.log d + c| / 8 + 3 / 4) * (2 / (d : ℝ)) * (d : ℝ) := by
        field_simp
    _ ≤ ε * (2 * (d : ℝ) + 1) := h2

/-- If `a → 0` and for every `ε > 0` eventually `|a_d − a_{d+1}| ≤ ε (1/d² − 1/(d+1)²)`,
then `d² a_d → 0`. -/
private theorem tendsto_sq_mul_of_diff {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hloc : ∀ ε > 0, ∃ D, ∀ d, D ≤ d →
      |a d - a (d + 1)| ≤ ε * (1 / (d : ℝ) ^ 2 - 1 / ((d + 1 : ℕ) : ℝ) ^ 2)) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * a d) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D, hD⟩ := hloc (ε / 2) (by positivity)
  have hbnd := abs_le_of_diff_le (b := fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) ha tendsto_inv_sq hD
  refine ⟨max D 1, fun d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := le_of_max_le_right hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  have := hbnd d (le_of_max_le_left hd)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by positivity)]
  calc (d : ℝ) ^ 2 * |a d| ≤ (d : ℝ) ^ 2 * (ε / 2 * (1 / (d : ℝ) ^ 2)) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- `2d² τ_c(d) − log d → c + 1/2`. -/
theorem tendsto_tailWt (c : ℝ) :
    Tendsto (fun d : ℕ ↦ 2 * (d : ℝ) ^ 2 * tailWt c d - Real.log d) atTop (𝓝 (c + 1 / 2)) := by
  set B : ℕ → ℝ := fun d ↦ (Real.log d + c + 1 / 2) / (2 * (d : ℝ) ^ 2) with hB
  set a : ℕ → ℝ := fun d ↦ tailWt c d - B d with ha_def
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have := ((tendsto_log_div_sq.add (tendsto_inv_sq.const_mul (c + 1 / 2))).div_const 2)
    simp only [mul_zero, add_zero, zero_div] at this
    refine this.congr fun d ↦ ?_
    simp only [hB]; ring
  have ha : Tendsto a atTop (𝓝 0) := by simpa using (tendsto_tailWt_zero c).sub hBlim
  -- the local errors are eventually `ε`-small relative to `1/d² − 1/(d+1)²`
  have hloc : ∀ ε > 0, ∃ D, ∀ d, D ≤ d →
      |a d - a (d + 1)| ≤ ε * (1 / (d : ℝ) ^ 2 - 1 / ((d + 1 : ℕ) : ℝ) ^ 2) := by
    intro ε hε
    obtain ⟨D, hD⟩ :=
      ((tendsto_local_coeff c).eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨max D 1, fun d hd ↦ ?_⟩
    have hdiff : a d - a (d + 1) = wt c d - (B d - B (d + 1)) := by
      simp only [ha_def]; rw [tailWt_succ c d]; ring
    rw [hdiff]
    exact local_step c (le_of_max_le_right hd) (hD d (le_of_max_le_left hd)).le
  -- conclude `d² a_d → 0`
  have hsq := tendsto_sq_mul_of_diff ha hloc
  have := (hsq.const_mul 2).add (tendsto_const_nhds (x := c + 1 / 2))
  simp only [mul_zero, zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [ha_def, hB]
  field_simp
  ring

end Papers.arxiv_2609_07802
