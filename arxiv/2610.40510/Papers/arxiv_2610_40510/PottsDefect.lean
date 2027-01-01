module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsSmoothing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The entropy defect on simple and nonsimple pairings

Separate the error terms which vanish at fixed `t` as the graph size grows from
the terms which vanish in the subsequent limit as `t` decreases to zero.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β t M : ℝ} {g : RegPairing d n}

/-- Coefficient of the average log increment in the normalized bound. -/
@[expose] noncomputable def scale (d q : ℕ) (t : ℝ) : ℝ := (q : ℝ) * (d : ℝ) ^ 2 / t

/-- Uniform bound for the terms independent of the smoothing parameter on bad pairings. -/
@[expose] noncomputable def tailConst (d q : ℕ) (β M : ℝ) : ℝ :=
  1 + M + Real.log q + |(pottsPhi d q (β : ℂ)).re|

/-- Upper bound on the cost of each nonsimple pairing after smoothing. -/
@[expose] noncomputable def tailCost (d q : ℕ) (β M t : ℝ) : ℝ :=
  t ^ 2 * (tailConst d q β M + logBound β t +
    q * (t * logBound β t) + scale d q t * logBound β t)

lemma tailCost_nonneg (d : ℕ) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hM : 0 ≤ M) : 0 ≤ tailCost d q β M t := by
  have h := logBound_nonneg hb hb1 ht ht1
  have hl : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  unfold tailCost tailConst scale
  positivity

private lemma defect_eq (hd : 1 ≤ d) (hn : 1 ≤ n) (hq : 2 ≤ q)
    (hb : 0 < β) (ht : 0 < t) (g : RegPairing d n) :
    defect q β t g = penalty t g *
      (Real.log (penalty t g) / n - Real.log (Z q β g) / n + (pottsPhi d q (β : ℂ)).re -
        stirlingError d n q / n - q * (t * logBound β t) -
        scale d q t * (switchVariation (density q β t) g / ((d * n : ℕ) : ℝ) ^ 2) -
        avgError q β g) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hd0 : (0 : ℝ) < d := by positivity
  rw [defect, offset, log_density hq hb ht, scale, Nat.cast_mul]
  field_simp
  ring

private lemma divide_variation (hd : 1 ≤ d) (hn : 1 ≤ n) {x y A : ℝ}
    (h : x ≤ ((d * n : ℕ) : ℝ) * A + y) :
    x / ((d * n : ℕ) : ℝ) ^ 2 ≤ A / ((d * n : ℕ) : ℝ) + y / ((d * n : ℕ) : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < ((d * n : ℕ) : ℝ) := by positivity
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  field_simp

lemma defect_simple (hd : 1 ≤ d) (hn : 1 ≤ n) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hg : SimpleGraph.IsSimplePairing g) :
    (pottsPhi d q (β : ℂ)).re - Real.log (Z q β g) / n ≤
      defect q β t g + (stirlingError d n q / n + q * (t * logBound β t)) +
        scale d q t * ((badCount d * logBound β t) / ((d * n : ℕ) : ℝ) +
          switchVariation (Z q β) g / ((d * n : ℕ) : ℝ) ^ 2) + avgError q β g := by
  have h := divide_variation hd hn (variation_simple hq hb hb1 ht ht1 hg)
  have hscale : 0 ≤ scale d q t := by unfold scale; positivity
  rw [defect_eq hd hn hq hb ht, penalty, ite_eq_left hg, Real.log_one, one_mul, zero_div]
  linarith only [mul_le_mul_of_nonneg_left h hscale]

lemma defect_nonsimple (hd : 1 ≤ d) (hn : 1 ≤ n) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hst : stirlingError d n q / n ≤ 1)
    (hm : ∀ (ρ : Fin q → ℝ) Q, IsEdgeMarginal ρ Q → |loss d β ρ Q| ≤ M)
    (hg : SimpleGraph.IsPairing g) (hns : ¬ SimpleGraph.IsSimplePairing g) :
    -defect q β t g ≤ tailCost d q β M t := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hp : (0 : ℝ) < ((d * n : ℕ) : ℝ) := by positivity
  have hz : Real.log (Z q β g) / n ≤ Real.log q := by
    rw [div_le_iff₀ hn0, mul_comm]; exact logZ_upper hq hb hb1 g
  have hlog : -logBound β t ≤ Real.log (t ^ 2) / n := by
    rw [le_div_iff₀ hn0, Real.log_pow, Nat.cast_ofNat]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := mul_le_mul_of_nonneg_left hn1 (logBound_nonneg hb hb1 ht ht1)
    unfold logBound at *
    linarith only [h, Real.log_nonpos hb.le hb1]
  have hv : switchVariation (density q β t) g / ((d * n : ℕ) : ℝ) ^ 2 ≤ logBound β t := by
    rw [div_le_iff₀ (sq_pos_of_pos hp), mul_comm]; exact variation_global hq hb hb1 ht ht1 hg
  have hscale : 0 ≤ scale d q t := by unfold scale; positivity
  rw [defect_eq hd hn hq hb ht, penalty, ite_eq_right hns, tailCost, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  unfold tailConst
  linarith only [hz, hlog, hst, mul_le_mul_of_nonneg_left hv hscale,
    avgError_le hd hn hq hb hm hg, neg_le_abs (pottsPhi d q (β : ℂ)).re]

end Papers.arxiv_2610_40510.PottsEntropy
