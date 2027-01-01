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

public import Papers.arxiv_2611_05981.SquareAllowance

/-!
# Exponential decay once the conditional variance exceeds the seed
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField Comparison Ordinary Filter

variable {k d K : ℕ} {v L D : ℝ}

theorem mean_fast (h : Ordinary.Window d D) (hd : d = k - 1) (hk : 128 ≤ k)
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6)) (hl : 16 * log k ≤ k * v)
    (hD : D = rate d L) (hL : L ≤ k) :
    meanCoeff d v D ≤ exp (-((k : ℝ) * v / 2)) := by
  have hk₁ : 128 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk₂ : 0 < (k : ℝ) := by linarith
  have hg := log_pos (show 1 < (k : ℝ) by linarith)
  have he : (d : ℝ) = k - 1 := by rw [hd, Nat.cast_sub (by omega), Nat.cast_one]
  have ha : 128 * (d : ℝ) ^ 2 * L ≤ exp (4 * log k) := by
    rw [show (4 : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hk₂]
    calc
      _ ≤ (k : ℝ) * k ^ 2 * k := by
        apply mul_le_mul _ hL _ (by positivity)
        · exact mul_le_mul hk₁ (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            (by positivity) hk₂.le
        by_contra! hneg
        have ht := h.rate
        rw [hD, rate] at ht
        exact (mul_neg_of_pos_of_neg (by positivity) hneg).not_ge ht
      _ = _ := by ring
  refine (h.decay hv (L := L) hD).trans
    ((mul_le_mul_of_nonneg_right ha (exp_pos _).le).trans ?_)
  rw [← exp_add, exp_le_exp]
  linarith only [hl, hg, mul_le_mul_of_nonneg_right
    (show (k : ℝ) ≤ 2 * (d - 1 : ℝ) by linarith only [hk₁, he]) hv.1]

theorem mean_small (h : Ordinary.Window d D) (hd : d = k - 1) (hk : 128 ≤ k)
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6)) (hl : 16 * log k ≤ k * v)
    (hD : D = rate d L) (hL : L ≤ k) :
    2 * meanCoeff d v D ≤ 1 / 2 := by
  have hk' : 128 ≤ (k : ℝ) := by exact_mod_cast hk
  have hp := log_pos (show 1 < (k : ℝ) by linarith)
  have he : 4 ≤ exp (k * v / 2) :=
    le_trans (by linarith only [hk'] : 4 ≤ (k : ℝ)) ((exp_log (by linarith :
      (0 : ℝ) < k)).symm.le.trans (exp_monotone (by linarith only [hl, hp])))
  apply le_trans (mul_le_mul_of_nonneg_left (mean_fast h hd hk hv hl hD hL)
    (by norm_num : (0 : ℝ) ≤ 2))
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith only [he]

theorem signal_gap (X : Signal) :
    (X.test (fun a b ↦ |b - a|)) ^ 2 ≤ X.info := by
  refine (E_sq X.law (fun x ↦ |X.post x - X.prior x|)).trans (E_mono fun a _ ↦ ?_)
  rw [sq_abs]
  exact sq_le_hd (X.unit a) (X.closed a)

theorem tree_decay (h : Precision d L K) (hd : d = k - 1) (hk : 128 ≤ k)
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6)) (hl : 16 * log k ≤ k * v)
    {t r : ℕ} (hs : ∀ i ≥ r, v ≤ (Ordinary.boundary h.width h.window.rate K t i).variance)
    (s : ℕ) :
    (Ordinary.boundary h.width h.window.rate K t (r + s)).info ≤ 2 * (1 / 2) ^ s := by
  have hL : L ≤ k := by
    have hx := h.span.2
    rwa [hd, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at hx
  have hm := mean_small h.window hd hk hv hl rfl hL
  induction s with
  | zero =>
    rw [pow_zero, mul_one]
    exact Signal.info_bounds _ |>.2
  | succ s ih =>
    let X := Ordinary.boundary h.width h.window.rate K t (r + s)
    have hG : X.envelope ≤ 4 :=
      (h.window.boundary_envelope h.width K t (r + s)).trans (by norm_num)
    apply le_trans (h.window.contraction X hG hv (hs _ (Nat.le_add_right _ _)) K)
    rw [pow_succ, ← mul_assoc, mul_comm (2 * (1 / 2 : ℝ) ^ s)]
    exact mul_le_mul hm ih X.info_bounds.1 (by norm_num)

end

end

end Papers.arxiv_2611_05981.Square
