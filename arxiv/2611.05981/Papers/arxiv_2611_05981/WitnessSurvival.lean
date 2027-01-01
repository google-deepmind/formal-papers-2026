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

public import Papers.arxiv_2611_05981.WitnessPrefix
public import Papers.arxiv_2611_05981.CoreSurvival

/-!
# A uniform finite-population correction for the matrix intensity
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}
  {τ : ℝ}
  {t D p δ a b β ν : ℝ} {h l s : ℕ}

open Filter ForcingDrift
open scoped Topology

theorem rho_two (hk : 2 ≤ k) (hn : k ≤ n) (m : ℕ) :
    ((n : ℝ) - 1) * rho n k m 2 = ((k : ℝ) - 1) * rate n k m := by
  have hc : (n - 1).choose (k - 1) * (k - 1) =
      (n - 1) * (n - 2).choose (k - 2) := by
    simpa [Nat.sub_sub] using Nat.choose_mul (n := n - 1) (show 1 ≤ k - 1 by omega)
  have he := congrArg (fun v : ℕ ↦ (v : ℝ)) hc
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at he
  rw [rho, ← unit_rate (by omega : 0 < k) hn m, ← mul_assoc, ← he]
  ring

theorem rho_nonneg (n k m s : ℕ) : 0 ≤ rho n k m s :=
  mul_nonneg (Nat.cast_nonneg _) (unit_nonneg ..)

theorem rho_mono (hs : 2 ≤ s) (n k m : ℕ) : rho n k m s ≤ rho n k m 2 :=
  mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le_sub_left hs n))) (unit_nonneg ..)

theorem rho_bounds (hk : 2 ≤ k) (hn : k ≤ n) (m : ℕ) :
    (k - 1 : ℝ) * rate n k m ≤ n * rho n k m 2 ∧
      n * rho n k m 2 ≤ k * rate n k m := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (k : ℝ) ≤ n := by exact_mod_cast hn
  have ht := rate_nonneg (by omega : 0 < k) hn m
  have hl : rho n k m 2 ≤ rate n k m := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (n : ℝ) - 1)
    rw [rho_two hk hn]
    exact mul_le_mul_of_nonneg_right (by linarith) ht
  constructor
  · linarith only [rho_two hk hn m, rho_nonneg n k m 2]
  · linarith only [rho_two hk hn m, hl]

theorem rho_lower (hk : 2 ≤ k) (hn : k ≤ n) (m : ℕ) (hp : 0 ≤ p)
    (hu : p ≤ 1 / 40) (hN : N = n * p) (hsize : (k : ℝ) ≤ N) (hs : (s : ℝ) ≤ 3 * N) :
    (1 - 4 * k * p) * rho n k m 2 ≤ rho n k m s := by
  have hz : 0 ≤ 1 - 4 * p := by linarith
  have hc : (1 - 4 * p) * (↑(n - 1 : ℕ) : ℝ) ≤ ↑(n - s + 1 - (k - 2) : ℕ) := by
    have he : (n : ℝ) ≤ ↑(n - s + 1 - (k - 2) : ℕ) + (s : ℝ) + k := by
      exact_mod_cast (show n ≤ n - s + 1 - (k - 2) + s + k by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith only [he, hsize, hs, hN, hz]
  have hb := CoreLaw.choose_lower hz hc
  rw [Nat.sub_sub] at hb
  have he := CoreLaw.power_loss (show 0 ≤ 4 * p by positivity) (by linarith : 4 * p ≤ 1)
    le_rfl (k - 2)
  rw [one_pow] at he
  have hw : 1 - 4 * k * p ≤ (1 - 4 * p) ^ (k - 2) := by
    have ha : (↑(k - 2 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith only [he, mul_le_mul_of_nonneg_right ha hp]
  rw [rho, rho, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)).trans hb) (unit_nonneg ..)

theorem rho_gap (hk : 2 ≤ k) (hn : k ≤ n) (m : ℕ) (ht : 0 < rate n k m)
    (ht' : rate n k m ≤ k) (hp : 0 ≤ p) (hu : p ≤ 1 / 40)
    (ha : k * p * rate n k m ≤ 1) (hN : N = n * p)
    (hsize : (k : ℝ) ≤ N) (hs : (s : ℝ) ≤ 3 * N) (hs' : 2 ≤ s) :
    |N * rho n k m s - k * p * rate n k m| ≤ 5 / rate n k m := by
  have hn' : 0 ≤ N := by rw [hN]; positivity
  have hb := rho_bounds hk hn m
  have hl : (k - 1 : ℝ) * p * rate n k m ≤ N * rho n k m 2 := by
    rw [hN]
    linarith only [mul_le_mul_of_nonneg_right hb.1 hp]
  have hh : N * rho n k m 2 ≤ k * p * rate n k m := by
    rw [hN]
    linarith only [mul_le_mul_of_nonneg_right hb.2 hp]
  have h₁ : p * rate n k m ≤ 1 / rate n k m := by
    rw [le_div_iff₀ ht]
    exact le_trans (mul_le_mul_of_nonneg_right
      ((mul_comm p _).le.trans (mul_le_mul_of_nonneg_right ht' hp)) ht.le) ha
  have h₂ : k * p ≤ 1 / rate n k m := (le_div_iff₀ ht).mpr ha
  have h₃ : k * p * (N * rho n k m 2) ≤ 1 / rate n k m :=
    (mul_le_of_le_one_right (by positivity) (hh.trans ha)).trans h₂
  rw [abs_le]
  constructor
  · have h₄ := mul_le_mul_of_nonneg_left (rho_lower hk hn m hp hu hN hsize hs) hn'
    rw [show 5 / rate n k m = 5 * (1 / rate n k m) by ring]
    linarith only [hl, h₁, h₃, h₄]
  · exact (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (rho_mono hs' n k m) hn').trans hh)).trans
      (by positivity)

/-- A single width threshold controls the approximation for all admissible
enlarged sets. The condition k ≤ N only asks that n be sufficiently large. -/
theorem eventual_rho (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ n ≥ k, (k : ℝ) ≤ expectedUnforced k n →
      ∀ s : ℕ, 2 ≤ s → (s : ℝ) ≤ 3 * expectedUnforced k n →
        |expectedUnforced k n * rho n k (prefixCount k n) s - 13 / 34| ≤ δ := by
  filter_upwards [eventually_large, eventual_rate_scale (half_pos hd),
    eventual_rate_scale (by norm_num : (0 : ℝ) < 1 / 2),
    log_width.eventually_ge_atTop (10 / δ)] with k hk hh ha hb n hn hN s hs hw
  have ht := prefix_pos hk hn
  have ht' := prefix_bounds hk hn
  have hδ : 5 / prefixRate k n ≤ δ / 2 := by
    rw [div_le_iff₀ ht]
    linarith only [(div_le_iff₀ hd).mp (hb.trans ht'.1)]
  have hp : k * exp (-prefixRate k n) * prefixRate k n ≤ 1 := by
    linarith only [(abs_le.mp (ha n hn)).2]
  have he := rho_gap hk.hk hn (prefixCount k n) ht ht'.2.2 (exp_pos _).le
    (prefix_small hk hn) hp (mean_eq hk.hk hn) hN hw hs
  refine (abs_sub_le _ (k * exp (-prefixRate k n) * prefixRate k n) _).trans ?_
  exact (add_le_add (he.trans hδ) (hh n hn)).trans_eq (add_halves δ)

end

end

end Papers.arxiv_2611_05981.Witness
