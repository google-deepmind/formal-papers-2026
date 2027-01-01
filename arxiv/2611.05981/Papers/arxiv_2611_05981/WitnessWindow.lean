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

public import Papers.arxiv_2611_05981.WitnessSurvival

/-!
# The first-moment window at the rounded prefix density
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

/-- A sufficiently large width and instance size for the first moment. -/
structure Window (k n : ℕ) (T δ : ℝ) : Prop where
  large : Large k
  fits : k ≤ n
  mean : (k : ℝ) ≤ expectedUnforced k n
  test : log 2 ≤ T
  high : 12 * exp (2 * T) ≤ prefixRate k n
  rare : k * exp (-prefixRate k n) * prefixRate k n ≤ 1
  stable : ∀ w : ℕ, 2 ≤ w → (w : ℝ) ≤ 3 * expectedUnforced k n →
    |expectedUnforced k n * rho n k (prefixCount k n) w - 13 / 34| ≤ δ

theorem mean_grows (hk : Large k) : Tendsto (expectedUnforced k) atTop atTop := by
  have ha : Tendsto (fun n : ℕ ↦ (n : ℝ) / (8 * k * log k)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (mul_pos (mul_pos (by norm_num) hk.kpos) hk.lpos)
  refine tendsto_atTop_mono' _ ?_ ha
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (parameters_of_width (large_width hk) hn).2

theorem eventual_window (ht : log 2 ≤ T) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Window k n T δ := by
  filter_upwards [eventually_large, eventual_rho hd,
    log_width.eventually_ge_atTop (12 * exp (2 * T)),
    eventual_rate_scale (by norm_num : (0 : ℝ) < 1 / 2)] with k hk hr hT hp
  filter_upwards [eventually_ge_atTop k, (mean_grows hk).eventually_ge_atTop k] with n hn hN
  refine ⟨hk, hn, hN, ht, hT.trans (prefix_bounds hk hn).1, ?_, hr n hn hN⟩
  linarith only [(abs_le.mp (hp n hn)).2]

/-- Radius of the row and column windows, scaled by the expected unforced count. -/
structure Sizes (s q r : ℕ) (N : ℝ) : Prop where
  unforced : |(s : ℝ) / N - 1| ≤ 1 / 10
  rows : |(q : ℝ) / N - 6 / 7| ≤ 3 / 28
  active : r ≤ s

theorem Sizes.range (hg : Sizes s q r N) (hn : 16 ≤ N) :
    2 ≤ s + q ∧ (↑(s + q : ℕ) : ℝ) ≤ 3 * N ∧ 0 < q ∧
      (↑(q + r : ℕ) : ℝ) ≤ 3 * N ∧ (q : ℝ) ≤ N ∧ 0 < s := by
  have hp : 0 < N := by linarith
  have hs : 0 < (s : ℝ) :=
    (div_pos_iff_of_pos_right hp).mp (by linarith only [(abs_le.mp hg.unforced).1])
  have hl : (q : ℝ) ≤ N :=
    (div_le_one hp).mp (by linarith only [(abs_le.mp hg.rows).2])
  have hh : (s : ℝ) ≤ 2 * N :=
    (div_le_iff₀ hp).mp (by linarith only [(abs_le.mp hg.unforced).2])
  have hu : 1 / 2 * N ≤ (q : ℝ) :=
    (le_div_iff₀ hp).mp (by linarith only [(abs_le.mp hg.rows).1])
  have hq : 2 ≤ q := by exact_mod_cast (show (2 : ℝ) ≤ q by linarith)
  have hr : (r : ℝ) ≤ s := Nat.cast_le.mpr hg.active
  rw [Nat.cast_add, Nat.cast_add]
  exact ⟨by omega, by linarith, by omega, by linarith, hl, Nat.cast_pos.mp hs⟩

/-- The tilt in the low-energy census is τ = exp(-logTilt). -/
@[expose] def logTilt (k n : ℕ) := 2 * log (prefixRate k n)

/-- Maximum allowed energy of a candidate assignment. -/
@[expose] def energyCap (k n : ℕ) := ⌊(n : ℝ) / (k : ℝ) ^ 60⌋₊

theorem logTilt_eq (hk : Large k) (hn : k ≤ n) :
    exp (-logTilt k n) = 1 / prefixRate k n ^ 2 := by
  rw [logTilt, exp_neg, two_mul, exp_add, exp_log (prefix_pos hk hn), sq, one_div]

theorem Window.size (hw : Window k n T δ) : 16 ≤ expectedUnforced k n :=
  le_trans (by exact_mod_cast large_width hw.large : (16 : ℝ) ≤ k) hw.mean

theorem Window.pos (hw : Window k n T δ) : 0 < expectedUnforced k n :=
  hw.large.kpos.trans_le hw.mean

theorem Window.bounds (hw : Window k n T δ) (hg : Sizes s q r (expectedUnforced k n)) :
    Bounds n k (s + q) (prefixRate k n) (expectedUnforced k n) T (logTilt k n) := by
  have ht : 1 ≤ prefixRate k n := by
    linarith only [hw.large.hl, (prefix_bounds hw.large hw.fits).1]
  exact ⟨hw.large.hk, hw.fits, hw.high, hw.rare, mean_eq hw.large.hk hw.fits,
    (hg.range hw.size).2.1, hw.test, mul_nonneg (by norm_num) (log_nonneg ht)⟩

theorem Window.shape (hw : Window k n T δ) (hd : δ ≤ 1 / 100)
    (hg : Sizes s q r (expectedUnforced k n)) :
    Shape q (q + r) (rho n k (prefixCount k n) (s + q)) (expectedUnforced k n)
      (↑(q + r : ℕ) / expectedUnforced k n) := by
  obtain ⟨hl, hs, hq, hr, _⟩ := hg.range hw.size
  obtain ⟨ha, hb⟩ := abs_le.mp (hw.stable _ hl hs)
  have hp : 0 < expectedUnforced k n * rho n k (prefixCount k n) (s + q) := by
    linarith only [ha, hd]
  exact ⟨hw.pos, pos_of_mul_pos_right hp hw.pos.le, by omega, by omega, hr, rfl,
    by linarith only [ha, hd], by linarith only [hb, hd]⟩

/-- Lemma 8.13, uniformly in x and the unforced set. The estimate in fact
allows any natural energy cap h and closed endpoints for the size windows. -/
theorem conditional_first_moment (ht : log 2 ≤ T) (ε κ : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (x : Assignment n) (U : Finset (Fin n))
      (q r h : ℕ), Sizes U.card q r (expectedUnforced k n) →
        meanPairs k (prefixCount k n) x ε κ (expectedUnforced k n) h U q r ≤
          momentCap n U.card q r h (prefixRate k n)
            (rho n k (prefixCount k n) (U.card + q)) (expectedUnforced k n)
            (↑(q + r : ℕ) / expectedUnforced k n) T (logTilt k n) κ := by
  filter_upwards [eventual_window ht (by norm_num : (0 : ℝ) < 1 / 100)] with k hk
  filter_upwards [hk] with n hw x U q r h hg
  exact conditional_moment (hw.bounds hg) (hw.shape le_rfl hg) x ε κ h

end

end

end Papers.arxiv_2611_05981.Witness
