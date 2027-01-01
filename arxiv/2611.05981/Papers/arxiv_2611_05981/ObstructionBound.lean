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

public import Papers.arxiv_2611_05981.ObstructionLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 3.5 on obstructed forcing trees
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

open Filter

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}

/-- The event in Lemma 3.5 on the indexed draw, with the solution condition imposed by mass. -/
@[expose] def event (t : ℕ) (v : Fin n) (d : FormulaDraw n k m) (x : Assignment n) :=
  bad k t v (drawFormula d) x

theorem empty_mass (hkn : k ≤ n) (ht : 0 < t) (v : Fin n) :
    cutMass hkn (event (m := 0) t v) = 0 := by
  have he (d : FormulaDraw n k 0) (x : Assignment n) : ¬event t v d x := by
    rintro ⟨T, _, _, h⟩
    have hf := card_le_univ (forcing (drawFormula d) x T.vars)
    rw [Fintype.card_fin] at hf
    exact ht.not_ge (h.trans hf)
  simp [cutMass, mass, term, he]

/-- A slightly larger range of both densities and t than needed for Lemma 3.5. -/
theorem obstructed_trees :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m t : ℕ) (v : Fin n),
      (m : ℝ) / n ≤ repairDensity k → 2 * tilt k * log k ≤ t →
      (t : ℝ) + 1 ≤ n / (16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊)) →
      cutMass hkn (event (m := m) t v) ≤ 2 / sqrt k ^ t + exp (-loss n k) := by
  filter_upwards [eventual_scale, eventual_exceptional] with k h he
  filter_upwards [he] with n he'
  intro hkn m t v hm ht hs
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have ha := zero_lt_one.trans_le h.tilt_bounds.1
    have hl := h.lpos
    have hp : 0 < t := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) ht)
    rw [empty_mass hkn hp]
    positivity
  have hg := (cutMass_le hkn _).trans (good_mass h hkn hm ht hs v)
  refine le_trans (cutMass_add hkn ?_) (add_le_add hg (he' hkn m hpos hm))
  intro d x hb
  exact or_iff_not_imp_right.mpr fun hn ↦ ⟨not_not.mp hn, hb⟩

theorem log_size {D : ℝ} (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, log n + 1 ≤ (n : ℝ) / D := by
  have hf := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [hf.eventually_le_const (show (0 : ℝ) < 1 / (2 * D) by positivity),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * D), eventually_gt_atTop 0]
    with n hh he hn
  change log n / n ≤ 1 / (2 * D) at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hh
  rw [le_div_iff₀ hd]
  linarith only [hh, he]

/-- Lemma 3.5. The expectation is the filtered sum of fractions in `cutMass_eq`. -/
theorem obstructed_forcing_trees :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (α : ℝ) (t : ℕ) (v : Fin n),
      0 ≤ α → α ≤ (2 ^ k - 1) / (k : ℝ) * ForcingDrift.mean k →
      2 * exp 1 * sqrt k * log k ≤ t → (t : ℝ) ≤ log n →
      cutMass hkn (event (m := ⌊α * n⌋₊) t v) ≤
        2 * (k : ℝ) ^ (-(t : ℝ) / 2) + exp (-(n : ℝ) / (k : ℝ) ^ (9 * ⌈log k ^ 6⌉₊)) := by
  filter_upwards [eventual_scale, obstructed_trees] with k hk h
  have hp := hk.kpos
  filter_upwards [h, eventually_gt_atTop 0,
    log_size (show 0 < 16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊) by positivity)] with n h' hn hs
  intro hkn α t v ha hd ht ht'
  have hm : (⌊α * n⌋₊ : ℝ) / n ≤ repairDensity k := by
    rw [LocalRepair.repairDensity_eq hk.hk]
    refine le_trans ((div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))) ?_
    exact hd.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hp.le) hk.mean_pos.le)
  rw [show -(t : ℝ) / 2 = -(1 / 2 * t) by ring, rpow_neg hp.le, rpow_mul_natCast hp.le,
    ← sqrt_eq_rpow, ← div_eq_mul_inv, neg_div]
  exact h' hkn _ t v hm (by simpa only [tilt, mul_assoc] using ht)
    ((add_le_add_left ht' _).trans hs)

end

end

end Papers.arxiv_2611_05981.Obstruction
