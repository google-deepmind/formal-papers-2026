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

public import Papers.arxiv_2611_05981.EscapeIsolatedMass
public import Papers.arxiv_2611_05981.EscapeWitnessKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Escape without a planted tree estimate in a lower density range

A root untouched by clauses with one or two true literals can always be
flipped. Counting these roots gives the full escape exponent at densities
up to `2^k log(k) / (2 k³)`. The estimate is uniform in the starting
assignment and does not require independence of the different root scores.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Filter Finset Connectivity Augmentation ConnectEvents

variable {n k m : ℕ}

/-- Sum of active clause incidences over roots, for a single uniform draw. -/
theorem touch_sum (hkn : k ≤ n) (z : Assignment n) :
    (∑ i, touch hkn z i) ≤ (k : ℝ) ^ 3 / 2 ^ k := by
  have he (c : RandomClause n k) :
      (∑ i, if active z c ∧ i ∈ (drawClause c).vars then clauseWeight hkn c else 0) =
        (if active z c then (1 : ℝ) else 0) * (k / (Fintype.card (RandomClause n k) : ℝ)) := by
    have hc : clauseWeight hkn c = (Fintype.card (RandomClause n k) : ℝ)⁻¹ := by
      simpa [drawMass, Fintype.card_fun] using prod_clauseWeight hkn (fun _ : Fin 1 ↦ c)
    have hw : (drawClause c).vars.card = k := (mem_powersetCard.mp c.1.property).2
    by_cases ha : active z c
    · simp [ha, hw, hc, div_eq_mul_inv]
    · simp [ha]
  unfold touch
  rw [sum_comm]
  simp only [he, ← sum_mul]
  refine (mul_le_mul_of_nonneg_right (active_count k z) (by positivity :
    0 ≤ k / (Fintype.card (RandomClause n k) : ℝ))).trans_eq ?_
  have hc : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  rw [card_randomClause, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- Tangent-line lower bound on the mean isolated count when the expected
number of incident active clauses per root is at most `a`. -/
theorem isolated_lower (hkn : k ≤ n) (z : Assignment n) {a : ℝ}
    (hm : (m : ℝ) * ((k : ℝ) ^ 3 / 2 ^ k) ≤ a * n) :
    Real.exp (-a) * n ≤ poissonMass (clauseWeight hkn) (total isolated z) m := by
  rw [isolated_mass]
  have hs := (mul_le_mul_of_nonneg_left (touch_sum hkn z) (Nat.cast_nonneg m)).trans hm
  have ht (i : Fin n) :
      Real.exp (-a) * ((a + 1) - m * touch hkn z i) ≤ Real.exp (-(m : ℝ) * touch hkn z i) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - m * touch hkn z i))
      (Real.exp_pos (-a)).le
    rw [← Real.exp_add, show -a + (a - m * touch hkn z i) = -(m : ℝ) * touch hkn z i by ring,
      show a - m * touch hkn z i + 1 = a + 1 - m * touch hkn z i by ring] at h
    exact h
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ ↦ ht i))
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by linarith only [hs]) (Real.exp_pos _).le

private theorem eventual_score_scale :
    ∀ᶠ k : ℕ in atTop, 4 * treeTolerance k ≤ Real.exp (-(Real.log k / 2)) := by
  have h := (isLittleO_log_rpow_rpow_atTop (10 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    |>.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop 2,
    (h.comp tendsto_natCast_atTop_atTop).eventually_le_const (by norm_num : (0 : ℝ) < 16)]
      with k hk hs
  have hp : (0 : ℝ) < k := by positivity
  have ht : Real.log k ^ 10 ≤ 16 * Real.exp (Real.log k / 2) := by
    change Real.log k ^ (10 : ℝ) / (k : ℝ) ^ (1 / 2 : ℝ) ≤ 16 at hs
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_def_of_pos hp, mul_one_div] at hs
    exact (div_le_iff₀ (by positivity)).mp hs
  rw [treeTolerance, ite_eq_left hk, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have he : Real.exp (-(Real.log k / 2)) * k = Real.exp (Real.log k / 2) := by
    calc
      _ = Real.exp (-(Real.log k / 2)) * Real.exp (Real.log k) := by rw [Real.exp_log hp]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  linarith only [ht, he]

/-- Sufficient density for the radius-one isolated-root construction. -/
@[expose] noncomputable def isolatedDensity (k : ℕ) : ℝ :=
  if 2 ≤ k then 2 ^ k * Real.log k / (2 * (k : ℝ) ^ 3) else 0

private theorem isolated_size (hk : 2 ≤ k) (hkn : k ≤ n)
    (hm : (m : ℝ) / n ≤ isolatedDensity k) :
    m ≤ 2 ^ k * n ∧ (m : ℝ) * ((k : ℝ) ^ 3 / 2 ^ k) ≤ Real.log k / 2 * n := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (k : ℝ) := by positivity
  rw [isolatedDensity, ite_eq_left hk] at hm
  constructor
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h3 : Real.log k ≤ 2 * (k : ℝ) ^ 3 := by
      linarith [Real.log_le_sub_one_of_pos hp, le_self_pow₀ h1 (by decide : 3 ≠ 0)]
    have h : (m : ℝ) / n ≤ 2 ^ k := hm.trans ((div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left h3 (by positivity)))
    exact_mod_cast (div_le_iff₀ hn).mp h
  · field_simp at hm ⊢
    linarith only [hm]

/-- The local hypotheses hold throughout the isolated-root density range. -/
theorem eventual_isolated_flow :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (hkn : k ≤ n) (m D : ℕ), (m : ℝ) / n ≤ isolatedDensity k →
      FlowInput hkn m D := by
  filter_upwards [eventually_ge_atTop 2, eventual_score_scale] with k hk hs
  intro n hkn m D hm
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨K, hu, hd⟩ := isolated_updates (n := n) (k := k) D
  refine ⟨K, 1, isolated, hu, Nat.ceil_pos.mpr (pow_pos (Real.log_pos hk') 6),
    isolated_marked, hd, fun z ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)).trans
    (isolated_lower hkn z (isolated_size hk hkn hm).2)

/-- Lemmas 7.9 and 7.7(ii) in the isolated-root range, with no assumptions on
the existence or the expected flow of local updates. -/
theorem eventual_isolated_escape :
    ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, ∀ᶠ T : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ (hkn : k ≤ n) (m : ℕ), (m : ℝ) / n ≤ isolatedDensity k →
        ∀ t : ℕ, T * n ≤ t → ∀ z, poissonMass (clauseWeight hkn)
          (shortRate t k D (repairScale k) (treeTolerance k) z) m ≤
            Real.exp (-4 * repairScale k ^ 10 * n) ∧
          ∀ s : ℝ, 0 < s → poissonMass (clauseWeight hkn)
            (manyRate t k D (repairScale k) (treeTolerance k) s z) m ≤
              Real.exp (-4 * repairScale k ^ 10 * n) +
                (Real.exp 1 * (repairScale k ^ 5 * n) / s) ^ s := by
  filter_upwards [eventual_isolated_flow, eventual_escape_of_flow, eventually_ge_atTop 4]
    with k hf he hk
  intro D
  filter_upwards [he D] with T hT
  filter_upwards [hT] with n hn
  intro hkn m hm t ht z
  have hm' := (isolated_size (by omega) hkn hm).1
  have h := hn hkn m hm' (hf n hkn m D hm) t ht z
  obtain ⟨hp, hb, _⟩ := repairScale_bounds (k := k) (by omega)
  exact ⟨h, fun _ hs ↦ exceptions_of_escape hk hkn hm' hp hb hs z h⟩

end

end Papers.arxiv_2611_05981.Escape
