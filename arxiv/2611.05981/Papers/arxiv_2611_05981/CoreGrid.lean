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

public import Papers.arxiv_2611_05981.CoreEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Two finite unions and exponential absorption
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter
open scoped Topology

variable {n k : ℕ} {A : Type} [Fintype A]

theorem grid (p : Dist A) {P : A → Prop} (F : Finset (Fin n) → ℕ → A → Prop)
    (h : ∀ x, P x → ∃ S, ∃ s ≤ n, F S s x) {c : ℝ}
    (hb : ∀ S s, (n.choose S.card : ℝ) * p.pr (F S s) ≤ c) :
    p.pr P ≤ (n + 1 : ℝ) ^ 2 * c := by
  let q := fun a x ↦ ∃ S ∈ powersetCard a (univ : Finset (Fin n)), ∃ s ≤ n, F S s x
  refine (p.cover (range (n + 1)) q ?_).trans ?_
  · intro x hx
    obtain ⟨S, s, hs, he⟩ := h x hx
    have hh := (card_le_univ S).trans_eq (Fintype.card_fin _)
    exact ⟨S.card, mem_range.mpr (by omega), S, mem_powersetCard.mpr
      ⟨subset_univ _, rfl⟩, s, hs, he⟩
  have ht (a : ℕ) (ha : a ∈ range (n + 1)) : p.pr (q a) ≤ (n + 1 : ℝ) * c := by
    have hp : (0 : ℝ) < n.choose a :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp ha)))
    refine (p.cover (powersetCard a univ) (fun S x ↦ ∃ s ≤ n, F S s x)
      (fun _ hh ↦ hh)).trans ?_
    refine (sum_le_sum (g := fun _ ↦ (n + 1 : ℝ) * (c / n.choose a)) ?_).trans ?_
    · intro S hs
      have hg := (mem_powersetCard.mp hs).2
      refine (p.cover (range (n + 1)) (F S) ?_).trans ?_
      · rintro x ⟨s, ht, he⟩
        exact ⟨s, mem_range.mpr (Nat.lt_succ_of_le ht), he⟩
      refine (sum_le_sum (g := fun _ ↦ c / n.choose a) fun s _ ↦ ?_).trans_eq ?_
      · rw [le_div_iff₀ hp, mul_comm, ← hg]
        exact hb S s
      · simp
    · rw [sum_const, nsmul_eq_mul, card_powersetCard, card_fin, mul_left_comm,
        mul_div_cancel₀ _ hp.ne']
  refine (sum_le_sum ht).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, sq, mul_assoc]

/-- Replace a polynomial prefactor by an arbitrarily small loss of exponent
for a fixed width. -/
theorem absorb (C : ℝ) (hc : 0 ≤ C) (j : ℕ) {b a : ℝ} (ha : b < a) :
    ∀ᶠ n : ℕ in atTop,
      C * ((n : ℝ) + 1) ^ j * exp (-a * n) ≤ exp (-b * n) := by
  have ht : Tendsto (fun n : ℕ ↦ (C * 2 ^ j) * ((n : ℝ) ^ j * exp (-(a - b) * n)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, mul_zero] using
      (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j : ℝ) (a - b)
        (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop).const_mul (C * 2 ^ j))
  filter_upwards [ht.eventually_le_const zero_lt_one, eventually_ge_atTop 1] with n h hn
  have hs : (n : ℝ) + 1 ≤ 2 * n := by
    have hh : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [show -a * n = -(a - b) * n + -b * n by ring, exp_add, ← mul_assoc]
  refine mul_le_of_le_one_left (exp_pos _).le (le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs j) hc) (exp_pos _).le) ?_)
  rw [mul_pow]
  linarith only [h]

/-- Exponential error budget used for each of the core estimates. -/
@[expose] def slack (n k : ℕ) := exp (-(n : ℝ) / (k : ℝ) ^ 30)

theorem grid_absorb (hk : Large k) :
    ∀ᶠ n : ℕ in atTop, (n + 1 : ℝ) ^ 2 * exp (-floorSize n k) ≤ slack n k := by
  have hp := hk.kpos
  have ha : 1 / (k : ℝ) ^ 30 < 1 / (k : ℝ) ^ 24 :=
    one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by linarith only [wide hk]) (by decide))
  filter_upwards [absorb 1 zero_le_one 2 ha] with n h
  rw [one_mul] at h
  unfold slack floorSize
  convert h using 3 <;> ring

end

end

end Papers.arxiv_2611_05981.CoreLaw
