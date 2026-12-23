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

public import Papers.arxiv_2611_05981.BitsCollision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Two independent attempts dominate one exact uniform trial
-/

namespace Papers.arxiv_2611_05981.FairBits

public section

noncomputable section

open Finset

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {S : Finset A} {f : A → B}

/-- Input strings that decode into a prescribed event. -/
@[expose] def accepts (f : A → B) (U : Finset B) := univ.filter fun x ↦ f x ∈ U

theorem Balanced.lower (h : Balanced S f) (U : Finset B) :
    freq S * freq U ≤ freq (accepts f U) := by
  have he : freq (S.filter fun x ↦ f x ∈ U) = freq S * freq U := by
    by_cases hb : Fintype.card B = 0
    · have hem := Fintype.card_eq_zero_iff.mp hb
      have : IsEmpty A := Function.isEmpty f
      simp [freq]
    have ht : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    rw [freq, freq, freq, div_mul_div_comm, ← div_div, div_right_comm]
    apply congrArg (· / (Fintype.card A : ℝ))
    exact (eq_div_iff ht).mpr (by exact_mod_cast h.event U)
  rw [← he]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (filter_subset_filter _ (subset_univ _)))) (Nat.cast_nonneg _)

theorem freq_compl [DecidableEq A] [Nonempty A] (T : Finset A) :
    freq Tᶜ = 1 - freq T := by
  rw [eq_sub_iff_add_eq, freq, freq, ← add_div, ← Nat.cast_add, card_compl_add_card,
    div_self (Nat.cast_pos.mpr Fintype.card_pos).ne']

/-- Success if either of the two independent strings is accepted. -/
@[expose] def either (T : Finset A) [DecidableEq A] : Finset (A × A) :=
  (Tᶜ ×ˢ Tᶜ)ᶜ

theorem either_freq [DecidableEq A] [Nonempty A] (T : Finset A) :
    freq (either T) = 1 - (1 - freq T) ^ 2 := by
  rw [either, freq_compl, freq_prod, freq_compl, sq]

private theorem twice {p q δ : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1)
    (h : (1 - δ) * p ≤ q) (hd : 2 * δ ≤ 1 - p) (hd' : 0 ≤ δ) :
    p ≤ 1 - (1 - q) ^ 2 := by
  have he := pow_le_pow_left₀ (sub_nonneg.mpr hq)
    (sub_le_sub_left h (1 : ℝ)) 2
  have ht := pow_le_pow_left₀ (by linarith only [hp, hd] : 0 ≤ 1 - δ)
    (sub_le_self (1 : ℝ) hd') 2
  linarith only [he, mul_le_mul_of_nonneg_right ht (sq_nonneg p),
    mul_le_mul_of_nonneg_right hd hp]

/-- When U is proper there is a gap of at least 1/|B| to certainty.
This pays for any decoding error on a fraction at most 1/(2|B|).
When every ideal tape succeeds, total decoding always succeeds. -/
theorem Balanced.repeat [DecidableEq A] [Nonempty A] (h : Balanced S f)
    (hs : 1 - 1 / (2 * (Fintype.card B : ℝ)) ≤ freq S) (U : Finset B) :
    freq U ≤ freq (either (accepts f U)) := by
  rw [either_freq]
  by_cases hu : U = univ
  · have : Nonempty B := Nonempty.map f inferInstance
    simp [hu, accepts, freq_univ]
  obtain ⟨b, hb⟩ := not_forall.mp (mt eq_univ_of_forall hu)
  have hc : ((U.card : ℝ) + 1) ≤ Fintype.card B := by
    exact_mod_cast card_lt_univ_of_notMem hb
  have hp : 0 < (Fintype.card B : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) U.card]
  refine twice (freq_nonneg _) (freq_le_one _) ((mul_le_mul_of_nonneg_right hs
    (freq_nonneg _)).trans (h.lower U)) ?_ (by positivity)
  rw [freq]
  field_simp
  linarith only [hc]

end

end

end Papers.arxiv_2611_05981.FairBits
