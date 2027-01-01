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

public import Papers.arxiv_2611_05981.SoftFieldGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Stopping at the target potential and thinning at depth one
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

/-- Sufficient conditions on the window, rate, gap and number of doubling
steps for the quantitative argument of Theorem 4.8(iii). -/
structure Ready (P : Params) (δ b : ℝ) (n : ℕ) : Prop where
  width : 2 ≤ P.T
  pos : 0 < δ
  small : δ ≤ 1
  gap : P.gamma ≤ gammaStar - δ
  rate : exp P.T * P.T ≤ P.rate
  window : stabilityConstant ≤ P.T * δ ^ 10
  target : 12 ≤ b
  sibling : 2 * exp P.T * b ^ 2 ≤ P.rate
  steps : b ≤ 12 * 2 ^ n

/-- The depth-one input has been thinned to exactly b. All previous
inputs have smaller potential. Total depth is r+1. -/
structure Tuned (P : Params) (b : ℝ) (r : ℕ) (θ : ℝ) : Prop where
  pos : 0 < r
  coin : θ ∈ Set.Icc (0 : ℝ) 1
  before : ∀ s < r, (P.path s).h < b
  hit : ((P.path r).scale θ).h = b

variable {P : Params} {b δ θ : ℝ} {n r : ℕ}

theorem Ready.gamma_le (h : Ready P δ b n) : P.gamma ≤ 1 := by
  linarith only [h.gap, h.pos, gammaStar_lt_one]

theorem Ready.positive (h : Ready P δ b n) : 0 < b := by linarith only [h.target]

theorem Ready.cross (h : Ready P δ b n) (hr : 12 ≤ (P.path r).h) :
    ∃ s ≤ r + n, b ≤ (P.path s).h := by
  by_contra! hn
  have hh (i : ℕ) (hi : i ≤ n) : 12 * 2 ^ i ≤ (P.path (r + i)).h := by
    induction i with
    | zero => simpa using hr
    | succ i ih =>
      have hl := ih (by omega)
      have hx : 12 ≤ (P.path (r + i)).h :=
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))).trans hl
      have hstep := (P.valid (r + i)).doubling h.width h.gamma_le h.sibling hx
        (hn _ (by omega)).le
      rw [← Nat.add_assoc, Params.path, pow_succ]
      linarith only [hl, hstep]
  exact (hn (r + n) le_rfl).not_ge (h.steps.trans (hh n le_rfl))

theorem Ready.tune (h : Ready P δ b n) :
    ∃ (r : ℕ) (θ : ℝ), Tuned P b r θ ∧ (r : ℝ) ≤ (depthConstant + 1) / δ + n := by
  have hp : 0 < P.T := by linarith only [h.width]
  obtain ⟨a, ha, ht⟩ := P.reach_twelve hp h.pos h.small h.gap h.rate h.window
  obtain ⟨s, hs, hb⟩ := h.cross ht
  have hex : ∃ i, b ≤ (P.path i).h := ⟨s, hb⟩
  let r := Nat.find hex
  have he : b ≤ (P.path r).h := Nat.find_spec hex
  have hh := h.positive.trans_le he
  have hr : 0 < r := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Params.path] at hh
    simp [Law.h, frozen] at hh
  refine ⟨r, b / (P.path r).h, ⟨hr, ⟨(div_pos h.positive hh).le, (div_le_one hh).mpr he⟩,
    fun i hi ↦ lt_of_not_ge (Nat.find_min hex hi), ?_⟩, ?_⟩
  · rw [Law.scale_h, div_mul_cancel₀ _ hh.ne']
  · have hu : r ≤ a + n := (Nat.find_min' hex hb).trans hs
    exact (Nat.cast_le (α := ℝ) |>.mpr hu).trans (by rw [Nat.cast_add]; gcongr)

theorem Ready.root_lower (h : Ready P δ b n) (ht : Tuned P b r θ) :
    exp (b - 2) / (10 * (1 + b)) ≤ (P.step ((P.path r).scale θ)).total := by
  have hu := ((P.valid r).scale ht.coin).mass_lower h.width h.gamma_le h.sibling ht.hit.le
  rwa [ht.hit] at hu

end

end

end Papers.arxiv_2611_05981.SoftField
