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

public import Papers.arxiv_2611_05981.OrdinaryPower

/-!
# Explicit constants for the signed clause drift
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {d : ℕ} {A : Type} [Fintype A] {μ : CoreLaw.Dist A} {p q : A → ℝ} {a : ℝ}

/-- Uniform bound on the absolute drift for one clause. -/
@[expose] def slack (d : ℕ) := 40 * d * (1 / √6) ^ d

/-- Clause error coefficient as a function of the second-moment bound. -/
@[expose] def base (d : ℕ) (a : ℝ) := 4 * d ^ 2 * a ^ (d - 2)

/-- Coefficient at fixed degree in Lemma 6.5. -/
@[expose] def coeff (d : ℕ) (v : ℝ) (N : ℕ) : ℝ :=
  base d (1 / 2 - v) * (N + 24 * (1 / 3) ^ d * N ^ 2 * exp (N * slack d))

theorem slack_nonneg (d : ℕ) : 0 ≤ slack d := by unfold slack; positivity

theorem coeff_nonneg (d N : ℕ) {v : ℝ} (hv : v ≤ 1 / 2) : 0 ≤ coeff d v N := by
  have ha := sub_nonneg.mpr hv
  unfold coeff base
  positivity

theorem half_power (h₂ : 2 ≤ d) : (1 / 2 : ℝ) ^ (d - 2) = 4 * (1 / 2) ^ d := by
  conv_rhs => rw [← Nat.sub_add_cancel h₂, pow_add]
  ring

theorem Regular.err_small (h : Regular μ p q a) (h₂ : 2 ≤ d) :
    err (iid μ d) (ratio p q) ≤ 32 * d ^ 2 * (1 / 2) ^ d := by
  have ha : 0 ≤ a := le_trans (by norm_num) h.lower
  have he : E μ (fun z ↦ hd (p z) (q z)) ≤ 2 := E_le fun z _ ↦ hd_le (h.left z) (h.unit z)
  refine (h.err_le h₂).trans ?_
  have hm := pow_le_pow_left₀ ha h.upper (d - 2)
  rw [half_power h₂] at hm
  calc
    _ ≤ 4 * d ^ 2 * (4 * (1 / 2) ^ d) * (2 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) he
        (E_nonneg fun _ _ ↦ hd_nonneg _ _) (by positivity)
    _ = _ := by ring

theorem Regular.slack_bound (h : Regular μ p q a) (h₂ : 2 ≤ d) :
    |E (iid μ d) (ratio p q) - 1| ≤ slack d := by
  refine le_of_sq_le_sq ?_ (slack_nonneg d)
  rw [sq_abs]
  apply (h.drift (by omega : 0 < d)).trans
  apply le_trans (mul_le_mul_of_nonneg_left (h.err_small h₂) (by positivity))
  have he : ((1 / √6 : ℝ) ^ d) ^ 2 = (1 / 3) ^ d * (1 / 2) ^ d := by
    rw [← mul_pow, pow_right_comm, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  rw [slack, mul_pow, he]
  linarith only [show (0 : ℝ) ≤ d ^ 2 * (1 / 3 : ℝ) ^ d * (1 / 2 : ℝ) ^ d by positivity]

/-- The root literal either activates this ratio or leaves the weight unchanged. -/
@[expose] def active (b : Bool) (p q : A → ℝ) (x : (Fin d → A) × Bool) :=
  if x.2 = b then ratio p q x.1 else 1

theorem Regular.product_cost (h : Regular μ p q a) (h₂ : 2 ≤ d) (N : ℕ) (b : Bool) :
    err (iid (pair (iid μ d) fair) N) (fun x ↦ ∏ i, active b p q (x i)) ≤
      (N / 2 + 12 * (1 / 3) ^ d * N ^ 2 * exp (N * slack d)) *
        (base d a * E μ (fun z ↦ hd (p z) (q z))) := by
  have hb : E (pair (iid μ d) fair) (active b p q) - 1 ≤ slack d := by
    unfold active
    rw [mean_pair]
    linarith only [(abs_le.mp (h.slack_bound h₂)).2, slack_nonneg d]
  have hr (x : (Fin d → A) × Bool) : 0 ≤ active b p q x :=
    ite_nonneg (ratio_nonneg h.left h.unit _) zero_le_one
  refine (err_product _ hr (slack_nonneg d) hb N).trans ?_
  unfold active
  rw [err_pair, mean_pair]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.err_le h₂)
    (show 0 ≤ (N : ℝ) / 2 + 12 * (1 / 3) ^ d * N ^ 2 * exp (N * slack d) by positivity))
  linarith only [mul_le_mul_of_nonneg_left (h.drift (by omega : 0 < d))
    (show 0 ≤ (N : ℝ) ^ 2 * exp (N * slack d) by positivity)]

end

end

end Papers.arxiv_2611_05981.Ordinary
