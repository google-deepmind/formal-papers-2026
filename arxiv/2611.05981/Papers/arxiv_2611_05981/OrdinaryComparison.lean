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

public import Papers.arxiv_2611_05981.OrdinaryWindow

/-!
# Poisson degree bounds in the Hellinger comparison
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {d : ℕ} {D v L : ℝ}

theorem Window.mean_bound (h : Window d D) (hv : v ≤ 1 / 2) :
    meanCoeff d v D ≤ base d (1 / 2 - v) * (2 * D) := by
  have hs := h.rate
  have ha := sub_nonneg.mpr hv
  have hb : 0 ≤ base d (1 / 2 - v) := by unfold base; positivity
  let Z := D * exp (slack d)
  have hz : Z ≤ 2 * D := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h.slack_exp hs
  have hz' : 0 ≤ Z := mul_nonneg hs (exp_pos _).le
  have hi : (Z + Z ^ 2) * exp (D * (exp (slack d) - 1)) ≤ 8 * D * (1 + D) := by
    apply le_trans (mul_le_mul_of_nonneg_left h.tilt (by positivity))
    linarith only [hz, hs, pow_le_pow_left₀ hz' hz 2]
  apply mul_le_mul_of_nonneg_left _ hb
  have hh := mul_le_mul_of_nonneg_left hi (show 0 ≤ (24 : ℝ) * (1 / 3) ^ d by positivity)
  unfold Z at hh
  linarith only [hh, mul_le_mul_of_nonneg_left h.tail hs, hs]

theorem Window.decay (h : Window d D) (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6))
    (he : D = 2 ^ (d + 1) * L) :
    meanCoeff d v D ≤ 128 * d ^ 2 * L * exp (-2 * (d - 1) * v) := by
  have hv' : 0 ≤ 1 / 2 - v := by linarith [hv.2]
  have ha : 1 / 2 - v ≤ (1 / 2) * exp (-2 * v) := by linarith only [add_one_le_exp (-2 * v)]
  have hb := pow_le_pow_left₀ hv' ha (d - 2)
  rw [mul_pow, half_power h.width, ← exp_nat_mul, Nat.cast_sub h.width, Nat.cast_ofNat,
    show ((d : ℝ) - 2) * (-2 * v) = -2 * (d - 1) * v + 2 * v by ring, exp_add] at hb
  have hc : exp (2 * v) ≤ 2 := by
    apply le_trans (exp_bound_div_one_sub_of_interval (by linarith [hv.1]) (by linarith [hv.2]))
    exact (div_le_iff₀ (by linarith [hv.2])).mpr (by linarith [hv.2])
  apply le_trans (h.mean_bound (by linarith [hv.2]))
  have hm := hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (exp_pos _).le) (by positivity))
  unfold base
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ (4 : ℝ) * d ^ 2 by positivity))
    (mul_nonneg (by norm_num) h.rate))
  rw [he, pow_succ, div_pow, one_pow]
  exact le_of_eq (by field_simp; ring)

variable {A : Type} [Fintype A] {μ : CoreLaw.Dist A} {q : A → ℝ}

/-- Mean inverse bias after an ordinary Poisson update, in the finite-input formulation. -/
theorem Window.envelope (h : Window d D) (hq : ∀ a, q a ∈ Set.Ioo (0 : ℝ) 1)
    (hG : E μ (fun a ↦ G (q a)) ≤ 4) :
    (∑' N, pois D N * E (iid (row μ d) N) (fun x ↦
      G (posterior (array q x) (labels x)))) ≤ 7 / 2 := by
  let f := fun N ↦ pois D N * E (iid (row μ d) N) (fun x ↦ G (posterior (array q x) (labels x)))
  let z := 1 + 6 * (1 / 3 : ℝ) ^ d
  have h₁ : 0 < d := by have := h.width; omega
  have hs := (pois_total D).add ((pois_power D z).mul_left 2)
  have hf (N : ℕ) : f N ≤ pois D N + 2 * (pois D N * z ^ N) := by
    apply le_trans (mul_le_mul_of_nonneg_left (envelope_degree h₁ hq hG N)
      (pois_nonneg h.rate N))
    unfold z
    exact le_of_eq (by ring)
  have hn (N : ℕ) : 0 ≤ f N := mul_nonneg (pois_nonneg h.rate N)
    (E_nonneg fun x _ ↦ (G_pos (posterior_mem h₁ _ _ (fun _ _ ↦ hq _))).le)
  exact (hasSum_le hf (Summable.of_nonneg_of_le hn hf hs.summable).hasSum hs).trans h.odds

end

end

end Papers.arxiv_2611_05981.Ordinary
