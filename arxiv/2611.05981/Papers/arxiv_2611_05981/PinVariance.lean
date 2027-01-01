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

public import Papers.arxiv_2611_05981.PinBit

/-!
# Variance on large fibers and negligible exceptional pin mass
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

theorem H_id (p : CoreLaw.Dist A) : H p id = E p (fun x ↦ -log (p.wt x)) := by
  classical
  simp [H, imageLaw, CoreLaw.Dist.pr, sum_filter]

theorem subadditive (p : CoreLaw.Dist (Assignment n)) :
    H p id ≤ ∑ i, H p (bit i) := by
  have h := pinsker _ _ (joint_ac p bit)
  rw [kl_joint] at h
  exact sub_nonneg.mp ((mul_nonneg (by norm_num) (sq_nonneg _)).trans h)

theorem entropy_to_variance (hn : 0 < n) (p : CoreLaw.Dist (Assignment n)) :
    (H p id / (2 * n)) ^ 2 ≤ E (uniformIdx hn) (fun i ↦ marg p i * (1 - marg p i)) := by
  let f := fun i ↦ √(marg p i * (1 - marg p i))
  have h : H p id / (2 * n) ≤ E (uniformIdx hn) f := by
    have hb := (subadditive p).trans (sum_le_sum fun i _ ↦ H_variance p (bit i))
    rw [← mul_sum] at hb
    change H p id ≤ 2 * ∑ i, f i at hb
    rw [E, uniformIdx, ← mul_sum, ← div_eq_inv_mul]
    rw [mul_comm (2 : ℝ), ← div_div, div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  apply le_trans (pow_le_pow_left₀ (div_nonneg (H_nonneg _ _) (by positivity)) h 2)
  apply le_trans (E_sq _ _)
  refine E_mono fun i _ ↦ ?_
  obtain ⟨ha, hb⟩ := marg_mem p i
  exact (sq_sqrt (mul_nonneg ha (sub_nonneg.mpr hb))).le

theorem fiber_entropy {p : CoreLaw.Dist A} {J : A → B} {x : A} (hx : 0 < p.wt x)
    {a b : ℝ} (hp : ∀ y, p.wt y ≤ exp (-a)) (hm : exp (-b) ≤ (imageLaw p J).wt (J x)) :
    a - b ≤ H (pin p J x) id := by
  rw [H_id, ← E_const (pin p J x) (a - b)]
  refine E_mono fun y hy ↦ ?_
  obtain ⟨he, hpos⟩ := pin_support hx hy
  rw [pin_wt J hx, ite_eq_left he, log_div hpos.ne' (image_pos J hx).ne']
  linarith only [(log_le_iff_le_exp hpos).mpr (hp y),
    (le_log_iff_exp_le (image_pos J hx)).mpr hm]

theorem pin_variance (hn : 0 < n) {p : CoreLaw.Dist (Assignment n)} {J : Assignment n → B}
    {x : Assignment n} (hx : 0 < p.wt x) {L : ℝ} (hL : 0 < L)
    (hp : ∀ y, p.wt y ≤ exp (-(n / (2 * L))))
    (hm : exp (-(n / (4 * L))) ≤ (imageLaw p J).wt (J x)) :
    1 / (64 * L ^ 2) ≤ E (uniformIdx hn) (fun i ↦
      marg (pin p J x) i * (1 - marg (pin p J x) i)) := by
  apply le_trans _ (entropy_to_variance hn _)
  rw [show 1 / (64 * L ^ 2) = ((n / (2 * L) - n / (4 * L)) / (2 * (n : ℝ))) ^ 2 by
    field_simp
    ring]
  exact pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))) (by positivity))
    (div_le_div_of_nonneg_right (fiber_entropy hx hp hm) (by positivity)) 2

open scoped Classical in
theorem rare_fibers (p : CoreLaw.Dist A) (J : A → B) {c : ℝ} (hc : 0 ≤ c) :
    p.pr (fun x ↦ (imageLaw p J).wt (J x) < c) ≤ Fintype.card B * c := by
  rw [p.partition _ J, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun b _ ↦ ?_
  by_cases h : (imageLaw p J).wt b < c
  · exact (p.mono (fun _ ha ↦ ha.2)).trans h.le
  · refine le_trans (le_of_eq (p.zero ?_)) hc
    intro x hx
    exact h (hx.2 ▸ hx.1)

end

end

end Papers.arxiv_2611_05981.Pinning
