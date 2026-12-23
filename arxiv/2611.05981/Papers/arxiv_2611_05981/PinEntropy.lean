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

public import Papers.arxiv_2611_05981.PinCondition
public import Papers.arxiv_2611_05981.PinDistance

/-!
# Entropy of joint observations and the conditional chain rule
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- The entropy of observation `J` in nats. -/
@[expose] def H (p : CoreLaw.Dist A) (J : A → B) : ℝ :=
  E p fun x ↦ -log ((imageLaw p J).wt (J x))

theorem H_nonneg (p : CoreLaw.Dist A) (J : A → B) : 0 ≤ H p J :=
  E_nonneg fun x hx ↦ neg_nonneg.mpr
    (log_nonpos (image_pos J hx).le (p.le_one (fun y ↦ J y = J x)))

theorem H_congr (p : CoreLaw.Dist A) {J : A → B} {I : A → C}
    (he : ∀ x y, J y = J x ↔ I y = I x) : H p J = H p I := by
  refine E_congr fun x _ ↦ ?_
  change -log (p.pr _) = -log (p.pr _)
  rw [p.congr (he x)]

theorem H_chain (p : CoreLaw.Dist A) (J : A → B) (I : A → C) :
    E p (fun x ↦ H (pin p J x) I) = H p (fun y ↦ (J y, I y)) - H p J := by
  let f := fun y ↦ -log ((imageLaw (pin p J y) I).wt (I y))
  calc
    _ = E p f := by
      rw [← unpin p J f]
      refine E_congr fun x hx ↦ E_congr fun y hy ↦ ?_
      unfold f
      rw [pin_eq p (pin_support hx hy).1]
    _ = _ := by
      rw [H, H, ← E_sub]
      refine E_congr fun x hx ↦ ?_
      unfold f
      rw [conditional_wt J I hx, log_div (image_pos (fun y ↦ (J y, I y)) hx).ne'
        (image_pos J hx).ne']
      ring

theorem H_bit (p : CoreLaw.Dist A) (J : A → Bool) : H p J ≤ log 2 := by
  let q : CoreLaw.Dist Bool := ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by norm_num⟩
  have h : 0 ≤ kl (imageLaw p J) q := by
    refine le_trans (mul_nonneg (by norm_num) (sq_nonneg _)) (pinsker _ _ ?_)
    intro x
    norm_num [q]
  rw [kl, E_image] at h
  have he : E p (fun x ↦ log ((imageLaw p J).wt (J x)) - log (q.wt (J x))) =
      log 2 - H p J := by
    rw [H, ← E_const p (log 2), ← E_sub]
    refine E_congr fun x _ ↦ ?_
    simp only [q, one_div, log_inv]
    ring
  exact sub_nonneg.mp (he ▸ h)

variable {l : ℕ}

/-- Product of the separate observation laws, including repeated observations. -/
@[expose] def independent (p : CoreLaw.Dist A) (I : Fin l → A → B) :=
  draw fun i ↦ imageLaw p (I i)

/-- Joint observation, in the given order. -/
@[expose] def jointLaw (p : CoreLaw.Dist A) (I : Fin l → A → B) :=
  imageLaw p (fun x i ↦ I i x)

theorem joint_ac (p : CoreLaw.Dist A) (I : Fin l → A → B) (b : Fin l → B)
    (hb : (independent p I).wt b = 0) : (jointLaw p I).wt b = 0 := by
  by_contra h
  have ht := ((jointLaw p I).pos b).lt_of_ne' h
  have hf : 0 < ∏ i, (imageLaw p (I i)).wt (b i) := by
    refine prod_pos fun i _ ↦ ht.trans_le (p.mono fun x he ↦ ?_)
    exact congrFun he i
  exact hf.ne' hb

theorem kl_joint (p : CoreLaw.Dist A) (I : Fin l → A → B) :
    kl (jointLaw p I) (independent p I) =
      (∑ i, H p (I i)) - H p (fun x i ↦ I i x) := by
  unfold kl jointLaw H
  rw [E_image, ← E_sum p univ (fun i x ↦ -log ((imageLaw p (I i)).wt (I i x))), ← E_sub]
  refine E_congr fun x hx ↦ ?_
  simp only [independent, draw, log_prod (fun i _ ↦ (image_pos (I i) hx).ne'),
    sum_neg_distrib]
  ring

end

end

end Papers.arxiv_2611_05981.Pinning
