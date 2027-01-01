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

public import Papers.arxiv_2611_05981.PinTV

/-!
# Posterior identities on all fibers
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem image_pr (p : CoreLaw.Dist A) (J : A → B) (P : B → Prop) :
    (imageLaw p J).pr P = p.pr (fun x ↦ P (J x)) := by
  simp only [← E_indicator, E_image]

theorem pin_product (p : CoreLaw.Dist A) (J : A → B) (b : B) (P : A → Prop) :
    (imageLaw p J).wt b * (pinAt p J b).pr P = p.pr (fun x ↦ J x = b ∧ P x) := by
  classical
  by_cases h : 0 < (imageLaw p J).wt b
  · rw [pinAt, dite_eq_left h]
    simp only [CoreLaw.Dist.pr, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hj : J x = b <;> by_cases hp : P x <;> simp [hj, hp, mul_div_cancel₀ _ h.ne']
  rw [le_antisymm (le_of_not_gt h) ((imageLaw p J).pos _), zero_mul]
  exact le_antisymm (p.nonneg _) ((p.mono fun _ hx ↦ hx.1).trans (le_of_not_gt h))

theorem pin_joint (p : CoreLaw.Dist A) (J : A → B) (I : A → Bool) (b : B) (c : Bool) :
    (imageLaw p J).wt b * TreeUpdate.signed (prob (pinAt p J b) I) c =
      p.pr (fun x ↦ J x = b ∧ I x = c) := by
  rw [← image_bit, ← pin_product]
  rfl

theorem pin_mean (p : CoreLaw.Dist A) (J : A → B) (f : CoreLaw.Dist A → ℝ) :
    E (imageLaw p J) (fun b ↦ f (pinAt p J b)) = E p (fun x ↦ f (pin p J x)) :=
  E_image _ _ _

theorem pin_comp (p : CoreLaw.Dist A) (J : A → B) (K : B → C) (c : C)
    (h : 0 < (imageLaw p (K ∘ J)).wt c) (P : B → Prop) :
    (pinAt (imageLaw p J) K c).pr P =
      (pinAt p (K ∘ J) c).pr (fun x ↦ P (J x)) := by
  apply mul_left_cancel₀ h.ne'
  rw [pin_product]
  have he : (imageLaw p (K ∘ J)).wt c = (imageLaw (imageLaw p J) K).wt c :=
    (image_pr p J (fun b ↦ K b = c)).symm
  rw [he, pin_product, image_pr]
  rfl

end

end

end Papers.arxiv_2611_05981.Pinning
