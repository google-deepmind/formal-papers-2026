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
# Observation errors controlled by total variation
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

variable {A B : Type} [Fintype A] [Fintype B]

theorem abs_E (p : CoreLaw.Dist A) (f : A → ℝ) :
    |E p f| ≤ E p (fun x ↦ |f x|) := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  exact le_of_eq (sum_congr rfl fun x _ ↦ by rw [abs_mul, abs_of_nonneg (p.pos x)])

theorem E_abs_sub (p q : CoreLaw.Dist A) {c : ℝ} (f : A → ℝ)
    (hf : ∀ x, |f x| ≤ c) : |E p f - E q f| ≤ 2 * c * tv p q := by
  rw [E, E, ← sum_sub_distrib, tv, show ∀ z : ℝ, 2 * c * (z / 2) = z * c from by
    intro z; ring, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)

theorem E_unit_sub (p q : CoreLaw.Dist A) (f : A → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    |E p f - E q f| ≤ tv p q := by
  have h := E_abs_sub p q (c := 1 / 2) (fun x ↦ f x - 1 / 2) fun x ↦
    abs_le.mpr ⟨by linarith [(hf x).1], by linarith [(hf x).2]⟩
  rw [E_sub, E_sub, E_const, E_const, sub_sub_sub_cancel_right] at h
  linarith

open scoped Classical in
theorem E_indicator (p : CoreLaw.Dist A) (P : A → Prop) :
    E p (fun x ↦ if P x then 1 else 0) = p.pr P := by
  simp [E, CoreLaw.Dist.pr, sum_filter]

theorem pr_sub (p q : CoreLaw.Dist A) (P : A → Prop) : |p.pr P - q.pr P| ≤ tv p q := by
  classical
  rw [← E_indicator, ← E_indicator]
  exact E_unit_sub _ _ _ fun x ↦ by split <;> simp

theorem tv_triangle (p q r : CoreLaw.Dist A) : tv p r ≤ tv p q + tv q r := by
  rw [tv, tv, tv, ← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ ↦ abs_sub_le _ _ _) (by norm_num)

theorem tv_bern {p q : CoreLaw.Dist Bool} : tv p q = |p.wt true - q.wt true| := by
  have hp := p.total
  have hq := q.total
  rw [Fintype.sum_bool] at hp hq
  rw [tv, Fintype.sum_bool, show p.wt false - q.wt false = q.wt true - p.wt true by
    linarith, abs_sub_comm (q.wt true)]
  ring

theorem tv_average (p : CoreLaw.Dist A) (q r : CoreLaw.Dist B) (f : A → CoreLaw.Dist B)
    (h : ∀ b, E p (fun a ↦ (f a).wt b) = q.wt b) :
    tv q r ≤ E p (fun a ↦ tv (f a) r) := by
  unfold tv
  simp only [div_eq_inv_mul, E_mul]
  rw [E_sum p univ (fun b a ↦ |(f a).wt b - r.wt b|)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ ↦ ?_) (by norm_num)
  have ht := abs_E p (fun a ↦ (f a).wt b - r.wt b)
  rwa [E_sub, h, E_const] at ht

theorem unpin_image (p : CoreLaw.Dist A) {C : Type} [Fintype C] (J : A → C)
    (I : A → B) (b : B) :
    E p (fun x ↦ (imageLaw (pin p J x) I).wt b) = (imageLaw p I).wt b := by
  classical
  change E p (fun x ↦ (pin p J x).pr _) = p.pr _
  simp only [← E_indicator, unpin]

end

end

end Papers.arxiv_2611_05981.Pinning
