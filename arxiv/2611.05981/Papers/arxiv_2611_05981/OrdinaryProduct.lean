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

public import Papers.arxiv_2611_05981.Hellinger

/-!
# Independent products and changes of summation order for tree updates
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A B : Type} [Fintype A] [Fintype B] {l : ℕ}

/-- Independent product of two finite laws. -/
@[expose] def pair (μ : CoreLaw.Dist A) (ν : CoreLaw.Dist B) : CoreLaw.Dist (A × B) where
  wt z := μ.wt z.1 * ν.wt z.2
  pos z := mul_nonneg (μ.pos _) (ν.pos _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, ν.total, mul_one, μ.total]

theorem E_pair (μ : CoreLaw.Dist A) (ν : CoreLaw.Dist B) (f : A × B → ℝ) :
    E (pair μ ν) f = E μ (fun a ↦ E ν fun b ↦ f (a, b)) := by
  simp only [E, pair, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem E_left (μ : CoreLaw.Dist A) (ν : CoreLaw.Dist B) (f : A → ℝ) :
    E (pair μ ν) (fun z ↦ f z.1) = E μ f := by simp only [E_pair, E_const]

theorem E_iid_pair (μ : CoreLaw.Dist A) (ν : CoreLaw.Dist B)
    (f : (Fin l → A × B) → ℝ) :
    E (iid (pair μ ν) l) f =
      E (iid μ l) (fun x ↦ E (iid ν l) fun y ↦ f (fun i ↦ (x i, y i))) := by
  let e : ((Fin l → A) × (Fin l → B)) ≃ (Fin l → A × B) :=
    ⟨fun z i ↦ (z.1 i, z.2 i), fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [E, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [E, iid, CoreLaw.draw, pair, prod_mul_distrib, mul_sum, ← mul_assoc]
  rfl

theorem E_product (μ : CoreLaw.Dist A) (f : A → ℝ) (l : ℕ) :
    E (iid μ l) (fun x ↦ ∏ i, f (x i)) = E μ f ^ l := by
  simpa [iid] using E_draw_product (fun _ : Fin l ↦ μ) (fun _ ↦ f)

theorem E_scale (μ : CoreLaw.Dist A) (f : A → ℝ) (c : ℝ) :
    E μ (fun x ↦ f x * c) = E μ f * c := by
  simp only [mul_comm _ c, E_mul]

theorem E_cs (μ : CoreLaw.Dist A) {f g h : A → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, h x ^ 2 ≤ f x * g x) :
    E μ h ^ 2 ≤ E μ f * E μ g := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun x _ ↦ mul_nonneg (μ.pos x) (hf x)) (fun x _ ↦ mul_nonneg (μ.pos x) (hg x))
    (fun x _ ↦ ?_)
  rw [mul_pow, mul_mul_mul_comm (μ.wt x), ← sq]
  exact mul_le_mul_of_nonneg_left (hh x) (sq_nonneg _)

theorem E_sq_shift (μ : CoreLaw.Dist A) (f : A → ℝ) :
    E μ (fun x ↦ (f x - 1) ^ 2) = E μ (fun x ↦ f x ^ 2) - 2 * E μ f + 1 := by
  simp only [sub_sq, mul_one, one_pow, E_add, E_sub, E_mul, E_const]

end

end

end Papers.arxiv_2611_05981.Ordinary
