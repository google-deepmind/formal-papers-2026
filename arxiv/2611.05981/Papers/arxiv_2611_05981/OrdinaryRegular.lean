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

public import Papers.arxiv_2611_05981.OrdinaryOmit

/-!
# Signed input laws for the Hellinger comparison
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {d : ℕ} {A : Type} [Fintype A] {μ : CoreLaw.Dist A} {p q : A → ℝ} {a v : ℝ}

/-- Moment assumptions after applying independent fair literal signs to the child pairs. -/
structure Regular (μ : CoreLaw.Dist A) (p q : A → ℝ) (a : ℝ) : Prop where
  left : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1
  right : ∀ x, q x ∈ Set.Ioo (0 : ℝ) 1
  envelope : E μ (fun x ↦ G (q x)) ≤ 4
  mean_left : E μ p = 1 / 2
  mean_right : E μ q = 1 / 2
  lower : 1 / 3 ≤ a
  upper : a ≤ 1 / 2
  second_left : E μ (fun x ↦ p x ^ 2) ≤ a
  second_right : E μ (fun x ↦ q x ^ 2) ≤ 1 / 3

theorem regular_flip (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ x, q x ∈ Set.Ioo (0 : ℝ) 1)
    (hG : E μ (fun x ↦ G (q x)) ≤ 4) (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6))
    (hV : v ≤ E μ (fun x ↦ p x * (1 - p x))) :
    Regular (pair μ fair) (flip p) (flip q) (1 / 2 - v) := by
  refine ⟨fun _ ↦ signed_mem (hp _) _, fun _ ↦ signed_open (hq _) _, ?_, flip_first _ _,
    flip_first _ _, by linarith [hv.2], sub_le_self _ hv.1, ?_, ref_second hq hG⟩
  · simpa only [flip, G_signed, E_pair, E_const] using hG
  rw [flip_second]
  exact sub_le_sub_left hV _

theorem Regular.unit (h : Regular μ p q a) (x : A) : q x ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (h.right x)

theorem Regular.inv_sq (h : Regular μ p q a) (hd : 0 < d) :
    E (iid μ d) (fun x ↦ invFactor q x * risk q x ^ 2) ≤ 12 * (1 / 3) ^ d := by
  let j : Fin d := ⟨0, hd⟩
  have hj (x : A) : q x ^ 2 ≤ 1 := pow_le_one₀ (h.unit x).1 (h.unit x).2
  have he := omit_bound h.right h.envelope (fun _ x ↦ q x ^ 2)
    (fun _ _ ↦ sq_nonneg _) j hj
  simp only [prod_pow, prod_const, card_erase_of_mem (mem_univ j), card_univ,
    Fintype.card_fin] at he
  apply he.trans
  have hb := pow_le_pow_left₀ (E_nonneg (p := μ) (f := fun x ↦ q x ^ 2)
    fun _ _ ↦ sq_nonneg _) h.second_right (d - 1)
  conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  linarith only [hb]

theorem Regular.mixed (h : Regular μ p q a) (i j : Fin d) :
    E μ (fun x ↦ hybrid (fun _ ↦ p x) (fun _ ↦ q x) i.val j ^ 2) ≤ a := by
  by_cases he : j.val < i.val
  · simpa [hybrid, he] using h.second_left
  simpa [hybrid, he] using h.second_right.trans h.lower

end

end

end Papers.arxiv_2611_05981.Ordinary
