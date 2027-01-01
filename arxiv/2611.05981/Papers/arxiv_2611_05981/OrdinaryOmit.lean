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

public import Papers.arxiv_2611_05981.OrdinaryGap

/-!
# Using one reference child to control the inverse clause factor
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {d : ℕ} {A : Type} {q : A → ℝ}

/-- Probability of violating the child part of one clause. -/
@[expose] def risk (q : A → ℝ) (x : Fin d → A) := ∏ i, q (x i)

/-- Reciprocal of the reference clause factor. -/
@[expose] def invFactor (q : A → ℝ) (x : Fin d → A) := (1 - risk q x)⁻¹

theorem risk_bounds (x : Fin d → A) (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) :
    risk q x ∈ Set.Icc (0 : ℝ) 1 := prod_unit _ (fun _ ↦ hq _) _

theorem risk_lt (hd : 0 < d) (x : Fin d → A) (hq : ∀ a, q a ∈ Set.Ioo (0 : ℝ) 1) :
    risk q x < 1 :=
  (prod_le_at _ (fun i ↦ Set.Ioo_subset_Icc_self (hq (x i))) ⟨0, hd⟩).trans_lt (hq _).2

theorem invFactor_le (x : Fin d → A) (hq : ∀ a, q a ∈ Set.Ioo (0 : ℝ) 1) (j : Fin d) :
    invFactor q x ≤ G (q (x j)) := by
  rw [invFactor, G, ← one_div, ← one_div]
  refine one_div_le_one_div_of_le ?_ ?_
  · exact lt_min (hq _).1 (sub_pos.mpr (hq _).2)
  exact min_le_of_right_le (sub_le_sub_left
    (prod_le_at _ (fun i ↦ Set.Ioo_subset_Icc_self (hq (x i))) j) _)

variable [Fintype A] {μ : CoreLaw.Dist A}

theorem prod_expectation (μ : CoreLaw.Dist A) (f : Fin d → A → ℝ)
    (g : A → ℝ) (j : Fin d) :
    E (iid μ d) (fun x ↦ g (x j) * ∏ i ∈ univ.erase j, f i (x i)) =
      E μ g * ∏ i ∈ univ.erase j, E μ (f i) := by
  let t := fun i : Fin d ↦ if i = j then g else f i
  have he (x : Fin d → A) : ∏ i, t i (x i) = g (x j) * ∏ i ∈ univ.erase j, f i (x i) := by
    rw [← mul_prod_erase _ _ (mem_univ j), show t j = g by simp [t]]
    congr 1
    exact prod_congr rfl fun i hi ↦ by simp [t, ne_of_mem_erase hi]
  simp only [← he, iid, E_draw_product]
  rw [← mul_prod_erase _ (fun i ↦ E μ (t i)) (mem_univ j), show t j = g by simp [t]]
  congr 1
  exact prod_congr rfl fun i hi ↦ by simp [t, ne_of_mem_erase hi]

theorem omit_bound (hq : ∀ a, q a ∈ Set.Ioo (0 : ℝ) 1)
    (hG : E μ (fun a ↦ G (q a)) ≤ 4) (f : Fin d → A → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (j : Fin d) (hj : ∀ a, f j a ≤ 1) :
    E (iid μ d) (fun x ↦ invFactor q x * ∏ i, f i (x i)) ≤
      4 * ∏ i ∈ univ.erase j, E μ (f i) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hG
    (prod_nonneg fun i _ ↦ E_nonneg fun a _ ↦ hf i a))
  rw [← prod_expectation]
  refine E_mono fun x _ ↦ ?_
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ ↦ hf _ _)
  exact (mul_le_of_le_one_right (inv_nonneg.mpr
    (sub_nonneg.mpr (risk_lt (Nat.zero_lt_of_lt j.isLt) x hq).le)) (hj _)).trans
    (invFactor_le x hq j)

end

end

end Papers.arxiv_2611_05981.Ordinary
