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

public import Papers.arxiv_2611_05981.OrdinaryCharge

/-!
# The mean error of a clause likelihood ratio
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {d : ℕ} {A : Type} {p q : A → ℝ} {a : ℝ}

/-- Ratio of two clause satisfaction probabilities. -/
@[expose] def ratio (p q : A → ℝ) (x : Fin d → A) :=
  (1 - risk p x) / (1 - risk q x)

theorem ratio_nonneg (hp : ∀ z, p z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ z, q z ∈ Set.Icc (0 : ℝ) 1) (x : Fin d → A) : 0 ≤ ratio p q x :=
  div_nonneg (sub_nonneg.mpr (risk_bounds x hp).2) (sub_nonneg.mpr (risk_bounds x hq).2)

theorem ratio_gap (hq : ∀ z, q z ∈ Set.Ioo (0 : ℝ) 1) (h : 0 < d) (x : Fin d → A) :
    gap (ratio p q x) 1 = invFactor q x * gap (1 - risk p x) (1 - risk q x) := by
  have hl := sub_pos.mpr (risk_lt h x hq)
  rw [invFactor, ← gap_mul (inv_nonneg.mpr hl.le), inv_mul_cancel₀ hl.ne', ratio, div_eq_inv_mul]

variable [Fintype A] {μ : CoreLaw.Dist A}

/-- Mean squared distance between the square root of a likelihood ratio and one. -/
@[expose] def err (μ : CoreLaw.Dist A) (r : A → ℝ) := E μ fun x ↦ gap (r x) 1

theorem err_nonneg (μ : CoreLaw.Dist A) (r : A → ℝ) : 0 ≤ err μ r :=
  E_nonneg fun _ _ ↦ gap_nonneg _ _

theorem Regular.err_le (h : Regular μ p q a) (h₂ : 2 ≤ d) :
    err (iid μ d) (ratio p q) ≤ 4 * d ^ 2 * a ^ (d - 2) * E μ (fun z ↦ hd (p z) (q z)) := by
  simp only [err, ratio_gap h.right (show 0 < d by omega)]
  exact h.clause h₂

theorem Regular.center (h : Regular μ p q a) (h₁ : 0 < d) :
    E (iid μ d) (ratio p q) - 1 = E (iid μ d)
      (fun x ↦ invFactor q x * risk q x * (risk q x - risk p x)) := by
  have he : E (iid μ d) (fun x ↦ risk q x - risk p x) = 0 := by
    unfold risk
    rw [E_sub, E_product, E_product, h.mean_left, h.mean_right, sub_self]
  rw [← E_const (iid μ d) 1, ← E_sub, ← sub_zero (E _ _), ← he, ← E_sub]
  refine E_congr fun x _ ↦ ?_
  have hn := (sub_pos.mpr (risk_lt h₁ x h.right)).ne'
  unfold ratio invFactor
  field_simp
  ring

theorem Regular.drift (h : Regular μ p q a) (h₁ : 0 < d) :
    (E (iid μ d) (ratio p q) - 1) ^ 2 ≤ 48 * (1 / 3) ^ d * err (iid μ d) (ratio p q) := by
  rw [h.center h₁]
  let g := fun x : Fin d → A ↦ invFactor q x * (risk q x - risk p x) ^ 2
  have hn (x : Fin d → A) : 0 ≤ invFactor q x :=
    inv_nonneg.mpr (sub_nonneg.mpr (risk_lt h₁ x h.right).le)
  have hg : E (iid μ d) g ≤ 4 * err (iid μ d) (ratio p q) := by
    rw [err, ← E_mul]
    refine E_mono fun x _ ↦ ?_
    rw [ratio_gap h.right h₁, mul_left_comm (4 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (hn x)
    rw [show risk q x - risk p x = 1 - risk p x - (1 - risk q x) by ring]
    exact gap_lower ⟨sub_nonneg.mpr (risk_bounds x h.left).2,
      sub_le_self _ (risk_bounds x h.left).1⟩
      ⟨sub_nonneg.mpr (risk_bounds x h.unit).2, sub_le_self _ (risk_bounds x h.unit).1⟩
  apply le_trans (E_cs (iid μ d) (f := fun x ↦ invFactor q x * risk q x ^ 2) (g := g)
    (fun x ↦ mul_nonneg (hn _) (sq_nonneg _)) (fun x ↦ mul_nonneg (hn _) (sq_nonneg _))
    (fun x ↦ by unfold g; exact le_of_eq (by ring)))
  apply (mul_le_mul (h.inv_sq h₁) hg (E_nonneg fun _ _ ↦
    mul_nonneg (hn _) (sq_nonneg _)) (by positivity)).trans_eq
  ring

end

end

end Papers.arxiv_2611_05981.Ordinary
