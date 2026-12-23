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

public import Papers.arxiv_2611_05981.LocalInsertion

/-!
# Bounded Lipschitz tests of two finite probability laws
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {l : ℕ} {f g : Test l} {C D δ : ℝ}

/-- One common bound on the magnitude and the two total variation Lipschitz constants. -/
structure Controls (C : ℝ) (f : Test l) : Prop where
  pos : 0 ≤ C
  bound : ∀ p q, |f p q| ≤ C
  first : ∀ p p' q, |f p q - f p' q| ≤ C * tv p p'
  second : ∀ p q q', |f p q - f p q'| ≤ C * tv q q'

/-- A bounded Lipschitz test. -/
@[expose] def Regular (f : Test l) := ∃ C, Controls C f

theorem Controls.mono (h : Controls C f) (he : C ≤ D) : Controls D f where
  pos := h.pos.trans he
  bound p q := (h.bound p q).trans he
  first p p' q := (h.first p p' q).trans (mul_le_mul_of_nonneg_right he (tv_nonneg _ _))
  second p q q' := (h.second p q q').trans (mul_le_mul_of_nonneg_right he (tv_nonneg _ _))

theorem Regular.const (l : ℕ) (c : ℝ) : Regular (l := l) (fun _ _ ↦ c) := by
  refine ⟨|c|, abs_nonneg c, fun _ _ ↦ le_rfl, ?_, ?_⟩ <;> intros <;>
    rw [sub_self, abs_zero] <;> exact mul_nonneg (abs_nonneg _) (tv_nonneg _ _)

theorem Regular.sub (hf : Regular f) (hg : Regular g) : Regular (fun p q ↦ f p q - g p q) := by
  obtain ⟨C, h⟩ := hf
  obtain ⟨D, k⟩ := hg
  refine ⟨C + D, add_nonneg h.pos k.pos,
    fun _ _ ↦ (abs_sub _ _).trans (add_le_add (h.bound _ _) (k.bound _ _)), ?_, ?_⟩
  · intro p p' q
    rw [sub_sub_sub_comm, add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.first _ _ _) (k.first _ _ _))
  intro p q q'
  rw [sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add (h.second _ _ _) (k.second _ _ _))

theorem product_diff {x x' y y' r : ℝ} (hx : |x| ≤ C) (hy : |y'| ≤ D)
    (h₁ : |x - x'| ≤ C * r) (h₂ : |y - y'| ≤ D * r) :
    |x * y - x' * y'| ≤ 2 * C * D * r := by
  refine (abs_sub_le _ (x * y') _).trans ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hx h₂ (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul h₁ hy (abs_nonneg _) ((abs_nonneg _).trans h₁))).trans_eq (by ring)

theorem Regular.mul (hf : Regular f) (hg : Regular g) : Regular (fun p q ↦ f p q * g p q) := by
  obtain ⟨C, h⟩ := hf
  obtain ⟨D, k⟩ := hg
  have hp := mul_nonneg h.pos k.pos
  refine ⟨2 * C * D, by linarith only [hp], ?_, ?_, ?_⟩
  · intro p q
    rw [abs_mul]
    exact (mul_le_mul (h.bound _ _) (k.bound _ _) (abs_nonneg _) h.pos).trans (by
      linarith only [hp])
  · exact fun _ _ _ ↦ product_diff (h.bound _ _) (k.bound _ _) (h.first _ _ _) (k.first _ _ _)
  exact fun _ _ _ ↦ product_diff (h.bound _ _) (k.bound _ _) (h.second _ _ _) (k.second _ _ _)

theorem clipped_diff {x y : ℝ} (hδ : 0 < δ) :
    |(max x δ)⁻¹ - (max y δ)⁻¹| ≤ |x - y| / δ ^ 2 := by
  have hx := hδ.trans_le (le_max_right x _)
  have hy := hδ.trans_le (le_max_right y _)
  rw [inv_sub_inv hx.ne' hy.ne', abs_div, abs_mul, abs_of_pos hx, abs_of_pos hy,
    abs_sub_comm]
  refine (div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y δ)
    (mul_nonneg hx.le hy.le)).trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_)
  rw [sq]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hδ.le hx.le

theorem Regular.clipped (hf : Regular f) (hδ : 0 < δ) :
    Regular (fun p q ↦ (max (f p q) δ)⁻¹) := by
  obtain ⟨C, h⟩ := hf
  have hx {x y r : ℝ} (hr : 0 ≤ r) (he : |x - y| ≤ C * r) :
      |(max x δ)⁻¹ - (max y δ)⁻¹| ≤ max δ⁻¹ (C / δ ^ 2) * r := by
    refine (clipped_diff hδ).trans ?_
    exact (div_le_div_of_nonneg_right he (sq_nonneg _)).trans
      ((div_mul_eq_mul_div C (δ ^ 2) r).symm.le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hr))
  refine ⟨_, (inv_nonneg.mpr hδ.le).trans (le_max_left _ _), ?_,
    fun _ _ _ ↦ hx (tv_nonneg _ _) (h.first _ _ _),
    fun _ _ _ ↦ hx (tv_nonneg _ _) (h.second _ _ _)⟩
  intro p q
  rw [abs_of_pos (inv_pos.mpr (hδ.trans_le (le_max_right _ _)))]
  exact (inv_anti₀ hδ (le_max_right _ _)).trans (le_max_left _ _)

end

end

end Papers.arxiv_2611_05981.LocalLaw
