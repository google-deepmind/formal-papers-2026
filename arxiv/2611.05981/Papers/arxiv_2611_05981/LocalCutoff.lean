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

public import Papers.arxiv_2611_05981.LocalMass

/-!
# A cutoff only on the unconditioned root normalizer
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {n d l N : ℕ} {C δ : ℝ}
  {s : Fin N → Signs d} {f : Test (l + 1)}

/-- Fraction of the root weight retained when cutting off a small squared normalizer. -/
@[expose] def retain (δ u : ℝ) := u ^ 2 * (max (u ^ 2) δ)⁻¹

theorem retain_mem (hδ : 0 < δ) (u : ℝ) : retain δ u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [retain, ← div_eq_mul_inv]
  exact ⟨by positivity, (div_le_one (hδ.trans_le (le_max_right _ _))).mpr (le_max_left _ _)⟩

theorem retain_one {u : ℝ} (hδ : 0 < δ) (h : δ ≤ u ^ 2) : retain δ u = 1 := by
  rw [retain, max_eq_left h, mul_inv_cancel₀ (hδ.trans_le h).ne']

/-- The transformed test made bounded by damping the small normalizers. -/
@[expose] def cut (δ : ℝ) (l : ℕ) (s : Fin N → Signs d) (f : Test (l + 1)) :
    Test (l + N * d) := fun p q ↦ retain δ (total l s p) * pull l s f p q

/-- How much weight is omitted. This depends only on the prior. -/
@[expose] def loss (δ : ℝ) (l : ℕ) (s : Fin N → Signs d) :
    Test (l + N * d) := fun p _ ↦ 1 - retain δ (total l s p)

theorem regular_square (l : ℕ) (s : Fin N → Signs d) :
    Regular (fun p (_ : Law (l + N * d)) ↦ total l s p ^ 2) := by
  have he : Regular (fun p (_ : Law (l + N * d)) ↦ total l s p) := by
    refine ⟨2, by norm_num, fun p _ ↦ ?_, fun _ _ _ ↦ total_diff _ _ _ _, ?_⟩
    · exact (abs_of_nonneg (total_mem _ _ _).1).le.trans (total_mem l s p).2
    intro p q q'
    rw [sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (tv_nonneg _ _)
  simpa only [sq] using he.mul he

theorem regular_loss (hδ : 0 < δ) (l : ℕ) (s : Fin N → Signs d) :
    Regular (loss δ l s) :=
  (Regular.const _ 1).sub ((regular_square l s).mul ((regular_square l s).clipped hδ))

theorem cut_eq (δ : ℝ) (l : ℕ) (s : Fin N → Signs d) (f : Test (l + 1))
    (p q : Law (l + N * d)) :
    cut δ l s f p q =
      homogeneous l s f p q * (max (total l s p ^ 2) δ)⁻¹ := by
  rw [cut, retain, pull, homogeneous]
  by_cases h : total l s p = 0
  · simp [h]
  field_simp

theorem regular_cut (hδ : 0 < δ) (l : ℕ) (s : Fin N → Signs d)
    {f : Test (l + 1)} (hf : Regular f) :
    Regular (cut δ l s f) := by
  rw [show cut δ l s f = _ from funext fun p ↦ funext fun q ↦ cut_eq δ l s f p q]
  exact (regular_homogeneous l s hf).mul ((regular_square l s).clipped hδ)

theorem trial_cut {B : Type} (T : Finset (Assignment n)) (I : Fin (l + N * d) → Fin n)
    (e : Assignment n → B) (δ : ℝ) (s : Fin N → Signs d) (f : Test (l + 1)) :
    trial T I e (cut δ l s f) =
      retain δ (total l s (restrict T I)) * trial T I e (pull l s f) := by
  simp only [trial, cut, ← mul_sum, mul_div_assoc]

theorem trial_loss {B : Type} {T : Finset (Assignment n)} (h : T.Nonempty)
    (I : Fin (l + N * d) → Fin n) (e : Assignment n → B) (δ : ℝ) (s : Fin N → Signs d) :
    trial T I e (loss δ l s) = 1 - retain δ (total l s (restrict T I)) := by
  rw [trial_mean h]
  exact E_const _ _

theorem trial_error {B : Type} (T : Finset (Assignment n)) (I : Fin (l + N * d) → Fin n)
    (e : Assignment n → B) (hδ : 0 < δ) (s : Fin N → Signs d) (f : Test (l + 1))
    (h : |trial T I e (pull l s f)| ≤ C) :
    |trial T I e (pull l s f) - trial T I e (cut δ l s f)| ≤
      C * trial T I e (loss δ l s) := by
  by_cases ht : T.Nonempty
  · rw [trial_cut, trial_loss ht, ← one_sub_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (retain_mem hδ _).2), mul_comm C]
    exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (retain_mem hδ _).2)
  simp only [trial_empty ht, sub_self, abs_zero, mul_zero, le_refl]

end

end

end Papers.arxiv_2611_05981.LocalLaw
