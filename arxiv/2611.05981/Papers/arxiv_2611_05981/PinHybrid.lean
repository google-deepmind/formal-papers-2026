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
# Replacing independent coordinates one at a time
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

variable {A : Type} {l : ℕ}

/-- First `t` entries from `f`, remaining entries from `g`. -/
@[expose] def hybrid (f g : Fin l → A) (t : ℕ) (i : Fin l) := if i.val < t then f i else g i

theorem hybrid_zero (f g : Fin l → A) : hybrid f g 0 = g := by ext; simp [hybrid]

theorem hybrid_all (f g : Fin l → A) : hybrid f g l = f := by ext; simp [hybrid]

theorem hybrid_step (f g : Fin l → ℝ) (i : Fin l) :
    let t := ∏ j ∈ univ.erase i, hybrid f g i.val j
    (∏ j, hybrid f g (i.val + 1) j) = f i * t ∧ (∏ j, hybrid f g i.val j) = g i * t := by
  intro t
  have he : (∏ j ∈ univ.erase i, hybrid f g (i.val + 1) j) = t := by
    refine prod_congr rfl fun j hj ↦ ?_
    have h := Fin.val_ne_of_ne (ne_of_mem_erase hj)
    simp only [hybrid, show j.val < i.val + 1 ↔ j.val < i.val by omega]
  rw [← mul_prod_erase _ _ (mem_univ i), he, ← mul_prod_erase _ (hybrid f g i.val) (mem_univ i)]
  exact ⟨by simp [hybrid], by simp [hybrid, t]⟩

theorem telescoping (F : (Fin l → A) → ℝ) (f g : Fin l → A) :
    F f - F g = ∑ i : Fin l, (F (hybrid f g (i.val + 1)) - F (hybrid f g i.val)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ F (hybrid f g (j + 1)) - F (hybrid f g j))]
  rw [sum_range_sub (fun j ↦ F (hybrid f g j)), hybrid_zero, hybrid_all]

variable [Fintype A]

theorem tv_draw (p q : Fin l → CoreLaw.Dist A) :
    tv (CoreLaw.draw p) (CoreLaw.draw q) ≤ ∑ i, tv (p i) (q i) := by
  unfold tv
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  let t := fun (i : Fin l) (j : Fin l) (x : A) ↦
    if i = j then |(p j).wt x - (q j).wt x| else (hybrid p q i.val j).wt x
  calc
    _ ≤ ∑ x : Fin l → A, ∑ i, ∏ j, t i j (x j) := by
      refine sum_le_sum fun x _ ↦ ?_
      let f := fun i ↦ (p i).wt (x i)
      let g := fun i ↦ (q i).wt (x i)
      change |(∏ i, f i) - ∏ i, g i| ≤ _
      rw [telescoping (fun h ↦ ∏ i, h i) f g]
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ ↦ ?_)
      have hn : 0 ≤ ∏ j ∈ univ.erase i, hybrid f g i.val j :=
        prod_nonneg fun j _ ↦ ite_nonneg ((p j).pos _) ((q j).pos _)
      rw [(hybrid_step f g i).1, (hybrid_step f g i).2, ← sub_mul, abs_mul,
        abs_of_nonneg hn, ← mul_prod_erase univ (fun j ↦ t i j (x j)) (mem_univ i)]
      congr 1
      · simp [t, f, g]
      refine prod_congr rfl fun j hj ↦ ?_
      have h := (ne_of_mem_erase hj).symm
      simp only [t, h, ↓reduceIte, hybrid, f, g]
      split <;> rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← Fintype.prod_sum (t i), Fintype.prod_eq_single i]
      · simp [t]
      · intro j hj
        simp [t, Ne.symm hj, CoreLaw.Dist.total]

end

end

end Papers.arxiv_2611_05981.Pinning
