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

public import Papers.arxiv_2611_05981.BallLimitEstimate

/-!
# Comparison after one marked root exposure
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {d r k : ℕ} {P : Policy d} {α C : ℝ} {rs : List ℕ}

theorem star_comparison (h : ∀ N, Estimate P α C (pending d r rs N) k)
    (hα : 0 ≤ α) (hC : 0 ≤ C) (i : Index) (v : Fin (size d i.1 + 1))
    (I B : List (Vertex d i)) (hk : B.length = k) (hr : Ready rs I B)
    {f : Instance (size d i.1 + 1) (d + 1) → Assignment (size d i.1 + 1) → ℝ}
    {g : List (Tree d) → ℝ} (hf : Uniform C f) (hg : Bdd C g)
    (he : Compatible ((r + 1) :: rs) (v :: I.map (skip v)) (B.map (skip v)) f g) (N : ℕ) :
    |conditional P i v f N - targeted P α r rs g N| ≤ starError h i N := by
  have ht := targeted_bound P hα r rs hg N
  have ht' := conditional_bound P i v hf N
  refine le_min ((abs_sub _ _).trans ((add_le_add ht' ht).trans_eq (two_mul _).symm)) ?_
  let hl := Nat.le_of_succ_le (fits d i.1)
  let q := iid (spoke P hl) N
  let L := fun b s ↦ forest P (rate d α) (pending d r rs N) (g ∘ graft (N := N) b s)
  have ha : targeted P α r rs g N =
      E fair (fun b ↦ E q (fun z ↦ L b (pattern ∘ z))) := by
    unfold targeted BallLimit.labels
    refine E_congr fun b _ ↦ ?_
    exact (iid_map _ _ pattern (spoke_pattern P hl) N (L b)).symm
  have hh := collision_bound P (positive d i.1) hl N (I ++ B)
  rw [List.length_append, hr.1, hk] at hh
  rw [ha]
  change |E fair (fun b ↦ E q (fun z ↦ finite P (fewer 0 N i)
    (fun F x ↦ f (attach v z F) (insertBit v b x)))) - _| ≤ _
  rw [← E_sub]
  refine (abs_E _ _).trans (E_le fun b _ ↦ ?_)
  rw [← E_sub]
  have hu : E q (fun z ↦ (h N).err (fewer 0 N i) +
      2 * C * repeats (I ++ B) (partners z)) ≤ (h N).err (fewer 0 N i) +
          2 * C * collision (size d i.1) d N (rs.length + k) := by
    rw [E_add, E_const, E_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))
  refine (abs_E _ _).trans ((E_mono ?_).trans hu)
  intro z _
  by_cases hnew : repeats (I ++ B) (partners z) < 1
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (repeats_nonneg _ _))
    have hready := ready_step (r := r) hr hnew
    refine (h N).compare (fewer 0 N i) _ _ _ _ hk hready (fun _ _ ↦ hf _ _)
      (fun _ ↦ hg _) ?_
    exact fun F x ts h' ↦ he _ _ _ (.step v b z hready h')
  have hlb : |L b (pattern ∘ z)| ≤ C := by
    unfold L
    refine forest_contracts P (rate_nonneg d hα) _ ?_
    exact fun _ ↦ hg _
  refine le_add_of_nonneg_of_le ((h N).pos _) ?_
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (finite_bound _ _ (C := C) (fun _ _ ↦ hf _ _)) hlb).trans ?_
  rw [← two_mul]
  exact le_mul_of_one_le_right (by positivity) (le_of_not_gt hnew)

theorem comparison (h : ∀ N, Estimate P α C (pending d r rs N) k)
    (hα : 0 ≤ α) (hC : 0 ≤ C) (i : Index) (I B : List (Vertex d (more 1 i)))
    {f : Graph d (more 1 i) → Assignment (size d (more 1 i).1) → ℝ}
    {g : List (Tree d) → ℝ} (hk : B.length = k) (hr : Ready ((r + 1) :: rs) I B)
    (hf : Uniform C f) (hg : Bdd C g) (he : Compatible ((r + 1) :: rs) I B f g) :
    |finite P (more 1 i) f - forest P (rate d α) ((r + 1) :: rs) g| ≤
      combine d i (starError h i) + degreeGap d α i * C := by
  cases I with
  | nil => simp [Ready] at hr
  | cons v I =>
    obtain ⟨J, T, hJ, hT, hready⟩ := shrink (n := size d i.1) hr
    have hlen : T.length = k := by
      have hx : (T.map (skip v)).length = T.length := List.length_map _
      exact (hx.symm.trans (congrArg List.length hT)).trans hk
    rw [← hJ, ← hT] at he
    rw [finite_degree P i v, forest_step]
    refine (abs_sub_le _ (combine d i (targeted P α r rs g)) _).trans
      (add_le_add ?_ (combine_gap hα d i (targeted_bound P hα r rs hg)))
    rw [combine, combine, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun N _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (degree_pos _ _ _)]
    exact mul_le_mul_of_nonneg_left (star_comparison h hα hC i v J T hlen hready hf hg he N)
      (degree_pos _ _ _)

end

end

end Papers.arxiv_2611_05981.BallLimit
