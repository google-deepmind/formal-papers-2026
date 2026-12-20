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

public import Papers.arxiv_2611_05981.BallLimitSplit

/-!
# Repeated and previously exposed labels in a star
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {n d N l : ℕ}

theorem controlled (P : Policy d) (hn : 0 < n) (h : d ≤ n)
    (g : (Fin (N * d) → Fin n) → ℝ) (hg : ∀ I, 0 ≤ g I) :
    E (iid (spoke P h) N) (fun x ↦ g (partners x)) ≤
      ratio n d N * E (sites hn (N * d)) g := by
  let T := fun s : Fin N → Signs d ↦ ∏ j, P.mass (ones (s j))
  have he : E (iid (spoke P h) N) (fun x ↦ g (partners x)) =
      E (iid (ordered h) N) (fun x ↦ T (pattern ∘ x) * g (partners x)) := by
    simp only [E, iid, CoreLaw.draw, T, spoke, prod_mul_distrib, mul_assoc, Function.comp_apply]
  have ht : E (iid (literals d) N) T = 1 := by
    simpa only [marks_wt, iid, CoreLaw.draw, prod_mul_distrib, E, T] using
      (iid (marks P) N).total
  rw [he]
  refine (ordered_le hn h _ (fun I s ↦ T s * g I)
    (fun I _ ↦ mul_nonneg (prod_nonneg fun _ _ ↦ P.pos _) (hg I)) (fun _ ↦ le_rfl)).trans_eq ?_
  simp only [E_scale, ht, one_mul]

/-- The number of repetitions of previously exposed labels. -/
@[expose] def old (B : List (Fin n)) (i : Fin n) : ℝ := if i ∈ B.toFinset then 1 else 0

/-- Indicator of a collision between two labels. -/
@[expose] def same (i j : Fin n) : ℝ := if i = j then 1 else 0

theorem old_nonneg (B : List (Fin n)) (i : Fin n) : 0 ≤ old B i :=
  ite_nonneg zero_le_one le_rfl

theorem same_nonneg (i j : Fin n) : 0 ≤ same i j := ite_nonneg zero_le_one le_rfl

/-- Union bound for a collision with an exposed label or within the new block. -/
@[expose] def repeats (B : List (Fin n)) (I : Fin l → Fin n) :=
  singleCost (old B) I + pairCost same I

theorem repeats_nonneg (B : List (Fin n)) (I : Fin l → Fin n) : 0 ≤ repeats B I :=
  add_nonneg (sum_nonneg fun _ _ ↦ old_nonneg _ _) (pairCost_pos same_nonneg _)

theorem fresh {B : List (Fin n)} {I : Fin l → Fin n} (hb : B.Nodup) (h : repeats B I < 1) :
    (List.ofFn I ++ B).Nodup := by
  rw [List.nodup_append, List.nodup_ofFn]
  have ht := pairCost_pos same_nonneg I
  have ho : 0 ≤ singleCost (old B) I := sum_nonneg fun _ _ ↦ old_nonneg _ _
  rw [repeats] at h
  refine ⟨fun i j he ↦ ?_, hb, ?_⟩
  · by_contra hn
    have hi := pairCost_at same_nonneg I hn
    rw [same, ite_eq_left he] at hi
    linarith
  intro a ha b hb' he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  have hi : old B (I i) ≤ singleCost (old B) I :=
    single_le_sum (fun _ _ ↦ old_nonneg _ _) (mem_univ i)
  rw [old, ite_eq_left (List.mem_toFinset.mpr (he.symm ▸ hb'))] at hi
  linarith

theorem repeats_bound (hn : 0 < n) (B : List (Fin n)) (l : ℕ) :
    E (sites hn l) (repeats B) ≤ l * (n : ℝ)⁻¹ * B.length + l * (l * (n : ℝ)⁻¹) := by
  have ho : E (uniformIdx hn) (old B) ≤ (n : ℝ)⁻¹ * B.length := by
    simp only [E, old, uniformIdx, ← mul_sum, sum_ite_mem, univ_inter, sum_const,
      nsmul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (List.toFinset_card_le _)) (by positivity)
  have hs (i : Fin n) : E (uniformIdx hn) (same i) = (n : ℝ)⁻¹ := by
    simp [E, same, uniformIdx]
  have hh := pairCost_le (uniformIdx hn) same same_nonneg l
  simp only [hs, E_const] at hh
  unfold repeats
  rw [sites, E_add, singleCost_eq, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ho (by positivity)) hh

/-- Error term when `b` labels are reserved and `N` incident clauses are exposed. -/
@[expose] def collision (n d N b : ℕ) :=
  ratio n d N * ((↑(N * d) : ℝ) * (n : ℝ)⁻¹ * b + ↑(N * d) * (↑(N * d) * (n : ℝ)⁻¹))

theorem collision_bound (P : Policy d) (hn : 0 < n) (h : d ≤ n) (N : ℕ) (B : List (Fin n)) :
    E (iid (spoke P h) N) (fun x ↦ repeats B (partners x)) ≤ collision n d N B.length :=
  (controlled P hn h (repeats B) (repeats_nonneg B)).trans
    (mul_le_mul_of_nonneg_left (repeats_bound hn B _) (ratio_nonneg _ _ _))

theorem collision_limit (d N b : ℕ) :
    Tendsto (fun n ↦ collision n d N b) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hh := hi.const_mul (↑(N * d) : ℝ)
  simpa only [mul_zero, zero_mul, add_zero, collision] using (ratio_limit d N).mul
    ((hh.mul_const (b : ℝ)).add (hh.const_mul (↑(N * d) : ℝ)))

end

end

end Papers.arxiv_2611_05981.BallLimit
