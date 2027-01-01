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

public import Papers.arxiv_2611_05981.BallLimitTransfer
public import Papers.arxiv_2611_05981.PoissonTree

/-!
# The three exchangeable mark laws and the forward mark
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {n d : ℕ}

/-- Literal truth patterns indexed by positions, parent first. -/
@[expose] def flatten (d : ℕ) : Signs d ≃ (Fin (d + 1) → Bool) :=
  Fin.consEquiv (fun _ ↦ Bool)

/-- The true positions are an equivalent encoding of the signed pattern. -/
@[expose] def positions (d : ℕ) : Signs d ≃ Finset (Fin (d + 1)) :=
  (flatten d).trans
    { toFun := fun a ↦ univ.filter (fun i ↦ a i)
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := by intro a; funext i; simp
      right_inv := by intro s; ext i; simp }

theorem positions_card (s : Signs d) : (positions d s).card = ones s := by
  change (univ.filter (fun i ↦ flatten d s i)).card = _
  have hh := sum_boole (s := univ) (R := ℕ) (p := fun i ↦ flatten d s i = true)
  rw [Nat.cast_id] at hh
  rw [← hh, Fin.sum_univ_succ]
  simp [ones, flatten]

theorem sign_card (d : ℕ) : Fintype.card (Signs d) = 2 ^ (d + 1) := by
  rw [Fintype.card_congr (flatten d), Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem nonempty_count (d : ℕ) : #(univ.filter fun s : Signs d ↦ 0 < ones s) =
    2 ^ (d + 1) - 1 := by
  have he : univ.filter (fun s : Signs d ↦ 0 < ones s) =
      univ.erase ((positions d).symm ∅) := by
    ext s
    simp [← positions_card, card_pos, nonempty_iff_ne_empty, Equiv.eq_symm_apply]
  rw [he, card_erase_of_mem (mem_univ _), card_univ, sign_card]

theorem one_count (d : ℕ) : #(univ.filter fun s : Signs d ↦ ones s = 1) = d + 1 := by
  rw [← card_fin (d + 1)]
  refine card_bij' (fun s _ ↦ ((positions d s).toList.headD 0))
    (fun i _ ↦ (positions d).symm {i}) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro i _
    simp [← positions_card]
  · intro s hs
    obtain ⟨i, hi⟩ := card_eq_one.mp ((positions_card s).trans (mem_filter.mp hs).2)
    simp [← show (positions d).symm {i} = s by rw [← hi, Equiv.symm_apply_apply]]
  intro i _
  simp

/-- All sign patterns are equally likely. -/
@[expose] def ordinary (d : ℕ) : Policy d where
  mass _ := 1
  pos _ := zero_le_one
  total := by simp [pow_succ', mul_comm]

/-- Uniform among the patterns with at least one true literal. -/
@[expose] def planted (d : ℕ) : Policy d where
  mass j := if 0 < j then 2 ^ (d + 1) / (↑(2 ^ (d + 1) - 1 : ℕ) : ℝ) else 0
  pos _ := by split <;> positivity
  total := by
    have hp : 0 < 2 ^ (d + 1) - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
    rw [← sum_filter, sum_const, nonempty_count, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

/-- Uniform among the patterns with exactly one true literal. -/
@[expose] def one (d : ℕ) : Policy d where
  mass j := if j = 1 then 2 ^ (d + 1) / (↑(d + 1) : ℝ) else 0
  pos _ := by split <;> positivity
  total := by
    rw [← sum_filter, sum_const, one_count, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

theorem dist_ext {A : Type} [Fintype A] {u v : CoreLaw.Dist A}
    (h : ∀ a, u.wt a = v.wt a) : u = v := by
  cases u
  cases v
  simp only [CoreLaw.Dist.mk.injEq]
  exact funext h

theorem ordinary_marks (d : ℕ) : marks (ordinary d) = literals d := by
  exact dist_ext fun s ↦ by rw [marks_wt]; simp [ordinary]

theorem ordinary_formula (h : d + 1 ≤ n) : clause (ordinary d) h = clauseLaw h :=
  dist_ext fun s ↦ by simp [clause, ordinary]

theorem planted_marks (s : Signs d) :
    (marks (planted d)).wt s =
      if 0 < ones s then ((2 ^ (d + 1) - 1 : ℕ) : ℝ)⁻¹ else 0 := by
  simp only [marks, planted]
  split
  · rw [div_eq_mul_inv, inv_mul_cancel_left₀ (by positivity)]
  rw [mul_zero]

theorem one_marks (s : Signs d) :
    (marks (one d)).wt s = if ones s = 1 then (↑(d + 1) : ℝ)⁻¹ else 0 := by
  simp only [marks, one]
  split
  · rw [div_eq_mul_inv, inv_mul_cancel_left₀ (by positivity)]
  rw [mul_zero]

/-- The mark indicating that only the parent is true. -/
@[expose] def forward (d : ℕ) : Signs d := (true, fun _ ↦ false)

theorem forward_positions (d : ℕ) : positions d (forward d) = {0} := by
  ext i
  cases i using Fin.cases <;> simp [positions, flatten, forward]

end

end

end Papers.arxiv_2611_05981.BallLimit
