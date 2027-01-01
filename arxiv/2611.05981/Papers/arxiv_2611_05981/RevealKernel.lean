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

public import Papers.arxiv_2611_05981.RevealUpdate
public import Papers.arxiv_2611_05981.RevealMask
public import Papers.arxiv_2611_05981.EscapeTolerance
import Mathlib.Tactic.Positivity

/-!
# The local-update kernel on a retained formula
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset Augmentation ConnectEvents Escape Spread

variable {n k L D : ℕ} {θ : ℝ}

/-- Transition probability in the retained multiset, using its canonical
enumeration. Here L+1 is the depth of the update. -/
@[expose] def move (L : ℕ) (θ : ℝ) : Kernels n k :=
  fun S i ↦ update (drawFormula (indexed S)) univ i k L θ

open scoped Classical in
/-- On a rejected root, use the zero row. The diagonal never contributes
to the flow, so this is equivalent for expansion to staying at the input. -/
@[expose] def kernel (D L : ℕ) (θ : ℝ) : Kernels n k :=
  fun S i x y ↦
    if LocallyTreeStructured (drawFormula (indexed S)) univ (2 * k + 4) D i
    then move L θ S i x y else 0

theorem move_rows (hp : θ ∈ Set.Icc (0 : ℝ) 1)
    (S : Multiset (RandomClause n k)) (i : Fin n) (x : Assignment n) :
    ∑ y, move L θ S i x y ≤ 1 := by
  unfold move
  rw [sum_update hp]
  split <;> simp

/-- The symmetric tree kernel is supported by legal single-variable paths
also when the clauses are indexed in the original, unfiltered draw. -/
theorem kernel_updates (hp : θ ∈ Set.Icc (0 : ℝ) 1) (hL : L + 1 ≤ 2 * k + 4) (D : ℕ) :
    LocalUpdates D (kernel (n := n) (k := k) D L θ) := by
  classical
  constructor
  · intro S i x y
    exact ite_nonneg (update_nonneg hp) le_rfl
  · intro S i x y
    unfold kernel
    split
    · exact update_symm
    · rfl
  · intro S i x
    by_cases h : LocallyTreeStructured (drawFormula (indexed S)) univ (2 * k + 4) D i
    · simpa only [kernel, ite_eq_left h] using move_rows (L := L) hp S i x
    · simp [kernel, h]
  · intro S z i x y _ hxy
    have ht : LocallyTreeStructured (drawFormula (indexed (alive S z))) univ (2 * k + 4) D i := by
      by_contra h
      simp [kernel, h] at hxy
    rw [kernel, ite_eq_left ht, move] at hxy
    obtain ⟨hx, hy, hu⟩ := update_support hxy
    rw [alive_ball] at hu
    have hh := (alive_tree S z _ _ _).mp ht
    obtain ⟨w, hw, _, hs⟩ := forest_ball_route (tree_antitone hL hh).1
      ((alive_sat S z x).mp hx) ((alive_sat S z y).mp hy) hu
    refine ⟨w, hw, fun j hj ↦ ?_⟩
    rw [truncatedBall, ite_eq_left hh]
    exact variableBall_mono_depth _ (Nat.le_trans (Nat.le_succ _) hL) i (hu j (hs j hj))

/-- Expected reciprocal distance on transitions that change the root.
When the root changes, the distance is at least one. -/
@[expose] def flow (L : ℕ) (θ : ℝ) : Scores n k := fun S x i ↦
  ∑ y, if x i ≠ y i then move L θ S i x y / (hammingDist x y : ℝ) else 0

theorem flow_unit (hp : θ ∈ Set.Icc (0 : ℝ) 1)
    (S : Multiset (RandomClause n k)) (x : Assignment n) (i : Fin n) :
    flow L θ S x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hm (y : Assignment n) : 0 ≤ move L θ S i x y := update_nonneg hp
  refine ⟨sum_nonneg fun y _ ↦ ite_nonneg (div_nonneg (hm y) (by positivity)) le_rfl,
    le_trans (sum_le_sum ?_) (move_rows (L := L) hp S i x)⟩
  intro y _
  split
  next h =>
    have hd : 1 ≤ hammingDist x y := by
      rw [← card_delta]
      exact card_pos.mpr ⟨i, mem_delta.mpr h⟩
    exact div_le_self (hm y) (by exact_mod_cast hd)
  next => exact hm y

end

end

end Papers.arxiv_2611_05981.Reveal
