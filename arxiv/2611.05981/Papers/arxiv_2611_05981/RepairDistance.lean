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

public import Papers.arxiv_2611_05981.RepairAlgorithm

/-!
# Deterministic local connectivity in Lemma 7.13

Apply Algorithm 3 to the whole formula with the disagreement set as the
initial repair set. For every nearby solution the same small-set estimates
guarantee a good repair. Algorithm 4 then produces the required path.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

variable {n m k D : ℕ} {ρ η : ℝ} {F : Formula n m} {x y : Assignment n}

/-- Route through the target returned by the full-formula repair. -/
@[expose] def localPath (b : ℕ) (F : Formula n m) (x y : Assignment n) :
    Option (List (Fin n)) :=
  (repair b F univ x (delta x y)).bind fun p ↦ findPath F univ x y p.2

/-- All sufficiently close solutions can be reached by the deterministic algorithm. -/
@[expose] def LocalPaths (F : Formula n m) (k : ℕ) (ρ : ℝ) (x : Assignment n) : Prop :=
  ∀ y, Satisfies F univ y → 2 * (hammingDist x y : ℝ) ≤ ρ ^ 2 * n →
    ∃ w, localPath (cutoff k) F x y = some w ∧ SatisfyingPath F univ x y w ∧
      (w.length : ℝ) ≤ ρ * n

/-- The length estimate holds simultaneously for all nearby solutions. -/
theorem localPaths_of_small (hb : SizeBounds n k ρ) (hx : Satisfies F univ x)
    (hw : ∀ j, (F j).vars.card = k) (hg : FormulaRegular F k D ρ η)
    (hs : SmallSets F univ x k ρ) : LocalPaths F k ρ x := by
  intro y hy hnear
  have he : ((exceptional F univ x).card : ℝ) ≤ ρ ^ 4 * n := by
    simpa [exceptional] using (show 0 ≤ ρ ^ 4 * n by positivity)
  obtain ⟨U, t, hr, hu⟩ := repair_good hb hx hw hg hs he
    (W := delta x y) (by rwa [card_delta])
  obtain ⟨w, hw, hp, hl⟩ := findPath_of_goodRepair hu hx hy hnear
  exact ⟨w, by simp [localPath, hr, hw], hp, hl⟩

theorem small_empty (hb : SizeBounds n k ρ) (F : Formula n 0) (x : Assignment n) :
    SmallSets F univ x k ρ := by
  have hz (s : Finset (Fin 0)) : s.card = 0 := by
    simpa using card_le_univ s
  constructor
  · intro B _
    rw [hz, Nat.cast_zero]
    exact lt_of_lt_of_le (zero_lt_one.trans_le hb.le_one) (le_max_left _ _)
  · intro B _ _
    rw [hz, Nat.cast_zero]
    positivity
  · intro B hl _
    rw [hz, hz, Nat.cast_zero, mul_zero, add_zero]
    have hp := zero_lt_one.trans_le (hb.le_one.trans hl)
    positivity

end

end Papers.arxiv_2611_05981.LocalRepair
