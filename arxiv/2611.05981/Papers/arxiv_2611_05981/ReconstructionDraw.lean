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

public import Papers.arxiv_2611_05981.LocalApprox
public import Papers.arxiv_2611_05981.LocalInformation

/-!
# The formula expectation and the ordered limits in the reconstruction parameter
-/

namespace Papers.arxiv_2611_05981.Reconstruction

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw LocalLaw

open Filter
open scoped Topology

open Augmentation

variable {k d n r s : ℕ} {α C : ℝ}

/-- Expected test of the two marginals in the floor-density model.
For n less than k or n zero there is no such experiment and we extend by zero. -/
@[expose] def expectation (k : ℕ) (α : ℝ) (r : ℕ) (f : ℝ → ℝ → ℝ) (n : ℕ) :=
  if h : k ≤ n ∧ 0 < n then
    E (formulaLaw h.1 ⌊α * n⌋₊) fun y ↦
      E (uniformIdx h.2) fun v ↦ solutionTest (bag y) r v f
  else 0

/-- The inner limit superior, at fixed radius. -/
@[expose] def atRadius (k : ℕ) (α : ℝ) (r : ℕ) :=
  limsup (expectation k α r shiftSize) atTop

/-- Reconstruction parameter. The infimum equals the outer limit by
`radius_limit`, since the information decreases with the observation radius. -/
@[expose] def R (k : ℕ) (α : ℝ) := ⨅ r, atRadius k α r

theorem expectation_bound {f : ℝ → ℝ → ℝ} (hf : Controls C (readBit f)) :
    |expectation (d + 1) α r f n| ≤ C := by
  unfold expectation
  split
  · exact (abs_E _ _).trans (E_le fun _ _ ↦ (abs_E _ _).trans
      (E_le fun _ _ ↦ solution_abs _ _ _ hf))
  rw [abs_zero]
  exact hf.pos

theorem shift_unit (d : ℕ) (α : ℝ) (r n : ℕ) :
    expectation (d + 1) α r shiftSize n ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, (le_abs_self _).trans (expectation_bound shift_control)⟩
  unfold expectation
  split
  · refine E_nonneg fun _ _ ↦ E_nonneg fun _ _ ↦ ?_
    exact div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  exact le_rfl

theorem expectation_anti (k : ℕ) (α : ℝ) (n : ℕ) (h : r ≤ s) :
    expectation k α s shiftSize n ≤ expectation k α r shiftSize n := by
  unfold expectation
  split
  · exact E_mono fun _ _ ↦ E_mono fun _ _ ↦ shift_antitone _ _ h
  exact le_rfl

theorem radius_unit (d : ℕ) (α : ℝ) (r : ℕ) :
    atRadius (d + 1) α r ∈ Set.Icc (0 : ℝ) 1 := limsup_mem (shift_unit d α r)

theorem radius_anti (d : ℕ) (α : ℝ) : Antitone (atRadius (d + 1) α) := by
  intro r s h
  exact limsup_le_limsup (Eventually.of_forall fun n ↦ expectation_anti _ _ n h)
    (isCoboundedUnder_le_of_le _ fun n ↦ (shift_unit _ _ _ n).1)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n ↦ (shift_unit _ _ _ n).2))

theorem radius_bdd (d : ℕ) (α : ℝ) : BddBelow (Set.range (atRadius (d + 1) α)) :=
  ⟨0, by rintro _ ⟨r, rfl⟩; exact (radius_unit d α r).1⟩

theorem radius_limit (d : ℕ) (α : ℝ) :
    Tendsto (atRadius (d + 1) α) atTop (𝓝 (R (d + 1) α)) :=
  tendsto_atTop_ciInf (radius_anti d α) (radius_bdd d α)

theorem parameter_nonneg (d : ℕ) (α : ℝ) : 0 ≤ R (d + 1) α :=
  le_ciInf fun r ↦ (radius_unit _ _ r).1

theorem parameter_le (d : ℕ) (α : ℝ) (r : ℕ) : R (d + 1) α ≤ atRadius (d + 1) α r :=
  ciInf_le (radius_bdd d α) r

end

end

end Papers.arxiv_2611_05981.Reconstruction
