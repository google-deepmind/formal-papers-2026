module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Geometry.CartesianInteriorNodes
import Mathlib.Logic.Equiv.Prod

/-! Exact Fubini decomposition of a finite Cartesian grid into coordinate lines. -/
public noncomputable section

open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- Inserts k in direction r and fills the remaining coordinates with transverse grid indices. -/
@[expose] def cartesianAxisFill (N : Fin d → ℕ) (r : Fin d)
    (w : ∀ j : {j // j ≠ r}, Fin (N j)) (k : ℕ) : Fin d → ℕ :=
  fun j => if h : j=r then k else (w ⟨j,h⟩).val

theorem cartesianAxisFill_self (N : Fin d → ℕ) (r : Fin d)
    (w : ∀ j : {j // j ≠ r}, Fin (N j)) (k : ℕ) :
    cartesianAxisFill N r w k r=k := by simp [cartesianAxisFill]

theorem cartesianAxisFill_update (N : Fin d → ℕ) (r : Fin d)
    (w : ∀ j : {j // j ≠ r}, Fin (N j)) (k t : ℕ) :
    Function.update (cartesianAxisFill N r w k) r t=cartesianAxisFill N r w t := by
  funext j
  by_cases hj : j=r
  · subst j; simp [cartesianAxisFill]
  · simp [cartesianAxisFill,hj]

theorem cartesian_sum_axis (N : Fin d → ℕ) (r : Fin d) (F : (Fin d → ℕ) → ℝ) :
    (∑ z : ∀ j, Fin (N j), F (fun j => (z j).val)) =
      ∑ w : ∀ j : {j // j ≠ r}, Fin (N j),
        ∑ k ∈ Finset.range (N r), F (cartesianAxisFill N r w k) := by
  classical
  rw [← (Equiv.piSplitAt r (fun j => Fin (N j))).symm.sum_comp
    (fun z => F (fun j => (z j).val)),Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  funext j
  by_cases hj : j=r
  · subst j; simp [Equiv.piSplitAt,cartesianAxisFill]
  · simp [Equiv.piSplitAt,cartesianAxisFill,hj]

end Papers.arxiv_2610_02983
