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

public import Papers.arxiv_2610_02983.Geometry.UpperReflectedBox

/-! A fixed finite family of enlarged boxes, independent of the Poisson state.
Each processed coordinate has both original faces strictly inside. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The lower endpoint shifted down by one interval width along the selected axes. -/
@[expose] def expandedBoxLower (a b : Fin d → ℝ) (s : Finset (Fin d)) (i : Fin d) : ℝ :=
  if i ∈ s then 2*a i-b i else a i

/-- The upper endpoint shifted up by two interval widths along the selected axes. -/
@[expose] def expandedBoxUpper (a b : Fin d → ℝ) (s : Finset (Fin d)) (i : Fin d) : ℝ :=
  if i ∈ s then 3*b i-2*a i else b i

theorem expandedBox_positive (a b : Fin d → ℝ) (hpos : ∀ i, a i < b i) (s : Finset (Fin d)) :
    ∀ i, expandedBoxLower a b s i < expandedBoxUpper a b s i := by
  intro i
  by_cases hi : i ∈ s <;> simp only [expandedBoxLower,expandedBoxUpper,hi,ite_true,ite_false]
  · linarith [hpos i]
  · exact hpos i

theorem expandedBox_contains (a b : Fin d → ℝ) (s : Finset (Fin d)) :
    openCoordinateBox a b ⊆ openCoordinateBox (expandedBoxLower a b s) (expandedBoxUpper a b s)
      := by
  intro x hx i
  by_cases hi : i ∈ s <;> simp only [expandedBoxLower,expandedBoxUpper,hi,ite_true,ite_false]
  · constructor <;> linarith [(hx i).1,(hx i).2]
  · exact hx i

theorem expandedBoxLower_insert (a b : Fin d → ℝ) (s : Finset (Fin d)) (r : Fin d) (hr : r ∉ s) :
    Function.update (expandedBoxLower a b s) r (2*expandedBoxLower a b s r-expandedBoxUpper a b s
        r)=
      expandedBoxLower a b (insert r s) := by
  ext j
  by_cases hj : j=r
  · subst j; simp [expandedBoxLower,expandedBoxUpper,hr]
  · simp [expandedBoxLower,hj]

theorem expandedBoxUpper_insert (a b : Fin d → ℝ) (s : Finset (Fin d)) (r : Fin d) (hr : r ∉ s) :
    Function.update (expandedBoxUpper a b s) r
      (2*expandedBoxUpper a b s r-expandedBoxLower a b (insert r s) r)=
      expandedBoxUpper a b (insert r s) := by
  ext j
  by_cases hj : j=r
  · subst j; simp only [expandedBoxLower,expandedBoxUpper,Finset.mem_insert_self,ite_true,
      hr,ite_false,Function.update_self]; ring
  · simp [expandedBoxUpper,hj]

theorem expandedBox_closure_inside (a b : Fin d → ℝ) (hpos : ∀ i, a i < b i) :
    closure (openCoordinateBox a b) ⊆
      openCoordinateBox (expandedBoxLower a b Finset.univ) (expandedBoxUpper a b Finset.univ) := by
  rw [closure_openCoordinateBox a b hpos]
  intro x hx i
  simp only [expandedBoxLower,expandedBoxUpper,Finset.mem_univ,ite_true]
  constructor <;> linarith [(hx i).1,(hx i).2,hpos i]

end Papers.arxiv_2610_02983
