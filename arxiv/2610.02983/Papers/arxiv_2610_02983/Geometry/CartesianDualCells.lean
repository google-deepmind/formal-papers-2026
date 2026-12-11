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
public import Papers.arxiv_2610_02983.Geometry.KuhnCellVolume

/-! The original interior dual cells, including the uncovered boundary strip. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The open box of coordinate half-widths δⱼ/2 centered at an interior Cartesian node. -/
@[expose] def cartesianDualCell (o δ : Fin d → ℝ) (N : Fin d → ℕ) (a : CartesianInteriorIndex N) :
    Set (SpatialCoordinates d) :=
  openCoordinateBox (fun j => cartesianInteriorPoint o δ N a j-δ j/2)
    (fun j => cartesianInteriorPoint o δ N a j+δ j/2)

theorem cartesianDualCell_measurable (o δ : Fin d → ℝ) (N : Fin d → ℕ)
    (a : CartesianInteriorIndex N) : MeasurableSet (cartesianDualCell o δ N a) :=
  (openCoordinateBox_isOpen _ _).measurableSet

theorem cartesianDualCell_subset (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (a : CartesianInteriorIndex N) :
    cartesianDualCell o δ N a ⊆ openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j) := by
  intro x hx j
  have hxj := hx j
  have ha0 : (0:ℝ) ≤ (a j).val := Nat.cast_nonneg _
  have hau : (a j).val+1 < N j := by have := (a j).isLt; omega
  have hau' : ((a j).val:ℝ)+1 < N j := by exact_mod_cast hau
  change o j+(((a j).val:ℤ)+1:ℤ)*δ j-δ j/2 < x j ∧
    x j < o j+(((a j).val:ℤ)+1:ℤ)*δ j+δ j/2 at hxj
  push_cast at hxj
  have hau2 : ((a j).val:ℝ)+2 ≤ N j := by exact_mod_cast hau
  constructor <;> nlinarith [mul_nonneg ha0 (hδ j).le,
    mul_le_mul_of_nonneg_right hau2 (hδ j).le]

theorem cartesianDualCell_disjoint (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) : Pairwise fun a b : CartesianInteriorIndex N =>
      Disjoint (cartesianDualCell o δ N a) (cartesianDualCell o δ N b) := by
  intro a b hab
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hab
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  have ha := hxa j
  have hb := hxb j
  change o j+(((a j).val:ℤ)+1:ℤ)*δ j-δ j/2 < x j ∧
    x j < o j+(((a j).val:ℤ)+1:ℤ)*δ j+δ j/2 at ha
  change o j+(((b j).val:ℤ)+1:ℤ)*δ j-δ j/2 < x j ∧
    x j < o j+(((b j).val:ℤ)+1:ℤ)*δ j+δ j/2 at hb
  push_cast at ha hb
  have hv : (a j).val ≠ (b j).val := fun h => hj (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · have hh : ((a j).val:ℝ)+1 ≤ (b j).val := by exact_mod_cast hlt
    nlinarith [mul_le_mul_of_nonneg_right hh (hδ j).le]
  · have hh : ((b j).val:ℝ)+1 ≤ (a j).val := by exact_mod_cast hlt
    nlinarith [mul_le_mul_of_nonneg_right hh (hδ j).le]

theorem cartesianDualCell_volume (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (a : CartesianInteriorIndex N) :
    volume.real (cartesianDualCell o δ N a)=∏ j, δ j := by
  rw [cartesianDualCell,openCoordinateBox_volume_real _ _ (fun j => by linarith [hδ j])]
  apply Finset.prod_congr rfl
  intro j _
  ring

theorem cartesianDualCell_restrict_volume (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (a : CartesianInteriorIndex N) :
    (volume.restrict (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j))).real
      (cartesianDualCell o δ N a)=∏ j, δ j := by
  rw [Measure.real,Measure.restrict_apply (cartesianDualCell_measurable o δ N a),
    Set.inter_eq_left.mpr (cartesianDualCell_subset o δ hδ N a)]
  exact cartesianDualCell_volume o δ hδ N a

end Papers.arxiv_2610_02983
