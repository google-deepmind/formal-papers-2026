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

public import Papers.arxiv_2610_02983.Geometry.StretchedKuhnPartition
public import Papers.arxiv_2610_02983.Geometry.CartesianPatchOverlap
public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnErrorLocality

/-! Physical radius-one rectangular patches, clipped at both ends of each stretched grid axis. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

variable {d : ℕ} (G : TensorGrid d)

/-- Lower lattice node of the radius-one patch about a physical cell. -/
@[expose] def patchLowerIndex (b : ∀ j, Fin (G.count j)) (j : Fin d) : ℕ := (b j).val - 1

/-- Upper lattice node of the patch, clipped to the last physical node. -/
@[expose] def patchUpperIndex (b : ∀ j, Fin (G.count j)) (j : Fin d) : ℕ :=
  min (G.count j) ((b j).val + 2)

/-- The lower physical coordinate of a clipped patch on each axis. -/
@[expose] def patchLower (b : ∀ j, Fin (G.count j)) (j : Fin d) : ℝ :=
  G.coord j (G.patchLowerIndex b j : ℤ)

/-- The upper physical coordinate of a clipped patch on each axis. -/
@[expose] def patchUpper (b : ∀ j, Fin (G.count j)) (j : Fin d) : ℝ :=
  G.coord j (G.patchUpperIndex b j : ℤ)

/-- The physical patch consists of the central box and its immediate neighbors on each axis. -/
@[expose] def clippedPatch (b : ∀ j, Fin (G.count j)) : Set (SpatialCoordinates d) :=
  openCoordinateBox (G.patchLower b) (G.patchUpper b)

theorem patch_index_bounds (b : ∀ j, Fin (G.count j)) (j : Fin d) :
    G.patchLowerIndex b j ≤ (b j).val ∧ (b j).val + 1 ≤ G.patchUpperIndex b j ∧
      G.patchUpperIndex b j ≤ G.count j ∧ G.patchUpperIndex b j ≤ G.patchLowerIndex b j + 3 := by
  have := (b j).isLt
  unfold patchLowerIndex patchUpperIndex
  omega

theorem coord_le_of_nat {j : Fin d} {m n : ℕ} (hle : m ≤ n) (hn : n ≤ G.count j) :
    G.coord j (m : ℤ) ≤ G.coord j (n : ℤ) :=
  (G.coord_strictMono j).monotone (a := ⟨m, by omega⟩) (b := ⟨n, by omega⟩) hle

private theorem physical_distance_bound {j : Fin d} {m n : ℕ} (hle : m ≤ n) (hn : n ≤ G.count j)
    (h : ℝ) (hu : ∀ k : Fin (G.count j), G.width j (k.val : ℤ) ≤ h) :
    G.coord j (n : ℤ) - G.coord j (m : ℤ) ≤ (n - m : ℕ) * h := by
  induction n, hle using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hb := hu ⟨n, by omega⟩
    have hprev := ih (by omega)
    have hd : n + 1 - m = n - m + 1 := by omega
    simp only [hd, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    change G.coord j ((n : ℤ) + 1) - G.coord j (n : ℤ) ≤ h at hb
    linarith

theorem patch_endpoint_bounds (b : ∀ j, Fin (G.count j)) (j : Fin d) :
    G.coord j 0 ≤ G.patchLower b j ∧ G.patchLower b j ≤ G.coord j (G.cellIndex b j) ∧
      G.coord j (G.cellIndex b j + 1) ≤ G.patchUpper b j ∧
      G.patchUpper b j ≤ G.coord j (G.count j) := by
  obtain ⟨hl, hc, hu, _⟩ := G.patch_index_bounds b j
  have hn := (b j).isLt
  refine ⟨G.coord_le_of_nat (m := 0) (Nat.zero_le _) (by omega),
    G.coord_le_of_nat hl hn.le, ?_, G.coord_le_of_nat hu le_rfl⟩
  simpa only [patchUpper, cellIndex, Nat.cast_succ] using G.coord_le_of_nat hc hu

theorem patch_width_upper (b : ∀ j, Fin (G.count j)) (h : ℝ) (hh : 0 ≤ h)
    (hup : ∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h) (j : Fin d) :
    G.patchUpper b j - G.patchLower b j ≤ 3 * h := by
  obtain ⟨hl, hc, hu, h3⟩ := G.patch_index_bounds b j
  have hd := G.physical_distance_bound (j := j) (m := G.patchLowerIndex b j)
    (n := G.patchUpperIndex b j) (by omega) hu h (hup j)
  exact hd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show
    G.patchUpperIndex b j - G.patchLowerIndex b j ≤ 3 by omega)) hh)

theorem patch_width_bounds (b : ∀ j, Fin (G.count j)) (h κ : ℝ) (hh : 0 ≤ h)
    (hlo : ∀ j (k : Fin (G.count j)), h / κ ≤ G.width j (k.val : ℤ))
    (hup : ∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h) (j : Fin d) :
    h / κ ≤ G.patchUpper b j - G.patchLower b j ∧ G.patchUpper b j - G.patchLower b j ≤ 3 * h := by
  obtain ⟨_, hL, hU, _⟩ := G.patch_endpoint_bounds b j
  have hw := hlo j (b j)
  change h / κ ≤ G.coord j (G.cellIndex b j + 1) - G.coord j (G.cellIndex b j) at hw
  exact ⟨by linarith, G.patch_width_upper b h hh hup j⟩

theorem patch_pos (b : ∀ j, Fin (G.count j)) (j : Fin d) : G.patchLower b j < G.patchUpper b j := by
  obtain ⟨_, hL, hU, _⟩ := G.patch_endpoint_bounds b j
  exact hL.trans_lt ((G.increasing j (b j)).trans_le hU)

theorem clippedPatch_isOpen (b : ∀ j, Fin (G.count j)) : IsOpen (G.clippedPatch b) :=
  openCoordinateBox_isOpen _ _

theorem clippedPatch_subset_domain (b : ∀ j, Fin (G.count j)) : G.clippedPatch b ⊆ G.domain := by
  intro x hx j
  obtain ⟨hl, _, _, hu⟩ := G.patch_endpoint_bounds b j
  exact ⟨hl.trans_lt (hx j).1, (hx j).2.trans_le hu⟩

theorem closedPatch_subset_closedDomain (b : ∀ j, Fin (G.count j)) :
    closedCoordinateBox (G.patchLower b) (G.patchUpper b) ⊆
      closedCoordinateBox (fun j ↦ G.coord j 0) (fun j ↦ G.coord j (G.count j)) := by
  intro x hx j
  obtain ⟨hl, _, _, hu⟩ := G.patch_endpoint_bounds b j
  exact ⟨hl.trans (hx j).1, (hx j).2.trans hu⟩

theorem cell_coordinate_bounds (i : CartesianCellIndex G.count) {x : SpatialCoordinates d}
    (hx : x ∈ G.partition.cell i) (j : Fin d) :
    G.coord j (G.cellIndex i.1 j) ≤ x j ∧ x j ≤ G.coord j (G.cellIndex i.1 j + 1) := by
  have h := cartesianKuhnSimplex_cell_subset_box (fun j ↦ G.coord j (G.cellIndex i.1 j))
    (fun j ↦ G.width j (G.cellIndex i.1 j)) (G.width_cell_pos i.1) 0 i.2.symm hx j
  simpa [width] using h

theorem cell_subset_closedPatch (i : CartesianCellIndex G.count) :
    G.partition.cell i ⊆ closedCoordinateBox (G.patchLower i.1) (G.patchUpper i.1) := by
  intro x hx j
  have coord := G.cell_coordinate_bounds i hx j
  obtain ⟨_, hL, hU, _⟩ := G.patch_endpoint_bounds i.1 j
  exact ⟨hL.trans coord.1, coord.2.trans hU⟩

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
