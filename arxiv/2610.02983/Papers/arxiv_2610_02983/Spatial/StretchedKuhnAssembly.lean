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

public import Papers.arxiv_2610_02983.Geometry.StretchedKuhnEdgeStar
public import Papers.arxiv_2610_02983.Spatial.CartesianLatticeDifferences

/-! Finite assembly of the physical Kuhn gradient on a tensor grid of distinct cell widths. -/
public noncomputable section

open MeasureTheory Finset
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}

/-- Finite counts and the coordinates of a stretched Cartesian grid. Only the
coordinate increments belonging to the finite box are required to be positive. -/
structure TensorGrid (d : ℕ) where
  /-- The number of cells along each coordinate axis of the stretched tensor grid. -/
  count : Fin d → ℕ
  /-- The physical position of each integer-indexed grid line along each coordinate axis. -/
  coord : Fin d → ℤ → ℝ
  increasing : ∀ j (b : Fin (count j)), coord j (b.val + 1) > coord j b.val

namespace TensorGrid
variable (G : TensorGrid d)

/-- The increment between consecutive nodes. -/
@[expose] def width (j : Fin d) (a : ℤ) : ℝ := G.coord j (a+1) - G.coord j a

/-- Coordinates of a grid node in the physical domain. -/
@[expose] def node (a : Fin d → ℤ) : SpatialCoordinates d :=
  WithLp.toLp 2 (fun j => G.coord j (a j))

/-- Integer multi-index of the lower corner of a finite grid box. -/
abbrev cellIndex (b : ∀ j, Fin (G.count j)) : Fin d → ℤ := fun j => ((b j).val : ℤ)

theorem width_cell_pos (b : ∀ j, Fin (G.count j)) (j : Fin d) :
    0 < G.width j (G.cellIndex b j) := sub_pos.mpr (G.increasing j (b j))

/-- Actual simplex with the vertex ordering prescribed by the ranks of the axes. -/
@[expose] def cell (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) :
    Affine.Simplex ℝ (SpatialCoordinates d) d :=
  cartesianKuhnSimplex (fun j => G.coord j (G.cellIndex b j)) (fun j => G.width j (G.cellIndex b j))
    (G.width_cell_pos b) 0 p.symm

theorem cell_vertex (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    (G.cell b p).points k = G.node (kuhnVertexIndex (G.cellIndex b) p.symm k) := by
  apply PiLp.ext
  intro j
  rw [cell, cartesianKuhnSimplex_points]
  change _ = G.coord j (G.cellIndex b j + if (p.symm.symm j).val < k.val then 1 else 0)
  split_ifs <;> simp [width]

/-- Nodal data on the box, extended by zero at the boundary and outside it. -/
@[expose] def nodalValue (f : CartesianInteriorIndex G.count → ℝ) (a : Fin d → ℤ) : ℝ :=
  ∑ i : CartesianInteriorIndex G.count,
    if cartesianInteriorLatticeIndex G.count i = a then f i else 0

theorem nodalValue_at_node (f : CartesianInteriorIndex G.count → ℝ)
    (i : CartesianInteriorIndex G.count) :
    G.nodalValue f (cartesianInteriorLatticeIndex G.count i) = f i := by
  classical
  have hinj : Function.Injective (cartesianInteriorLatticeIndex G.count) := by
    intro a b he
    funext j
    apply Fin.ext
    have h := congrFun he j
    change ((a j).val : ℤ) + 1 = (b j).val + 1 at h
    exact_mod_cast (add_right_cancel h)
  simp [nodalValue, hinj.eq_iff]

theorem nodalValue_face (f : CartesianInteriorIndex G.count → ℝ) (a : Fin d → ℤ)
    (j : Fin d) (ha : a j = 0 ∨ a j = G.count j) : G.nodalValue f a = 0 := by
  apply sum_eq_zero
  intro i _
  apply ite_eq_right
  intro he
  have hj := congrFun he j
  change (i j).val + 1 = a j at hj
  have hi := (i j).isLt
  rcases ha with ha | ha <;> omega

/-- The forward difference before division by the edge length. -/
@[expose] def jump (f : CartesianInteriorIndex G.count → ℝ) (a : Fin d → ℤ) (r : Fin d) : ℝ :=
  G.nodalValue f (cartesianLatticeSuccessor a r) - G.nodalValue f a

private theorem jump_face (f : CartesianInteriorIndex G.count → ℝ) (a : Fin d → ℤ)
    (j r : Fin d) (hjr : j ≠ r) (ha : a j = 0 ∨ a j = G.count j) :
    G.jump f a r = 0 := by
  have h : cartesianLatticeSuccessor a r j = a j := by simp [cartesianLatticeSuccessor, hjr]
  rw [jump, G.nodalValue_face f a j ha, G.nodalValue_face f _ j (by rwa [h]), sub_self]

/-- The values assigned to all vertices of a physical simplex. -/
@[expose] def cellValues (f : CartesianInteriorIndex G.count → ℝ) (b : ∀ j, Fin (G.count j))
    (p : Equiv.Perm (Fin d)) (k : Fin (d + 1)) : ℝ :=
  G.nodalValue f (kuhnVertexIndex (G.cellIndex b) p.symm k)

private def edgeTerm (f g : CartesianInteriorIndex G.count → ℝ) (a : Fin d → ℤ)
    (p : Equiv.Perm (Fin d)) (r : Fin d) : ℝ :=
  (∏ j, G.width j (a j - if p j < p r then 1 else 0)) / Fintype.card (Equiv.Perm (Fin d)) *
    ((G.jump f a r / G.width r (a r)) * (G.jump g a r / G.width r (a r)))

private theorem shift_term (f g : CartesianInteriorIndex G.count → ℝ)
    (a : Fin d → ℤ) (p : Equiv.Perm (Fin d)) (r : Fin d) :
    let a' := kuhnVertexIndex a p.symm (p r).castSucc
    (∏ j, G.width j (a j)) / Fintype.card (Equiv.Perm (Fin d)) *
        ((G.jump f a' r / G.width r (a r)) * (G.jump g a' r / G.width r (a r))) =
      G.edgeTerm f g a' p r := by
  intro a'
  have h (j : Fin d) : a' j - (if p j < p r then 1 else 0) = a j := by
    simp [a', kuhnVertexIndex]
  have hr : a' r = a r := by simp [a', kuhnVertexIndex]
  unfold edgeTerm
  simp_rw [h, hr]

private theorem shift_sum (f g : CartesianInteriorIndex G.count → ℝ)
    (p : Equiv.Perm (Fin d)) (r : Fin d) :
    (∑ b : ∀ j, Fin (G.count j),
      G.edgeTerm f g (kuhnVertexIndex (G.cellIndex b) p.symm (p r).castSucc) p r) =
      ∑ b : ∀ j, Fin (G.count j), G.edgeTerm f g (G.cellIndex b) p r := by
  classical
  let J := univ.filter (fun j : Fin d => p j < p r)
  have hz (j : Fin d) (hj : j ∈ J) (a : Fin d → ℤ) (ha : a j = 0 ∨ a j = G.count j) :
      G.edgeTerm f g a p r = 0 := by
    have hne : j ≠ r := fun e => (lt_irrefl (p r)) (e ▸ (mem_filter.mp hj).2)
    simp [edgeTerm, G.jump_face f a j r hne ha]
  have h (b : ∀ j, Fin (G.count j)) : kuhnVertexIndex (G.cellIndex b) p.symm (p r).castSucc =
      (fun j => G.cellIndex b j + if j ∈ J then 1 else 0) := by
    funext j
    simp [kuhnVertexIndex, J]
  simp_rw [h]
  exact cartesian_sum_face_zero_shift G.count J (fun a => G.edgeTerm f g a p r) hz

private theorem cell_gradient_pairing (f g : CartesianInteriorIndex G.count → ℝ)
    (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) :
    inner ℝ (simplexNodalGradientLp (G.cell b p) (G.cellValues f b p))
      (simplexNodalGradientLp (G.cell b p) (G.cellValues g b p)) =
    ∑ r : Fin d, G.edgeTerm f g (kuhnVertexIndex (G.cellIndex b) p.symm (p r).castSucc) p r := by
  let δ (j : Fin d) := G.width j (G.cellIndex b j)
  let o (j : Fin d) := G.coord j (G.cellIndex b j)
  have hδ (j : Fin d) : 0 < δ j := sub_pos.mpr (G.increasing j (b j))
  have h := cartesianKuhnNodalGradientLp_inner o δ hδ 0 p.symm
    (G.cellValues f b p) (G.cellValues g b p)
  change inner ℝ (simplexNodalGradientLp (G.cell b p) (G.cellValues f b p))
    (simplexNodalGradientLp (G.cell b p) (G.cellValues g b p)) = _ at h
  rw [h, cartesianKuhnSimplex_volume, mul_sum, ← Equiv.sum_comp p]
  apply sum_congr rfl
  intro r _
  simp only [p.symm_apply_apply, cellValues, kuhnVertexIndex_succ_eq_axis]
  exact G.shift_term f g (G.cellIndex b) p r

/-- Actual Kuhn edge conductance of the stretched grid. -/
@[expose] def edgeCoefficient (a : Fin d → ℤ) (r : Fin d) : ℝ :=
  kuhnEdgeCoefficient r (fun j => G.width j (a j - 1))
    (fun j => G.width j (a j)) (G.width r (a r))

private theorem sum_edgeTerm (f g : CartesianInteriorIndex G.count → ℝ)
    (b : ∀ j, Fin (G.count j)) (r : Fin d) :
    (∑ p : Equiv.Perm (Fin d), G.edgeTerm f g (G.cellIndex b) p r) =
      G.edgeCoefficient (G.cellIndex b) r * G.jump f (G.cellIndex b) r *
        G.jump g (G.cellIndex b) r := by
  classical
  let a := G.cellIndex b
  let L := G.width r (a r)
  let n : ℝ := Fintype.card (Equiv.Perm (Fin d))
  let P (p : Equiv.Perm (Fin d)) := ∏ j ∈ univ.erase r,
    if p j < p r then G.width j (a j - 1) else G.width j (a j)
  have hL : L ≠ 0 := (sub_pos.mpr (G.increasing r (b r))).ne'
  have h (p : Equiv.Perm (Fin d)) :
      G.edgeTerm f g a p r = P p * (G.jump f a r * G.jump g a r / n / L) := by
    have hprod : (∏ j, G.width j (a j - if p j < p r then 1 else 0)) = L * P p := by
      rw [← mul_prod_erase univ _ (mem_univ r)]
      simp only [lt_self_iff_false, ite_false, sub_zero]
      congr 1
      apply prod_congr rfl
      intro j _
      split_ifs <;> simp
    change (∏ j, G.width j (a j - if p j < p r then 1 else 0)) / n *
      ((G.jump f a r / L) * (G.jump g a r / L)) = _
    rw [hprod]
    field_simp [hL]
  change (∑ p, G.edgeTerm f g a p r) = ((∑ p, P p) / n / L) * G.jump f a r * G.jump g a r
  simp_rw [h]
  rw [← sum_mul]
  ring

/-- Summing the physical cellwise gradients over the finite grid gives the exact
Kuhn edge conductance. Dirichlet data kill the transverse wraparound terms, including
when an edge lies completely on a boundary face. -/
theorem assembled_gradient_pairing (f g : CartesianInteriorIndex G.count → ℝ) :
    (∑ b : ∀ j, Fin (G.count j), ∑ p : Equiv.Perm (Fin d),
      inner ℝ (simplexNodalGradientLp (G.cell b p) (G.cellValues f b p))
        (simplexNodalGradientLp (G.cell b p) (G.cellValues g b p))) =
      ∑ b : ∀ j, Fin (G.count j), ∑ r : Fin d,
        G.edgeCoefficient (G.cellIndex b) r * G.jump f (G.cellIndex b) r *
          G.jump g (G.cellIndex b) r := by
  have hs (p : Equiv.Perm (Fin d)) :
      (∑ b : ∀ j, Fin (G.count j), ∑ r, G.edgeTerm f g
        (kuhnVertexIndex (G.cellIndex b) p.symm (p r).castSucc) p r) =
        ∑ b : ∀ j, Fin (G.count j), ∑ r : Fin d, G.edgeTerm f g (G.cellIndex b) p r := by
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun r _ => G.shift_sum f g p r
  simp_rw [G.cell_gradient_pairing]
  conv_lhs => rw [sum_comm]
  simp_rw [hs]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  exact sum_congr rfl fun r _ => G.sum_edgeTerm f g b r

end TensorGrid
end Papers.arxiv_2610_02983.StretchedCartesian
