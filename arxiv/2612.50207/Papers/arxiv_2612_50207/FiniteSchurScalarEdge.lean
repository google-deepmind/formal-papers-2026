/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteScalarEdge
public import Papers.arxiv_2612_50207.RidgeHatContraction
import Mathlib.Tactic

/-! # The finite scalar edge for the ridge Schur matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Set
open scoped MatrixOrder

/-- For the signed weights in Proposition C.2 the scalar equation has a unique
solution before the first pole. Throughout this interval its solutions are exactly
the stationary points of the inverse Stieltjes transform, and its curvature at
each such point is strictly negative. The maximum of the finite list may be tied. -/
theorem finiteSchurEdge_unique_before_pole {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (h : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (htop : t < Real.sqrt (⨆ j, h j)) :
    let r := fun j ↦ t-h j/t
    let γ := (p:ℝ)/n
    let U := Ioo 0 (t/((⨆ j, h j)-t^2))
    (∃! u : ℝ, u ∈ U ∧ finiteEdgeEquation r u = γ) ∧
    ∀ u ∈ U, (deriv (finiteEdgeMap γ r) u = 0 ↔ finiteEdgeEquation r u = γ) ∧
      (finiteEdgeEquation r u = γ → deriv (deriv (finiteEdgeMap γ r)) u < 0) := by
  intro r γ U
  let H := ⨆ j, h j
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨k,hk⟩ : ∃ k, h k = H := exists_eq_ciSup_of_finite
  have hmax (j : Fin n) : h j ≤ h k := by
    rw [hk]
    exact le_ciSup (finite_range h).bddAbove j
  have hmin (j : Fin n) : r k ≤ r j := sub_le_sub_left (div_le_div_of_nonneg_right (hmax j) ht.le) t
  have hsq : t^2 < H := (Real.lt_sqrt ht.le).mp htop
  have hneg : r k < 0 := by
    change t-h k/t < 0
    rw [hk,sub_neg,lt_div_iff₀ ht]
    simpa only [sq] using hsq
  have hpol : -(r k)⁻¹ = t/(H-t^2) := by
    change -(t-h k/t)⁻¹ = _
    rw [hk,show t-H/t = (t^2-H)/t by field_simp [ht.ne'],inv_div, ← div_neg,neg_sub]
  have hU : U = Ioo 0 (-(r k)⁻¹) := by rw [hpol]
  have hγ : 0 < γ := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hn)
  rw [hU]
  refine ⟨finiteEdgeEquation_unique_before_pole r k hmin hneg hγ,?_⟩
  intro u hu
  have hden := finiteEdge_denominator_pos r k hmin hneg hu.1.le hu.2
  exact ⟨finiteEdgeMap_stationary_iff γ r hu.1.ne' (fun j ↦ (hden j).ne'),
    finiteEdgeMap_curvature_neg γ r hu.1 hden ⟨k,hneg⟩⟩

/-- Application to the sample ridge hat spectrum for any observed design.
The matrix can contain raw or sample-centered rows. In both cases the ridge
hat matrix and the scalar transform use the original divisor n. -/
theorem ridgeHat_finiteSchurEdge {n p q : ℕ} (hn : 0 < n) (hp : 0 < p)
    (Y : Matrix (Fin n) (Fin q) ℝ) {y : ℝ} (hy : 0 < y) :
    let h := (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).isHermitian.eigenvalues
    ∀ t : ℝ, 0 < t → t < Real.sqrt (⨆ j, h j) →
      let r := fun j ↦ t-h j/t
      let γ := (p:ℝ)/n
      let U := Ioo 0 (t/((⨆ j, h j)-t^2))
      (∃! u : ℝ, u ∈ U ∧ deriv (finiteEdgeMap γ r) u = 0) ∧
      ∀ u ∈ U, deriv (finiteEdgeMap γ r) u = 0 → deriv (deriv (finiteEdgeMap γ r)) u < 0 := by
  intro h t ht htop r γ U
  obtain ⟨⟨a,ha,unique⟩,hd⟩ := finiteSchurEdge_unique_before_pole hn hp h ht htop
  constructor
  · refine ⟨a,⟨ha.1,((hd a ha.1).1).mpr ha.2⟩,?_⟩
    intro b hb
    exact unique b ⟨hb.1,((hd b hb.1).1).mp hb.2⟩
  · exact fun u hu hz ↦ (hd u hu).2 ((hd u hu).1.mp hz)

end Papers.arxiv_2612_50207
