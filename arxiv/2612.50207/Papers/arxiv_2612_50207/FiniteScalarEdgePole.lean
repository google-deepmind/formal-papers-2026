/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteScalarEdgeCalculus
import Mathlib.Tactic

/-! # Divergence of the finite edge equation at a pole -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set
open scoped Topology

private theorem positive_left_of_pole {a u : ℝ} (ha : a < 0) (hu : u < -a⁻¹) :
    0 < 1 + u*a := by
  have h := mul_lt_mul_of_neg_right hu ha
  rw [neg_mul, inv_mul_cancel₀ ha.ne] at h
  linarith

/-- To the left of the pole associated with the smallest negative atom, every
denominator in the finite edge equation is positive. -/
theorem finiteEdge_denominator_pos {n : ℕ} (r : Fin n → ℝ) (k : Fin n)
    (hmin : ∀ j, r k ≤ r j) (hneg : r k < 0) {u : ℝ} (hu : 0 ≤ u) (hu' : u < -(r k)⁻¹)
    (j : Fin n) : 0 < 1 + u*r j :=
  (positive_left_of_pole hneg hu').trans_le
    (add_le_add_right (mul_le_mul_of_nonneg_left (hmin j) hu) 1)

/-- One nonzero summand suffices for divergence on approach to its pole from the left.
This applies in particular at the first positive pole. -/
theorem finiteEdgeEquation_tendsto_firstPole {n : ℕ} (r : Fin n → ℝ) (k : Fin n)
    (hneg : r k < 0) : Tendsto (finiteEdgeEquation r) (𝓝[<] (-(r k)⁻¹)) atTop := by
  let p := -(r k)⁻¹
  let d := fun u : ℝ ↦ 1 + u * r k
  have hd (u : ℝ) (hu : u < p) : 0 < d u := positive_left_of_pole hneg hu
  have hd₀ : Tendsto d (𝓝[<] p) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    swap
    · filter_upwards [self_mem_nhdsWithin] with u hu using hd u hu
    have hc : Continuous d := continuous_const.add (continuous_id.mul continuous_const)
    have he : d p = 0 := by simp [d,p,hneg.ne]
    rw [← he]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hinv := tendsto_inv_nhdsGT_zero.comp hd₀
  have hlarge : Tendsto (fun u ↦ (d u)⁻¹ - 1) (𝓝[<] p) atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hinv.eventually_ge_atTop (M+1)] with u hu
    change M+1 ≤ (d u)⁻¹ at hu
    linarith
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hg := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hlarge).const_mul_atTop
    (inv_pos.mpr hn)
  apply tendsto_atTop_mono' _ _ hg
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hne := (hd u hu).ne'
  have he : (d u)⁻¹ - 1 = -(u*r k/d u) := by
    field_simp [hne]
    dsimp [d]
    ring
  change (n:ℝ)⁻¹ * ((d u)⁻¹-1)^2 ≤ (n:ℝ)⁻¹ * ∑ j, (u*r j/(1+u*r j))^2
  rw [he, neg_sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u*r j/(1+u*r j))) (Finset.mem_univ k))
    (inv_nonneg.mpr hn.le)

end Papers.arxiv_2612_50207
