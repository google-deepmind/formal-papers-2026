/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LeadingResolventOrder
import Mathlib.Tactic

/-! # Order of a definite pencil at its leading root -/

@[expose] public section
namespace Papers.arxiv_2612_50207.OrderedPencilBasis

open Matrix Filter Set
open scoped Topology

variable {d : Type*} [Fintype d] {C B : Matrix d d ℝ}

private theorem basis_shift_energy (F : OrderedPencilBasis C B)
    (j : Fin (Fintype.card d)) (t : ℝ) :
    star (F.basis j) ⬝ᵥ ((t • B - C) *ᵥ F.basis j) = t - F.root j := by
  simp only [star_trivial, sub_mulVec, smul_mulVec, F.eigen, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, F.orth, ite_true, mul_one]

/-- The shifted pencil is positive definite exactly above its largest
generalized eigenvalue. No simplicity assumption is needed. -/
theorem shift_posDef_iff_leading_lt (F : OrderedPencilBasis C B)
    (dim : 0 < Fintype.card d) (t : ℝ) :
    (t • B - C).PosDef ↔ F.root ⟨0,dim⟩ < t := by
  classical
  constructor
  · intro h
    have hp := h.dotProduct_mulVec_pos (F.basis.ne_zero ⟨0,dim⟩)
    exact sub_pos.mp ((F.basis_shift_energy ⟨0,dim⟩ t) ▸ hp)
  · exact F.exterior_shift_posDef dim

/-- At the leading root the shifted pencil is already positive semidefinite.
Below it a leading eigenvector has strictly negative quadratic form. -/
theorem shift_posSemidef_iff_leading_le (F : OrderedPencilBasis C B)
    (dim : 0 < Fintype.card d) (t : ℝ) :
    (t • B - C).PosSemidef ↔ F.root ⟨0,dim⟩ ≤ t := by
  classical
  constructor
  · intro h
    have hp := h.dotProduct_mulVec_nonneg (F.basis ⟨0,dim⟩)
    exact sub_nonneg.mp ((F.basis_shift_energy ⟨0,dim⟩ t) ▸ hp)
  · intro h
    have hc : Continuous (fun s : ℝ ↦ s • B - C) := by fun_prop
    have hlim : Tendsto (fun s : ℝ ↦ s • B - C) (𝓝[>] t) (𝓝 (t • B - C)) :=
      (hc.tendsto t).mono_left nhdsWithin_le_nhds
    apply isClosed_setOfPred_posSemidef.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi t)] with s hs
    exact (F.exterior_shift_posDef dim (h.trans_lt hs)).posSemidef

/-- The shift at the leading eigenvalue is positive semidefinite and singular,
irrespective of the multiplicity of that eigenvalue. -/
theorem shift_at_leading_posSemidef_and_det_eq_zero [DecidableEq d] (F : OrderedPencilBasis C B)
    (dim : 0 < Fintype.card d) :
    let t := F.root ⟨0,dim⟩
    (t • B - C).PosSemidef ∧ (t • B - C).det = 0 := by
  intro t
  have h := (F.shift_posSemidef_iff_leading_le dim t).mpr le_rfl
  refine ⟨h,?_⟩
  by_contra hn
  exact (lt_irrefl t) ((F.shift_posDef_iff_leading_lt dim t).mp (h.posDef_iff_det_ne_zero.mpr hn))

end Papers.arxiv_2612_50207.OrderedPencilBasis
