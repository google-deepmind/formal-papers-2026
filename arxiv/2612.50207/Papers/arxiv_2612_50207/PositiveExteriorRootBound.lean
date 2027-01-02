/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.LinearAlgebra.Matrix.SchurComplement

public import Papers.arxiv_2612_50207.SchurRootProbability
public import Papers.arxiv_2612_50207.SphericalPathCertificate
import Mathlib.Tactic

/-! # An exterior threshold above all full-sample ridge roots -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Filter MeasureTheory Set
open scoped Topology

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- A positive bulk block, a positive first Schur diagonal and a positive Schur
determinant put every full-sample root strictly below the threshold. -/
theorem sampleRidgeRoot_lt_of_positive_schur {n p q : ℕ} {κ : Type*} [Fintype κ]
    (Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (t : ℝ) (U : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (hU : IsUnit U)
    (e : Fin 2 ⊕ κ ≃ Fin p ⊕ Fin q) :
    let H := empiricalShiftedBlocks Z x y t U e
    let A := signalSchurComplement H
    H.toBlocks₂₂.PosDef → 0 < A 0 0 → 0 < A.det →
      ∀ j, selectedRidgeRoot x y j (empiricalGram Z) < t := by
  classical
  intro H A hb ha hd j
  let S := empiricalGram Z
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let C := ridgeCrossMatrix S
  have hS := (empiricalGram_posSemidef Z).isHermitian
  obtain ⟨F,hroot,_⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef Z) hx hy
  have hC : C.IsHermitian := by
    apply IsHermitian.ext
    intro a b
    cases a <;> cases b <;> first | exact hS.apply _ _ | simp [C, ridgeCrossMatrix]
  have hH : H.IsHermitian := by
    apply IsHermitian.submatrix
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul U ((F.metric_pos.isHermitian.smul
        (show IsSelfAdjoint t from rfl)).sub hC)
  have hcross : H.toBlocks₁₂ᴴ = H.toBlocks₂₁ := congrArg Matrix.toBlocks₂₁ hH.eq
  let D := H.toBlocks₂₂
  let V := H.toBlocks₁₂
  have hblock : fromBlocks H.toBlocks₁₁ V Vᴴ D = H := by
    rw [show Vᴴ = H.toBlocks₂₁ from hcross, fromBlocks_toBlocks]
  have hcomp : H.toBlocks₁₁ - V * D⁻¹ * Vᴴ = A := by rw [show Vᴴ = H.toBlocks₂₁ from hcross]; rfl
  have hA : A.IsHermitian := by
    rw [← hcomp, ← IsHermitian.fromBlocks₂₂ _ _ hb.isHermitian, hblock]
    exact hH
  have hsym : A 1 0 = A 0 1 := by simpa using hA.apply 0 1
  have htwo : (!![A 0 0,A 0 1;A 0 1,A 1 1] : Two) = A := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [hsym]
  have hpd : A.PosDef := htwo ▸ SphericalPath.symmetric_two_posDef _ _ _ ha
    (by simpa only [det_fin_two, hsym, sq] using hd)
  let := hb.isUnit.invertible
  have hpsd : H.PosSemidef := by
    rw [← hblock, PosDef.fromBlocks₂₂ _ _ hb, hcomp]
    exact hpd.posSemidef
  have hdet : H.det = D.det * A.det := by
    conv_lhs => rw [← fromBlocks_toBlocks H]
    simpa only [D, A, signalSchurComplement, invOf_eq_nonsing_inv] using
      det_fromBlocks₂₂ H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂
  have hdef := hpsd.posDef_iff_det_ne_zero.mpr (hdet.symm ▸ (mul_pos hb.det_pos hd).ne')
  have hcong : (Uᵀ * (t • B - C) * U).PosDef := by
    have hrec := hdef.submatrix e.symm.injective
    simpa [H, empiricalShiftedBlocks, submatrix_submatrix, B, C, S] using hrec
  have hshift : (t • B - C).PosDef := hU.posDef_star_left_conjugate_iff.mp (by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hcong)
  have hvec := hshift.dotProduct_mulVec_pos (F.basis.ne_zero j)
  rw [star_trivial, sub_mulVec, smul_mulVec, F.eigen, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, F.orth] at hvec
  simpa only [ite_true, smul_eq_mul, mul_one, sub_pos, hroot] using hvec

variable {p q : ℕ → ℕ} {κ Ω : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n) ⊕ Fin (q n)

/-- If the exterior signal Schur limit is positive definite, the probability
that any ordered full-sample root reaches the threshold tends to zero. -/
theorem HasExteriorSchurLimit.upper_tail_of_posDef {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {U : ∀ n, Matrix (J n) (J n) ℝ}
    {e : ∀ n, Fin 2 ⊕ κ n ≃ J n} {x y t : ℝ} {M : Two}
    (h : HasExteriorSchurLimit P Z U e x y t M) (hM : M.PosDef) (hU : ∀ n, IsUnit (U n))
    (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n ↦ P n {ω | ∃ j, t ≤ selectedRidgeRoot x y j (empiricalGram (Z n ω))})
      atTop (𝓝 0) := by
  let H n (ω : Ω n) := empiricalShiftedBlocks (Z n ω) x y t (U n) (e n)
  let A n (ω : Ω n) := signalSchurComplement (H n ω)
  let badB n := {ω | ¬ (H n ω).toBlocks₂₂.PosDef}
  let badA n := {ω | M 0 0 ≤ |A n ω 0 0 - M 0 0|}
  let badD n := {ω | M.det ≤ |(A n ω).det - M.det|}
  have hbulk : Tendsto (fun n ↦ P n (badB n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mp h.bulk
  have ha : Tendsto (fun n ↦ P n (badA n)) atTop (𝓝 0) := h.entries 0 0 _ hM.diag_pos
  have hd : Tendsto (fun n ↦ P n (badD n)) atTop (𝓝 0) :=
    det_two_tendsToZero_of_entries P A M h.entries _ hM.det_pos
  have hsum := hbulk.add (ha.add hd)
  simp only [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := badB n ∪ (badA n ∪ badD n)) ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
  rintro ω ⟨j,hj⟩
  by_contra hout
  have hb : (H n ω).toBlocks₂₂.PosDef := not_not.mp fun h ↦ hout (Or.inl h)
  have haa : |A n ω 0 0 - M 0 0| < M 0 0 := lt_of_not_ge fun h ↦ hout (Or.inr (Or.inl h))
  have hdd : |(A n ω).det - M.det| < M.det := lt_of_not_ge fun h ↦ hout (Or.inr (Or.inr h))
  exact hj.not_gt (sampleRidgeRoot_lt_of_positive_schur (Z n ω) hx hy t (U n) (hU n) (e n)
    hb (by linarith only [(abs_lt.mp haa).1]) (by linarith only [(abs_lt.mp hdd).1]) j)

end Papers.arxiv_2612_50207
