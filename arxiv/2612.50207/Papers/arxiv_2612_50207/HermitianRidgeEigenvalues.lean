/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2612_50207.HermitianEigenvalueIncrement
import Mathlib.Tactic

/-! # Ordered eigenvalues of a finite ridge transform -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

/-- If A(G + yI) = G with G positive semidefinite and y > 0, its Hermitian
solution has eigenvalues s/(s+y) in the same order as the eigenvalues s of G.
All indices are retained, including zeros and repeated eigenvalues. -/
theorem hermitian_ridge_eigenvalues {r : ℕ} {A G : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (hG : G.PosSemidef) {y : ℝ} (hy : 0 < y)
    (hAG : A * (G + y • 1) = G) (i : Fin r) :
    hA.eigenvalues i = hG.isHermitian.eigenvalues i / (hG.isHermitian.eigenvalues i + y) := by
  classical
  obtain ⟨F,hF⟩ := exists_ordered_ordinary_basis hG.isHermitian
  obtain ⟨Q,hQ⟩ := exists_ordered_ordinary_basis hA
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
  have hn (k) : 0 ≤ F.root k := by
    rw [hF]
    simpa only [Matrix.IsHermitian.eigenvalues,e,Equiv.symm_apply_apply] using
      hG.eigenvalues_nonneg (e k)
  have hd k : 0 < F.root k+y := add_pos_of_nonneg_of_pos (hn k) hy
  have hmono : Antitone (fun k ↦ F.root k/(F.root k+y)) := by
    intro k l hkl
    apply (div_le_div_iff₀ (hd l) (hd k)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (F.decreasing hkl) hy.le]
  have heig (k) : A *ᵥ F.basis k = (F.root k/(F.root k+y)) • (1 *ᵥ F.basis k) := by
    have hs := F.eigen k
    rw [one_mulVec] at hs ⊢
    have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M *ᵥ F.basis k) hAG
    change (A*(G+y • 1)) *ᵥ F.basis k = G *ᵥ F.basis k at h
    rw [← mulVec_mulVec,add_mulVec,smul_mulVec,one_mulVec,hs,← add_smul,mulVec_smul] at h
    have h' := congrArg (fun v : Fin r → ℝ ↦ (F.root k+y)⁻¹ • v) h
    simpa only [smul_smul,inv_mul_cancel₀ (hd k).ne',one_smul,div_eq_mul_inv,
      mul_comm (F.root k+y)⁻¹ (F.root k)] using h'
  let D : OrderedPencilBasis A 1 :=
    ⟨F.metric_pos,F.basis,fun k ↦ F.root k/(F.root k+y),hmono,F.orth,heig⟩
  change hA.eigenvalues₀ (e.symm i) = hG.isHermitian.eigenvalues₀ (e.symm i) /
    (hG.isHermitian.eigenvalues₀ (e.symm i)+y)
  rw [← hQ,Q.root_eq D]
  change F.root (e.symm i)/(F.root (e.symm i)+y) = _
  rw [hF]

end Papers.arxiv_2612_50207
