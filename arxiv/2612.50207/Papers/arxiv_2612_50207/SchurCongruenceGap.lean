/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PencilSecondRootBound
public import Papers.arxiv_2612_50207.PencilLeadingCertificate
public import Papers.arxiv_2612_50207.PenaltyRootPerturbation
import Mathlib.Tactic

/-! # The two least eigenvalues after a bounded change of coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "N" => Fintype.card d

-- Reversing the Hermitian eigenbasis makes its least two eigenvalues accessible
-- to the variational results for the two largest roots of the negative matrix.
private theorem negative_ordered_basis (K : Matrix d d ℝ) (hK : K.IsHermitian) :
    ∃ F : OrderedPencilBasis (-K) 1, ∀ i, F.root i = -hK.eigenvalues₀ i.rev := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin N)
  let b := (hK.eigenvectorBasis.reindex e.symm).reindex Fin.revPerm
  let B := b.toBasis.map (WithLp.linearEquiv 2 ℝ (d → ℝ))
  have he (i : Fin N) : K *ᵥ B i = hK.eigenvalues₀ i.rev • B i := by
    change K *ᵥ (b i).ofLp = hK.eigenvalues₀ i.rev • (b i).ofLp
    simp only [b, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      Equiv.symm_symm]
    simpa only [IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] using
      hK.mulVec_eigenvectorBasis (e i.rev)
  refine ⟨⟨PosDef.one, B, fun i ↦ -hK.eigenvalues₀ i.rev,
    fun _ _ hij ↦ neg_le_neg (hK.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)), ?_, ?_⟩,
    fun _ ↦ rfl⟩
  · intro i j
    rw [one_mulVec]
    change (b i).ofLp ⬝ᵥ (b j).ofLp = _
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, @eq_comm _ j i] using
      (orthonormal_iff_ite.mp b.orthonormal j i)
  · intro i
    rw [neg_mulVec, one_mulVec, he, neg_smul]

/-- Relative to a positive semidefinite reference with a one-dimensional kernel
and lower bound `c` on its orthogonal complement, an invertible congruence costs
at most a factor `H²` in the second eigenvalue. An operator norm error `E` then
moves either of the two lowest eigenvalues by at most `E`. -/
theorem schur_congruence_low_eigenvalues (K D L : Matrix d d ℝ) (hK : K.IsHermitian)
    (hD : D.PosSemidef) (dim : 2 ≤ Fintype.card d) {H c E : ℝ}
    (hH : 0 < H) (hc : 0 ≤ c) (hL : IsUnit L) (hInv : ‖L⁻¹‖ ≤ H)
    (hErr : ‖K - L * D * Lᵀ‖ ≤ E) (u : d → ℝ) (hu : u ≠ 0) (hker : D *ᵥ u = 0)
    (hgap : ∀ z, u ⬝ᵥ z = 0 → c * (z ⬝ᵥ z) ≤ z ⬝ᵥ (D *ᵥ z)) :
    |hK.eigenvalues₀ ⟨N-1, by omega⟩| ≤ E ∧ c/H^2 - E ≤ hK.eigenvalues₀ ⟨N-2, by omega⟩ := by
  classical
  let A := L * D * Lᵀ
  have hA : A.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same L
  let G := OrderedPencilBasis.ofPosDef (-A) 1 hA.isHermitian.neg PosDef.one
  let i := (0 : Fin 2).castLE dim
  let j := (1 : Fin 2).castLE dim
  have hdet := L.isUnit_iff_isUnit_det.mp hL
  have hleft (v : d → ℝ) : L⁻¹ᵀ *ᵥ (Lᵀ *ᵥ v) = v := by
    rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv L hdet, transpose_one, one_mulVec]
  have hright (v : d → ℝ) : Lᵀ *ᵥ (L⁻¹ᵀ *ᵥ v) = v := by
    rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul L hdet, transpose_one, one_mulVec]
  have hzero : G.root i = 0 := by
    apply G.leading_root_eq_of_posSemidef (by omega) (w := L⁻¹ᵀ *ᵥ u)
    · simpa using hA
    · intro h
      exact hu (by rw [← hright u, h, mulVec_zero])
    · simp only [A, neg_mulVec, ← mulVec_mulVec, hright, hker, mulVec_zero, neg_zero, zero_smul]
  have hs : G.root j ≤ -(c / H^2) := by
    apply G.second_root_le_of_orthogonal dim (L *ᵥ u)
    intro v hv horth
    let z := Lᵀ *ᵥ v
    have hz : u ⬝ᵥ z = 0 :=
      (dotProduct_transpose_mulVec L u v).trans ((dotProduct_comm v _).trans horth)
    have htr : ‖L⁻¹ᵀ‖ = ‖L⁻¹‖ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose (L⁻¹)
    have hn : ‖toLp 2 v‖ ≤ H * ‖toLp 2 z‖ := by
      calc
        _ = ‖toLp 2 (L⁻¹ᵀ *ᵥ z)‖ := congrArg (fun w ↦ ‖toLp 2 w‖) (hleft v).symm
        _ ≤ ‖L⁻¹ᵀ‖ * ‖toLp 2 z‖ := L⁻¹ᵀ.l2_opNorm_mulVec (toLp 2 z)
        _ ≤ H * ‖toLp 2 z‖ := mul_le_mul_of_nonneg_right (htr.le.trans hInv) (norm_nonneg _)
    have hsq : v ⬝ᵥ v ≤ H^2 * (z ⬝ᵥ z) := by
      rw [dot_self_eq_normSq, dot_self_eq_normSq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hvv : 0 < v ⬝ᵥ v := by
      rw [dot_self_eq_normSq]
      exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hv (congrArg ofLp h))
    have hb : (c/H^2) * (v ⬝ᵥ v) ≤ z ⬝ᵥ (D *ᵥ z) := calc
      _ ≤ (c/H^2) * (H^2 * (z ⬝ᵥ z)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = c * (z ⬝ᵥ z) := by field_simp
      _ ≤ _ := hgap z hz
    have hform : v ⬝ᵥ (A *ᵥ v) = z ⬝ᵥ (D *ᵥ z) := by
      simp only [A, ← mulVec_mulVec]
      exact (dotProduct_transpose_mulVec L (D *ᵥ z) v).symm.trans (dotProduct_comm _ _)
    rw [generalizedRayleighQuotient, one_mulVec, neg_mulVec, dotProduct_neg, div_le_iff₀ hvv,
      hform, neg_mul]
    exact neg_le_neg hb
  obtain ⟨F, hF⟩ := negative_ordered_basis K hK
  have hweyl (k : Fin N) : |F.root k - G.root k| ≤ E :=
    (F.root_sub_le_opNorm G k).trans (by simpa only [neg_sub_neg, norm_sub_rev A K] using hErr)
  have hfirst := hweyl i
  rw [hzero, sub_zero, hF, abs_neg] at hfirst
  have hsecond := (abs_le.mp (hweyl j)).2
  rw [hF] at hsecond
  refine ⟨hfirst, ?_⟩
  change c/H^2 - E ≤ hK.eigenvalues₀ j.rev
  linarith only [hsecond, hs]

end Papers.arxiv_2612_50207
