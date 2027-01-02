/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CutoffSmoothedTrace
public import Papers.arxiv_2612_50207.SelectedEdgeTruncation
public import Papers.arxiv_2612_50207.TwoSchurOrderNorm
import Mathlib.Tactic

/-! # Removing a fixed cutoff from the empirical smoothed trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign
open scoped MatrixOrder Matrix.Norms.L2Operator BoundedContinuousFunction

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The full smoothed trace with the negative sign in (sm-trace). -/
noncomputable def smoothedRidgeTrace (n : ℕ) (S : Matrix I I ℝ) (x y η t : ℝ) : Two :=
  -ridgeMatrixTraceTest n S x y (fun z ↦ smoothedInverseWeight η (t-z))

/-- If the leading root lies below `e+τ`, the modes removed by the cutoff are within
`3*τ` of that root. At every exterior level, their positive semidefinite contribution is
bounded above in the Löwner order by the corresponding edge tail, including at ties. -/
theorem smoothedRidgeTrace_sub_cutoff_le (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ)
    (dim : 0 < Fintype.card I) (hS : S.PosSemidef) (hx : 0 < x) (hy : 0 < y)
    {e τ η t B : ℝ} (hτ : 0 < τ) (hse : selectedRidgeRoot x y ⟨0,dim⟩ S ≤ e+τ)
    (ht : selectedRidgeRoot x y ⟨0,dim⟩ S ≤ t)
    (htail : HasUniformEdgeTruncation n S x y dim (3*τ) η B) :
    ‖smoothedRidgeTrace n S x y η t -
      cutoffSmoothedRidgeTrace n S x y (fixedEdgeCutoff e τ) η t‖ ≤ B := by
  classical
  obtain ⟨F,hd,hw⟩ := selectedRidgeBasis_spec S hS hx hy
  let d := fun i ↦ selectedRidgeRoot x y i S
  let s := d ⟨0,dim⟩
  let V := fun i ↦ edgeModeWeight S (selectedRidgeDirection x y i S)
  let k := fun i ↦ smoothedInverseWeight η (t-d i)
  let χ := fixedEdgeCutoff e τ
  let a := fun i ↦ (1 - χ (d i)) * k i
  let c := fun i ↦ if s-d i ≤ 3*τ then k i else 0
  let Z := fun (v : Fin (Fintype.card I) → ℝ) ↦ (n:ℝ)⁻¹ • ∑ i, v i • V i
  have hV (i) : 0 ≤ V i := by
    simpa only [V,hw] using (ordered_edgeModeWeight_bounds hS hx.le hy.le F i).1.nonneg
  have hmono {v v' : Fin (Fintype.card I) → ℝ} (h : ∀ i, v i ≤ v' i) : Z v ≤ Z v' := by
    apply smul_le_smul_of_nonneg_left _ (by positivity : 0 ≤ (n:ℝ)⁻¹)
    exact Finset.sum_le_sum fun i _ ↦ smul_le_smul_of_nonneg_right (h i) (hV i)
  have hk (i) : 0 ≤ k i := by
    have his := F.decreasing (show (⟨0,dim⟩ : Fin _) ≤ i from Nat.zero_le _)
    simp only [hd] at his
    exact div_nonneg (sub_nonneg.mpr (his.trans ht)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨hχ,hleft,_⟩ := fixedEdgeCutoff_spec e hτ
  have ha : 0 ≤ Z a := by
    have h := hmono (v := fun _ ↦ 0) (v' := a)
      (fun i ↦ mul_nonneg (sub_nonneg.mpr (hχ _).2) (hk i))
    simpa [Z] using h
  have hac : Z a ≤ Z c := by
    apply hmono
    intro i
    by_cases hi : s-d i ≤ 3*τ
    · simpa only [a,c,ite_eq_left hi,one_mul] using
        mul_le_mul_of_nonneg_right (sub_le_self 1 (hχ (d i)).1) (hk i)
    · have hs : s ≤ e+τ := hse
      have hχi : χ (d i) = 1 := hleft _ (by linarith)
      simp only [a,c,ite_eq_right hi,hχi,sub_self,zero_mul,le_refl]
  have hZc : Z c = smoothedEdgeTail n d V s (3*τ) η t := by
    unfold Z smoothedEdgeTail
    rw [Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : s-d i ≤ 3*τ
    · simp only [c,k,ite_eq_left hi]
    · simp only [c,ite_eq_right hi,zero_smul]
  have hB : ‖Z c‖ ≤ B := by
    rw [hZc]
    have hroot : F.root = d := funext hd
    simpa only [hroot,hw,s,V] using htail F t (by simpa only [hd] using ht)
  have hnorm : ‖Z a‖ ≤ B := by
    have hzero : ‖(0:Two)-0‖ ≤ B := by
      simpa only [sub_zero,norm_zero] using (norm_nonneg (Z c)).trans hB
    have h := two_norm_sub_le_of_bracket (A := 0) (M := 0) isHermitian_zero
      ha.posSemidef.isHermitian (ha.trans hac).posSemidef.isHermitian isHermitian_zero
      ha hac hzero (by simpa only [sub_zero] using hB)
    simpa only [sub_zero] using h
  have heq : -(smoothedRidgeTrace n S x y η t -
      cutoffSmoothedRidgeTrace n S x y χ η t) = Z a := by
    let v := fun i ↦ χ (d i) * k i
    change -(-Z k - -(Z v)) = Z a
    rw [neg_sub_neg,neg_sub]
    simp only [Z,← smul_sub,← Finset.sum_sub_distrib]
    apply congrArg ((n:ℝ)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_smul]
    apply congrArg (· • V i)
    dsimp only [a,v]
    ring
  rwa [← norm_neg,heq]

end Papers.arxiv_2612_50207
