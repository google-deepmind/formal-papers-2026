/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ReducedGaussianBulkRows
public import Papers.arxiv_2612_50207.RestoredLeadingRootLower
import Mathlib.Tactic

/-! # The reduced Gram matrix and leading root after both signal columns are removed -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix WithLp MeasureTheory ProbabilityTheory

variable {n p q : ℕ} {Ω : Type*}
local notation "I" => Fin (p+1) ⊕ Fin (q+1)
local notation "K" => Fin p ⊕ Fin q

/-- Centering the two reduced views is the same as centering the full data before rotation
and deleting the two first columns. The population mean may be nonzero. -/
theorem reducedBulk_analysisRows (R : Fin n → Ω → EuclideanSpace ℝ I) (μ : EuclideanSpace ℝ I)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (c : Bool) (ω : Ω) :
    fromCols (ccaAnalysisRows (reducedBulkXRow R μ A B) 0 c ω)
      (ccaAnalysisRows (reducedBulkYRow R μ A B) 0 c ω) =
      bulkRows (ccaAnalysisRows R μ c ω * frame A B) := by
  let D := rowData (fun i w ↦ R i w-μ) ω
  let W := bulkRows (D*frame A B)
  have hX : rowData (reducedBulkXRow R μ A B) ω = W.toCols₁ := rfl
  have hY : rowData (reducedBulkYRow R μ A B) ω = W.toCols₂ := rfl
  cases c with
  | false =>
    simpa only [ccaAnalysisRows, Bool.false_eq_true, ite_false, sub_zero, hX, hY] using
      (fromCols_toCols W)
  | true =>
    change fromCols (sampleCenter n * rowData _ ω) (sampleCenter n * rowData _ ω) =
      bulkRows ((sampleCenter n * rowData R ω) * frame A B)
    rw [hX, hY, ← mul_fromCols, fromCols_toCols, Matrix.mul_assoc]
    have hc : sampleCenter n * D = sampleCenter n * rowData R ω := by
      by_cases hn : n=0
      · subst n; ext i; exact i.elim0
      have hD : D = Matrix.of (fun i j ↦ rowData R ω i j + (-μ.ofLp) j) := by
        ext i j
        change (R i ω) j - μ j = (R i ω) j + -μ j
        ring
      rw [hD]
      exact sampleCenter_add_mean (Nat.pos_of_ne_zero hn) _ _
    change bulkRows (sampleCenter n * (D * frame A B)) = _
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]

/-- With divisor n the reduced Gram is exactly the rotated principal block of the full Gram. -/
theorem reducedBulk_analysisGram (R : Fin n → Ω → EuclideanSpace ℝ I) (μ : EuclideanSpace ℝ I)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (c : Bool) (ω : Ω) :
    let Z := ccaAnalysisRows R μ c ω
    let U := frame A B
    let k := Sum.map (Fin.succ : Fin p → Fin (p+1)) (Fin.succ : Fin q → Fin (q+1))
    bulkGram n (fromCols (ccaAnalysisRows (reducedBulkXRow R μ A B) 0 c ω)
      (ccaAnalysisRows (reducedBulkYRow R μ A B) 0 c ω)) =
      (Uᵀ*empiricalGram Z*U).submatrix k k := by
  intro Z U k
  rw [reducedBulk_analysisRows]
  change empiricalGram ((Z*U).submatrix id k) = _
  rw [empiricalGram_select_columns]
  congr 1
  simp only [empiricalGram, transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- For n=m+1 sample-centered rows, m unscaled contrasts give the same reduced Gram
when the divisor of the contrasts is kept at m+1. -/
theorem reducedBulk_centeredGram_contrasts {m : ℕ} {O : Matrix (Fin (m+1)) (Fin m) ℝ}
    (hO : IsCenteringContrast O) (R : Fin (m+1) → Ω → EuclideanSpace ℝ I)
    (μ : EuclideanSpace ℝ I) (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ)
    (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ) (ω : Ω) :
    let X := reducedBulkXRow R μ A B
    let Y := reducedBulkYRow R μ A B
    bulkGram (m+1) (fromCols (ccaAnalysisRows X 0 true ω) (ccaAnalysisRows Y 0 true ω)) =
      bulkGram (m+1) (Oᵀ*fromCols (rowData X ω) (rowData Y ω)) := by
  intro X Y
  change bulkGram (m+1) (fromCols (sampleCenter (m+1)*rowData X ω)
    (sampleCenter (m+1)*rowData Y ω)) = _
  rw [← mul_fromCols]
  exact congrArg ((↑(m+1:ℕ):ℝ)⁻¹ • ·) (hO.scatter_eq _)

/-- In the spherical Gaussian model the contrast rows of the joint reduced data are
independent standard Gaussian vectors, and their Gram with divisor m+1 is the actual
sample-centered reduced Gram. -/
theorem reducedBulk_centeredGram_independent_contrasts {m : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {O : Matrix (Fin (m+1)) (Fin m) ℝ}
    (hO : IsCenteringContrast O) (R : Fin (m+1) → Ω → EuclideanSpace ℝ I)
    (μ : EuclideanSpace ℝ I) (u : EuclideanSpace ℝ (Fin (p+1))) (v : EuclideanSpace ℝ (Fin (q+1)))
    (hu : ‖u‖=1) (hv : ‖v‖=1) (ρ : ℝ) (hρ : |ρ| < 1) (hi : iIndepFun R P)
    (hl : ∀ i, HasLaw (R i) (multivariateGaussian μ (covariance ρ u v)) P)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (hA : Aᵀ*A=1) (hB : Bᵀ*B=1) (ha : Aᵀ *ᵥ u = Pi.single 0 1) (hb : Bᵀ *ᵥ v = Pi.single 0 1) :
    let Z := fun ω ↦ Oᵀ * rowData (reducedBulkRow R μ A B) ω
    let V := fun i ω ↦ toLp 2 (Z ω i)
    (iIndepFun V P ∧ ∀ i, HasLaw (V i) (multivariateGaussian 0 1) P) ∧
      ∀ ω, bulkGram (m+1) (fromCols (ccaAnalysisRows (reducedBulkXRow R μ A B) 0 true ω)
        (ccaAnalysisRows (reducedBulkYRow R μ A B) 0 true ω)) = bulkGram (m+1) (Z ω) := by
  intro Z V
  obtain ⟨hind,hlaw⟩ := reducedBulkRow_gaussian R μ u v hu hv ρ hρ hi hl A B hA hB ha hb
  refine ⟨hO.independent_gaussianContrastRows _ 0 1 PosSemidef.one hind hlaw, ?_⟩
  intro ω
  rw [reducedBulk_centeredGram_contrasts hO R μ A B ω]
  have hW : fromCols (rowData (reducedBulkXRow R μ A B) ω) (rowData (reducedBulkYRow R μ A B) ω) =
      rowData (reducedBulkRow R μ A B) ω :=
    fromCols_toCols (bulkRows (rowData (fun i w ↦ R i w-μ) ω * frame A B))
  rw [hW]

/-- Positivity of the full pencil at its leading root passes to the rotated
principal block. This bounds every reduced root, with multiplicities. -/
theorem reducedBulk_root_le_full (R : Fin n → Ω → EuclideanSpace ℝ I) (μ : EuclideanSpace ℝ I)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (hA : Aᵀ*A=1) (hB : Bᵀ*B=1) (c : Bool) (ω : Ω)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (j : Fin (Fintype.card K)) :
    selectedRidgeRoot x y j (bulkGram n (fromCols (ccaAnalysisRows (reducedBulkXRow R μ A B) 0 c ω)
      (ccaAnalysisRows (reducedBulkYRow R μ A B) 0 c ω))) ≤
      selectedRidgeRoot x y ⟨0, by simp⟩ (empiricalGram (ccaAnalysisRows R μ c ω)) := by
  rw [reducedBulk_analysisRows]
  let W := ccaAnalysisRows R μ c ω
  let U := frame A B
  let i : Fin (Fintype.card I) := ⟨0, by simp⟩
  let t := selectedRidgeRoot x y i (empiricalGram W)
  have hfull : (bulkShiftedPencil n W x y t).PosSemidef := by
    apply (bulkShiftedPencil_posSemidef_iff _ _ hx hy _).mpr
    obtain ⟨F,hF,_⟩ := selectedRidgeBasis_spec (empiricalGram W) (empiricalGram_posSemidef _) hx hy
    intro k
    change selectedRidgeRoot x y k (empiricalGram W) ≤ selectedRidgeRoot x y i (empiricalGram W)
    rw [← hF k, ← hF i]
    exact F.decreasing (Nat.zero_le _)
  have hblocks : (empiricalShiftedBlocks W x y t U (order p q)).PosSemidef := by
    simpa only [empiricalShiftedBlocks, bulkShiftedPencil, bulkGram, empiricalGram,
      conjTranspose_eq_transpose_of_trivial] using
      (hfull.conjTranspose_mul_mul_same U).submatrix (order p q)
  have hnoise := hblocks.submatrix Sum.inr
  change (empiricalShiftedBlocks W x y t U (order p q)).toBlocks₂₂.PosSemidef at hnoise
  rw [empiricalShiftedBlocks_eq W W rfl A B hA hB, toBlocks_fromBlocks₂₂] at hnoise
  have heq : bulk n (W*U) = viewDesign n (bulkRows (W*U)) := by
    ext (a|a) (b|b) <;> rfl
  rw [heq] at hnoise
  apply (bulkShiftedPencil_posSemidef_iff n (bulkRows (W*U)) hx hy t).mp _ j
  unfold bulkShiftedPencil bulkGram
  rw [pencil_design]
  exact hnoise

end Papers.arxiv_2612_50207.SphericalDesign
