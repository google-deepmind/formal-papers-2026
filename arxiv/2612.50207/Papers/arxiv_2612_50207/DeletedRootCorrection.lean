/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TraceCorrection
import Mathlib.Tactic

/-! # The row correction evaluated at the deleted root (Appendix B.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory Filter Real Set
open scoped Matrix.Norms.L2Operator Topology

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation:max "Tail" dim:arg => {j : Fin N // j ≠ Fin.castLE dim (0 : Fin 2)}
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "design" r => viewData (observationColumns r) id

/-- Reciprocals of the shifted nonleading roots in spectral coordinates. -/
noncomputable def reducedDiagonalAt {J : Type*} [DecidableEq J] (d : J → ℝ) (t : ℝ) :=
  diagonal (fun j ↦ (d j - t)⁻¹)

/-- The full nonleading spectral expansion R(t), with the argument t left free. -/
noncomputable def reducedRidgeInverseAt (dim : 2 ≤ N) (x y : ℝ) (S : Matrix I I ℝ)
    (t : ℝ) : Matrix I I ℝ :=
  let W := nonleadingColumns (d := I) (fun j ↦ selectedRidgeDirection x y j S) ((0 : Fin 2).castLE dim)
  W * reducedDiagonalAt (fun j : Tail dim ↦ selectedRidgeRoot x y j.val S) t * Wᵀ

theorem reducedRidgeInverseAt_entry (dim : 2 ≤ N) (x y : ℝ) (S : Matrix I I ℝ) (t : ℝ) (a b : I) :
    reducedRidgeInverseAt dim x y S t a b = ∑ j : Tail dim,
      selectedRidgeDirection x y j.val S a * selectedRidgeDirection x y j.val S b /
        (selectedRidgeRoot x y j.val S - t) := by
  unfold reducedRidgeInverseAt
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [reducedDiagonalAt, mul_diagonal, transpose_apply, nonleadingColumns, div_eq_mul_inv]
  ring

/-- The factor inside the inverse in eq:exactq. Both R and E use the argument t. -/
noncomputable def rowCorrectionAt (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) (t : ℝ) : Two :=
  let V := projectedDeletion dim x y Z i
  1 + Vᵀ * reducedDiagonalAt (fun j : Tail dim ↦ selectedRidgeRoot x y j.val (empiricalGram Z)) t *
    V * deletionScoreMatrix t

theorem rowCorrectionAt_eq_sandwich (dim : 2 ≤ N) (x y : ℝ) (Z : Matrix (Fin n) I ℝ)
    (i : Fin n) (t : ℝ) :
    let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
    rowCorrectionAt dim x y Z i t =
      1 + Uᵀ * reducedRidgeInverseAt dim x y (empiricalGram Z) t * U * deletionScoreMatrix t := by
  simp only [rowCorrectionAt, projectedDeletion, reducedRidgeInverseAt, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

private theorem poles_below_full_root (dim : 2 ≤ N) {x y g : ℝ} (hx : 0 < x) (hy : 0 < y)
    (S : Matrix I I ℝ) (hS : S.PosSemidef) (hgap : g ≤ leadingRidgeGap dim x y S) (j : Tail dim) :
    g ≤ selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S - selectedRidgeRoot x y j.val S := by
  obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec S hS hx hy
  let l := (1 : Fin 2).castLE dim
  have hj : l ≤ j.val := by
    change 1 ≤ j.val.val
    by_contra! h
    exact j.property (Fin.ext (by change j.val.val = 0; omega))
  have hd := F.decreasing hj
  rw [hr,hr] at hd
  exact hgap.trans (sub_le_sub_left hd _)

theorem rowCorrectionAt_full_root (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) (hg : 0 < leadingRidgeGap dim x y (empiricalGram Z)) :
    let s := selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram Z)
    rowCorrectionAt dim x y Z i s = rowCorrectionMatrix dim x y Z i := by
  intro s
  let d := fun j : Tail dim ↦ selectedRidgeRoot x y j.val (empiricalGram Z)
  have h (j : Tail dim) : d j - s ≠ 0 :=
    (sub_neg.mpr (sub_pos.mp (hg.trans_le (poles_below_full_root dim hx hy _
      (empiricalGram_posSemidef Z) le_rfl j)))).ne
  have hD : (diagonal (fun j ↦ d j - s))⁻¹ = reducedDiagonalAt d s := by
    apply inv_eq_right_inv
    rw [reducedDiagonalAt, diagonal_mul_diagonal]
    simp only [fun j ↦ mul_inv_cancel₀ (h j),diagonal_one]
  let V := projectedDeletion dim x y Z i
  exact congrArg (fun D' ↦ 1 + Vᵀ * D' * V * deletionScoreMatrix s) hD.symm

private theorem weight_bounds {J : Type*} [Fintype J] [DecidableEq J] (d : J → ℝ)
    {s t γ : ℝ} (hγ : 0 < γ) (hs : ∀ j, γ ≤ s-d j) (ht : ∀ j, γ ≤ t-d j) :
    ‖reducedDiagonalAt d t‖ ≤ γ⁻¹ ∧ ‖reducedDiagonalAt d s - reducedDiagonalAt d t‖ ≤ γ⁻¹^2*|t-s| := by
  have hi (u : ℝ) (hu : ∀ j, γ ≤ u-d j) (j : J) : |(d j-u)⁻¹| ≤ γ⁻¹ := by
    rw [abs_inv, abs_of_neg (by linarith only [hγ,hu j]), neg_sub]
    exact inv_anti₀ hγ (hu j)
  constructor
  · rw [reducedDiagonalAt,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by positivity)]
    exact hi t ht
  · rw [reducedDiagonalAt,reducedDiagonalAt,diagonal_sub,l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    change |(d j-s)⁻¹-(d j-t)⁻¹| ≤ _
    rw [inv_sub_inv' (by linarith only [hγ,hs j]) (by linarith only [hγ,ht j]),
      abs_mul,abs_mul,show d j-t-(d j-s) = -(t-s) by ring,abs_neg]
    calc
      _ ≤ (γ⁻¹ * |t-s|) * γ⁻¹ := by gcongr <;> first | exact hi s hs j | exact hi t ht j
      _ = _ := by ring

private theorem contraction_sandwich {J : Type*} [Fintype J] [DecidableEq J] (V : Matrix J (Fin 2) ℝ)
    (hV : ‖V‖ ≤ 1) (D : Matrix J J ℝ) : ‖Vᵀ*D*V‖ ≤ ‖D‖ := by
  have ht : ‖Vᵀ‖ ≤ 1 := by
    simpa only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using hV
  have h := (l2_opNorm_mul Vᵀ D).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg D))
  simpa only [one_mul,mul_one] using (l2_opNorm_mul (Vᵀ*D) V).trans
    (mul_le_mul h hV (norm_nonneg _) (by positivity))

/-- A gap of γ from every nonleading pole throughout the interval gives one Lipschitz
bound for the whole factor, including the change of E. -/
theorem rowCorrectionAt_sub_bound (dim : 2 ≤ N) {x y s t γ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) (hγ : 0 < γ) (hsroot : |s| ≤ 1)
    (hs : ∀ j : Tail dim, γ ≤ s-selectedRidgeRoot x y j.val (empiricalGram Z))
    (ht : ∀ j : Tail dim, γ ≤ t-selectedRidgeRoot x y j.val (empiricalGram Z)) :
    ‖rowCorrectionAt dim x y Z i s - rowCorrectionAt dim x y Z i t‖ ≤
      (2*γ⁻¹^2+γ⁻¹)*|t-s| := by
  let d := fun j : Tail dim ↦ selectedRidgeRoot x y j.val (empiricalGram Z)
  let V := projectedDeletion dim x y Z i
  let G := fun u ↦ Vᵀ * reducedDiagonalAt d u * V
  let E := deletionScoreMatrix
  have hv := projectedDeletion_opNorm_le_one dim hx hy Z i
  obtain ⟨hw,hd⟩ := weight_bounds d hγ hs ht
  have hG := (contraction_sandwich V hv _).trans hw
  have hdiff : ‖G s-G t‖ ≤ γ⁻¹^2*|t-s| := by
    rw [show G s-G t = Vᵀ*(reducedDiagonalAt d s-reducedDiagonalAt d t)*V by
      simp only [G,Matrix.mul_sub,Matrix.sub_mul]]
    exact (contraction_sandwich V hv _).trans hd
  have hE : ‖E s‖ ≤ 2 := by rw [show E s = deletionScoreMatrix s from rfl,deletionScoreMatrix_opNorm]; linarith
  have he : ‖E s-E t‖ = |t-s| := by
    have heq : E s-E t = (s-t) • (1 : Two) := by
      simp only [E,deletionScoreMatrix,sub_smul]
      abel
    rw [heq,norm_smul,Real.norm_eq_abs,norm_one,mul_one,abs_sub_comm]
  have heq : rowCorrectionAt dim x y Z i s - rowCorrectionAt dim x y Z i t =
      (G s-G t)*E s + G t*(E s-E t) := by
    change (1+G s*E s)-(1+G t*E t) = _
    simp only [Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  have h₁ := (l2_opNorm_mul (G s-G t) (E s)).trans
    (mul_le_mul hdiff hE (norm_nonneg _) (by positivity))
  have h₂ := (l2_opNorm_mul (G t) (E s-E t)).trans
    (mul_le_mul hG he.le (norm_nonneg _) (by positivity))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The largest root of the one-row-deleted pencil. Its Gram retains divisor n. -/
noncomputable def deletedLeadingRoot (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) : ℝ :=
  selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (leaveOneOutGram Z i)

/-- The matrix inverted to obtain the exact row correction in eq:exactq. -/
noncomputable def deletedRootCorrectionMatrix (dim : 2 ≤ N) (x y : ℝ) (Z : Matrix (Fin n) I ℝ) (i : Fin n) :=
  rowCorrectionAt dim x y Z i (deletedLeadingRoot dim x y Z i)

/-- Joint success in eq:exactq: all spectral denominators have a margin, the
ordinary inverses exist, and a single trace correction works for every row. -/
def exactDeletedCorrectionBounds (dim : 2 ≤ N) (x y γ B ε η : ℝ)
    (r : Fin n → EuclideanSpace ℝ I) : Prop :=
  let Z := design r
  let T := traceCorrectionMatrix dim x y Z
  IsUnit T ∧ ‖T⁻¹‖ ≤ B ∧ ∀ i : Fin n,
    (∀ j : Tail dim, γ ≤ deletedLeadingRoot dim x y Z i -
      selectedRidgeRoot x y j.val (empiricalGram Z)) ∧
    IsUnit (deletedRootCorrectionMatrix dim x y Z i) ∧ IsUnit (rowCorrectionMatrix dim x y Z i) ∧
    ‖(deletedRootCorrectionMatrix dim x y Z i)⁻¹-(rowCorrectionMatrix dim x y Z i)⁻¹‖ ≤ η ∧
    ‖(deletedRootCorrectionMatrix dim x y Z i)⁻¹-T⁻¹‖ ≤ ε

/-- Moving from the full root to the deleted root costs at most a constant times
the root movement. This bound holds simultaneously with the trace approximation. -/
theorem exactDeletedCorrectionBounds_of_root_change (dim : 2 ≤ N) {x y g B ε δ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) (r : Fin n → EuclideanSpace ℝ I)
    (hgap : g ≤ leadingRidgeGap dim x y (empiricalGram (design r)))
    (htrace : traceCorrectionBounds dim x y B ε r)
    (hroot : ¬ topTwoRootChangeExceeds dim x y δ r) (hδ : δ ≤ g/2) (hε : ε ≤ 1) :
    let H := 2*(g/2)⁻¹^2+(g/2)⁻¹
    (B+1)*(H*δ) ≤ 1/2 →
      exactDeletedCorrectionBounds dim x y (g/2) B (2*(B+1)^2*(H*δ)+ε) (2*(B+1)^2*(H*δ)) r := by
  intro H hsmall
  let Z := design r
  let S := empiricalGram Z
  let k := (0 : Fin 2).castLE dim
  let s := selectedRidgeRoot x y k S
  let T := traceCorrectionMatrix dim x y Z
  obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef Z) hx hy
  have hsroot : |s| ≤ 1 := by
    have h := (isRidgeRoot_iff_exists_ordered_root S F).2 ⟨k,rfl⟩
    change |selectedRidgeRoot x y k S| ≤ 1
    rw [← hr k]
    exact abs_le.mpr (ridgeRoot_mem_Icc S (empiricalGram_posSemidef Z) hx hy h)
  refine ⟨htrace.1,htrace.2.1,?_⟩
  intro i
  let Q := rowCorrectionMatrix dim x y Z i
  let t := deletedLeadingRoot dim x y Z i
  let A := rowCorrectionAt dim x y Z i t
  have hmove : |t-s| ≤ δ := le_of_not_gt fun bad ↦ hroot ⟨i,0,bad⟩
  have hs (j : Tail dim) := poles_below_full_root dim hx hy S (empiricalGram_posSemidef Z) hgap j
  have ht (j : Tail dim) : g/2 ≤ t-selectedRidgeRoot x y j.val S := by
    have hj : g ≤ s-selectedRidgeRoot x y j.val S := hs j
    linarith only [hj,(abs_le.mp hmove).1,hδ]
  have hshift := rowCorrectionAt_sub_bound dim hx hy Z i (half_pos hg) hsroot
    (fun j ↦ (half_le_self hg.le).trans (hs j)) ht
  rw [rowCorrectionAt_full_root dim hx hy Z i (hg.trans_le hgap)] at hshift
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hD : ‖Q-A‖ ≤ H*δ := hshift.trans (mul_le_mul_of_nonneg_left hmove hH)
  obtain ⟨hQ,hdiff⟩ := htrace.2.2 i
  have hi : ‖Q⁻¹‖ ≤ B+1 := by
    have h := norm_add_le (Q⁻¹-T⁻¹) T⁻¹
    rw [sub_add_cancel] at h
    linarith only [h,hdiff,htrace.2.1,hε]
  obtain ⟨hA,_,hchange⟩ := correction_inverse_perturbation Q A hQ hi hD hsmall
  have herr : ‖A⁻¹-Q⁻¹‖ ≤ 2*(B+1)^2*(H*δ) := by rwa [norm_sub_rev]
  have htri : ‖A⁻¹-T⁻¹‖ ≤ ‖A⁻¹-Q⁻¹‖+‖Q⁻¹-T⁻¹‖ := by
    simpa only [dist_eq_norm] using dist_triangle A⁻¹ Q⁻¹ T⁻¹
  exact ⟨ht,hA,hQ,herr,htri.trans (add_le_add herr hdiff)⟩

/-- The exact factor is measurable even though its evaluation point is selected
from the retained rows and its spectral directions use all rows. -/
theorem measurable_deletedRootCorrectionMatrix (dim : 2 ≤ N) (x y : ℝ) (i : Fin n) :
    Measurable (fun r : Fin n → EuclideanSpace ℝ I ↦ deletedRootCorrectionMatrix dim x y (design r) i) := by
  let col := observationColumns (n := n) (J := I)
  let V := fun r : Fin n → EuclideanSpace ℝ I ↦ projectedDeletion dim x y (design r) i
  let t := fun r : Fin n → EuclideanSpace ℝ I ↦ deletedLeadingRoot dim x y (design r) i
  let d := fun (j : Tail dim) (r : Fin n → EuclideanSpace ℝ I) ↦
    selectedRidgeRoot x y j.val (empiricalGram (design r))
  have hc : Measurable col := by unfold col observationColumns; fun_prop
  have ht : Measurable t := (measurable_selectedRidgeRoot _ _ _).comp (measurable_leaveOneOutGram_rows i)
  have hd (j : Tail dim) : Measurable (d j) :=
    ((measurable_selectedRidgeRoot x y j.val).comp measurable_jointGram).comp hc
  have hV (j : Tail dim) (a : Fin 2) : Measurable (fun r ↦ V r j a) := by
    simp only [V,← nonleadingScores_eq_projectedDeletion]
    exact ((by fun_prop : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v a)).comp
      (measurable_fittedRowScore _ (measurable_selectedRidgeDirection x y j.val) i)).comp hc
  have hG : Measurable (fun r ↦ (V r)ᵀ * reducedDiagonalAt (fun j ↦ d j r) (t r) * V r) := by
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    have hentry (r : Fin n → EuclideanSpace ℝ I) :
        ((V r)ᵀ * reducedDiagonalAt (fun j ↦ d j r) (t r) * V r) a b =
          ∑ j, (V r j a * (d j r-t r)⁻¹) * V r j b := by
      rw [Matrix.mul_apply]
      simp only [reducedDiagonalAt,mul_diagonal,transpose_apply]
    simp_rw [hentry]
    exact Finset.measurable_fun_sum _ fun j _ ↦ ((hV j a).mul ((hd j).sub ht).inv).mul (hV j b)
  have he : Measurable (fun r ↦ deletionScoreMatrix (t r)) :=
    (ht.smul_const (1 : Two)).sub measurable_const
  exact measurable_const.add (hG.mul he)

/-- The joint pole separation, invertibility and approximation event is Borel. -/
theorem measurableSet_exactDeletedCorrectionBounds (dim : 2 ≤ N) (x y γ B ε η : ℝ) :
    MeasurableSet {r : Fin n → EuclideanSpace ℝ I | exactDeletedCorrectionBounds dim x y γ B ε η r} := by
  let T := fun r : Fin n → EuclideanSpace ℝ I ↦ traceCorrectionMatrix dim x y (design r)
  let Q := fun i (r : Fin n → EuclideanSpace ℝ I) ↦ rowCorrectionMatrix dim x y (design r) i
  let A := fun i (r : Fin n → EuclideanSpace ℝ I) ↦ deletedRootCorrectionMatrix dim x y (design r) i
  obtain ⟨hT,hQ⟩ := measurable_traceCorrection_factors (n := n) dim x y
  have hA (i : Fin n) : Measurable (A i) := measurable_deletedRootCorrectionMatrix dim x y i
  have hi : Measurable (fun M : Two ↦ M⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have hu : MeasurableSet {M : Two | IsUnit M} := by
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun continuous_id.matrix_det.measurable measurable_const).compl
  have hGram : Measurable (fun r : Fin n → EuclideanSpace ℝ I ↦ empiricalGram (design r)) := by
    apply measurable_jointGram.comp
    unfold observationColumns; fun_prop
  let Pole := fun i (j : Tail dim) (r : Fin n → EuclideanSpace ℝ I) ↦
    γ ≤ deletedLeadingRoot dim x y (design r) i - selectedRidgeRoot x y j.val (empiricalGram (design r))
  let Row := fun i r ↦ (∀ j, Pole i j r) ∧ IsUnit (A i r) ∧ IsUnit (Q i r) ∧
    ‖(A i r)⁻¹-(Q i r)⁻¹‖ ≤ η ∧ ‖(A i r)⁻¹-(T r)⁻¹‖ ≤ ε
  have hp (i : Fin n) : MeasurableSet {r | ∀ j, Pole i j r} := by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    exact measurableSet_le measurable_const
      (((measurable_selectedRidgeRoot x y ((0 : Fin 2).castLE dim)).comp
        (measurable_leaveOneOutGram_rows i)).sub ((measurable_selectedRidgeRoot x y j.val).comp hGram))
  have hrow (i : Fin n) : MeasurableSet {r | Row i r} :=
    (hp i).inter (((hA i) hu).inter (((hQ i) hu).inter
      ((measurableSet_le (((hi.comp (hA i)).sub (hi.comp (hQ i))).norm) measurable_const).inter
        (measurableSet_le (((hi.comp (hA i)).sub (hi.comp hT)).norm) measurable_const))))
  have hall : MeasurableSet {r | ∀ i, Row i r} := by
    simpa only [ofPred_forall] using MeasurableSet.iInter hrow
  exact (hT hu).inter ((measurableSet_le (hi.comp hT).norm measurable_const).inter hall)

section Limit
variable {pDim qDim : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)

/-- Known means, divisor n, and deterministic ridge penalties. With probability
tending to one, the exact inverse at every deleted leading root differs from the
trace correction by at most C√(log n/n). Changing the root alone costs J log n/n. -/
theorem gaussian_exactDeletedCorrectionBounds_tendsto_one
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ n, x n ∈ Icc ℓ L) (hy : ∀ n, y n ∈ Icc ℓ L) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n)
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    ∃ B C J : ℝ, 0 < B ∧ 0 < C ∧ 0 < J ∧ Tendsto (fun n ↦ (P n).real {ω |
      exactDeletedCorrectionBounds (dim n) (x n) (y n) (g/2) B (C*√(log n/n)) (J*(log n/n))
        (fun i ↦ R n i ω)}) atTop (𝓝 1) := by
  obtain ⟨B,C,hB,hC,htrace⟩ := gaussian_traceCorrectionBounds_tendsto_one
    P R S hS hi hlaw dim x y hx hy hℓ hσ hM hg hD hd hgap
  have hbad := gaussian_topTwoRootDeletion_tendsto_zero P R S hS hi hlaw dim x y
    (fun n ↦ (hx n).1) (fun n ↦ (hy n).1) hℓ hσ hM
  let a := 8*(max 4 (2*σ/√ℓ))^2
  let H := 2*(g/2)⁻¹^2+(g/2)⁻¹
  let J := 2*(B+1)^2*(H*a)
  have ha : 0 < a := by
    have hm : (0:ℝ) < max 4 (2*σ/√ℓ) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    dsimp [a]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨B,J+C,J,hB,add_pos hJ hC,hJ,?_⟩
  let v (n : ℕ) := log n/n
  have hv : Tendsto v atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ log t/t) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n ↦ √(v n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hv
  have hδ : Tendsto (fun n ↦ a*v n) atTop (𝓝 0) := by simpa using hv.const_mul a
  have hε : Tendsto (fun n ↦ C*√(v n)) atTop (𝓝 0) := by simpa using hu.const_mul C
  have hsmall : Tendsto (fun n ↦ (B+1)*(H*(a*v n))) atTop (𝓝 0) := by
    simpa using (hδ.const_mul H).const_mul (B+1)
  have hlim := (htrace.sub hbad).sub ((tendsto_const_nhds (x := (1:ℝ))).sub hgap)
  simp only [sub_zero,sub_self] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ),hu.eventually_lt_const zero_lt_one,
      hδ.eventually_lt_const (half_pos hg), hε.eventually_lt_const zero_lt_one,
      hsmall.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn huv hδn hεn hs
    let r (ω : Ω n) (i : Fin n) := R n i ω
    let Good := {ω | traceCorrectionBounds (dim n) (x n) (y n) B (C*√(v n)) (r ω)}
    let Bad := {ω | topTwoRootChangeExceeds (dim n) (x n) (y n) (a*v n) (r ω)}
    let Gap := {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}
    let Target := {ω | exactDeletedCorrectionBounds (dim n) (x n) (y n) (g/2) B
      ((J+C)*√(v n)) (J*v n) (r ω)}
    have hGram : Measurable (fun z : Fin n → EuclideanSpace ℝ (Idx n) ↦ empiricalGram (design z)) := by
      apply measurable_jointGram.comp
      unfold observationColumns; fun_prop
    have hm : AEMeasurable r (P n) := .of_eval fun i ↦ (hlaw n i).aemeasurable
    have hG : NullMeasurableSet Gap (P n) := nullMeasurableSet_le aemeasurable_const
      (((measurable_leadingRidgeGap (dim n) (x n) (y n)).comp hGram).comp_aemeasurable hm)
    have hvn : 0 ≤ v n := div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
    have hvu : v n ≤ √(v n) := by
      nlinarith only [Real.sq_sqrt hvn,mul_nonneg (sqrt_nonneg (v n)) (sub_nonneg.mpr huv.le)]
    have hsub : Good ⊆ (Target ∪ Bad) ∪ Gapᶜ := by
      intro ω h
      by_cases hgapn : ω ∈ Gap
      · apply Or.inl
        by_cases hbadn : ω ∈ Bad
        · exact Or.inr hbadn
        apply Or.inl
        have hrow := exactDeletedCorrectionBounds_of_root_change (dim n) (hℓ.trans_le (hx n).1)
          (hℓ.trans_le (hy n).1) hg (r ω) hgapn h hbadn hδn.le hεn.le hs.le
        have he : 2*(B+1)^2*(H*(a*v n)) = J*v n := by dsimp [J]; ring
        change exactDeletedCorrectionBounds _ _ _ _ _ (2*(B+1)^2*(H*(a*v n))+C*√(v n))
          (2*(B+1)^2*(H*(a*v n))) _ at hrow
        rw [he] at hrow
        refine ⟨hrow.1,hrow.2.1,fun i ↦ ?_⟩
        obtain ⟨hp,hi',hq,hd',ht⟩ := hrow.2.2 i
        refine ⟨hp,hi',hq,hd',ht.trans ?_⟩
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hvu hJ.le) le_rfl
      · exact Or.inr hgapn
    have hp := (measureReal_mono (μ := P n) hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))
    rw [probReal_compl_eq_one_sub₀ hG] at hp
    change (P n).real Good - (P n).real Bad - (1-(P n).real Gap) ≤ (P n).real Target
    linarith only [hp]
  · exact .of_forall fun _ ↦ measureReal_le_one

end Limit

end Papers.arxiv_2612_50207
