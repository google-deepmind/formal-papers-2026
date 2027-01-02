/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianRowResolvent
import Mathlib.Tactic

/-! # The normalized trace correction for known means (Appendix B.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory Filter Real Set
open scoped Matrix.Norms.L2Operator Topology

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "design" r => viewData (observationColumns r) id

/-- The reduced inverse in coefficient coordinates, using all nonleading directions. -/
noncomputable def reducedRidgeInverse (dim : 2 ≤ N) (x y : ℝ) (S : Matrix I I ℝ) :=
  let k := (0 : Fin 2).castLE dim
  let t := fun j ↦ selectedRidgeRoot x y j S
  let W := nonleadingColumns (d := I) (fun j ↦ selectedRidgeDirection x y j S) k
  W * (diagonal (fun j : {j : Fin N // j ≠ k} ↦ t j.val - t k))⁻¹ * Wᵀ

/-- On a separated leading root this is precisely the sum of wⱼwⱼᵀ/(dⱼ−s)
in the paper, including zero and negative nonleading roots. -/
theorem reducedRidgeInverse_entry (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (S : Matrix I I ℝ) (hS : S.PosSemidef) (hgap : 0 < leadingRidgeGap dim x y S) (a b : I) :
    let k := (0 : Fin 2).castLE dim
    let w := fun j ↦ selectedRidgeDirection x y j S
    let t := fun j ↦ selectedRidgeRoot x y j S
    reducedRidgeInverse dim x y S a b =
      ∑ j : {j : Fin N // j ≠ k}, w j.val a * w j.val b / (t j.val - t k) := by
  intro k w t
  obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec S hS hx hy
  let l := (1 : Fin 2).castLE dim
  have hne (j : {j : Fin N // j ≠ k}) : t j.val - t k ≠ 0 := by
    have hj : l ≤ j.val := by
      change 1 ≤ j.val.val
      by_contra! h
      exact j.property (Fin.ext (by change j.val.val = 0; omega))
    have h := F.decreasing hj
    rw [hr,hr] at h
    change t j.val ≤ t l at h
    change 0 < t k - t l at hgap
    linarith
  let v := fun j : {j : Fin N // j ≠ k} ↦ t j.val - t k
  have hinv : (diagonal v)⁻¹ = diagonal (fun j ↦ (v j)⁻¹) := by
    apply inv_eq_right_inv
    suffices (fun j ↦ v j * (v j)⁻¹) = (1 : {j : Fin N // j ≠ k} → ℝ) by
      rw [diagonal_mul_diagonal, this]
      exact diagonal_one
    exact funext fun j ↦ mul_inv_cancel₀ (hne j)
  let W := nonleadingColumns (d := I) w k
  change (W * (diagonal v)⁻¹ * Wᵀ) a b = _
  rw [hinv, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_diagonal, transpose_apply, W, nonleadingColumns, v, div_eq_mul_inv]
  ring

/-- The entries in the manuscript's trace matrix, with known means and divisor n. -/
noncomputable def normalizedTraceMatrix (n : ℕ) (R S : Matrix I I ℝ) : Two :=
  (n : ℝ)⁻¹ • !![trace (R.toBlocks₁₁ * S.toBlocks₁₁), trace (R.toBlocks₁₂ * S.toBlocks₂₁);
                  trace (R.toBlocks₂₁ * S.toBlocks₁₂), trace (R.toBlocks₂₂ * S.toBlocks₂₂)]

private theorem row_sandwich (dim : 2 ≤ N) (x y : ℝ) (Z : Matrix (Fin n) I ℝ) (i : Fin n) :
    let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
    rowResolventGram dim x y Z i = Uᵀ * reducedRidgeInverse dim x y (empiricalGram Z) * U := by
  simp only [rowResolventGram, projectedDeletion, reducedRidgeInverse, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

private theorem block_trace {a b : Type*} [Fintype a] [Fintype b]
    (R : Matrix a b ℝ) (X : Matrix (Fin n) a ℝ) (Y : Matrix (Fin n) b ℝ) :
    (∑ i, (√n)⁻¹ ^ 2 * (∑ j, ∑ k, X i j * R j k * Y i k)) =
      trace (R * ((n : ℝ)⁻¹ • (Yᵀ * X))) := by
  rw [inv_pow, sq_sqrt (Nat.cast_nonneg n)]
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, transpose_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem sandwich_entry (M : Matrix (Fin 2) I ℝ) (R : Matrix I I ℝ) (a b : Fin 2) :
    (M * R * Mᵀ) a b = ∑ j, M a j * (∑ k, R j k * M b k) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rfl

/-- The exact trace identity, including the two cross-view entries. -/
theorem meanRowResolventGram_eq_normalizedTraceMatrix (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) :
    meanRowResolventGram dim x y Z =
      normalizedTraceMatrix n (reducedRidgeInverse dim x y (empiricalGram Z)) (empiricalGram Z) := by
  let R := reducedRidgeInverse dim x y (empiricalGram Z)
  let X := Z.submatrix id Sum.inl
  let Y := Z.submatrix id Sum.inr
  have hentry (i : Fin n) :
      rowResolventGram dim x y Z i = (√n)⁻¹ ^ 2 •
        (scoreMap (X i) (Y i) * R * (scoreMap (X i) (Y i))ᵀ) := by
    rw [row_sandwich]
    simp only [rowDeletionMatrix, transpose_transpose, transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, sq, R, X, Y]
  unfold meanRowResolventGram normalizedTraceMatrix
  congr 1
  ext a b
  simp_rw [hentry]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> first
    | refine Eq.trans ?_ (block_trace R.toBlocks₁₁ X X)
    | refine Eq.trans ?_ (block_trace R.toBlocks₁₂ X Y)
    | refine Eq.trans ?_ (block_trace R.toBlocks₂₁ Y X)
    | refine Eq.trans ?_ (block_trace R.toBlocks₂₂ Y Y)
  all_goals
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [sandwich_entry]
    simp [scoreMap, Fintype.sum_sum_type, Finset.mul_sum, mul_assoc,
      toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

/-- Stability of the ordinary inverse in operator norm near an invertible matrix. -/
theorem correction_inverse_perturbation (A B : Two) {K δ : ℝ} (hA : IsUnit A)
    (hK : ‖A⁻¹‖ ≤ K) (hδ : ‖A - B‖ ≤ δ) (hsmall : K*δ ≤ 1/2) :
    IsUnit B ∧ ‖B⁻¹‖ ≤ 2*K ∧ ‖A⁻¹ - B⁻¹‖ ≤ 2*K^2*δ := by
  let H := A⁻¹ * (A - B)
  have hH : ‖H‖ ≤ K*δ := (l2_opNorm_mul _ _).trans
    (mul_le_mul hK hδ (norm_nonneg _) ((norm_nonneg _).trans hK))
  have hfactor : A * (1 - H) = B := by
    rw [Matrix.mul_sub, mul_one, show A*H = A-B from
      mul_nonsing_inv_cancel_left A _ (A.isUnit_iff_isUnit_det.mp hA)]
    abel
  have hB : IsUnit B := hfactor ▸ hA.mul (isUnit_one_sub_of_norm_lt_one (hH.trans_lt (by linarith)))
  have hid : B⁻¹ - A⁻¹ = H * B⁻¹ := by
    simp only [H, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA),
      one_mul, Matrix.mul_assoc, mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hB), mul_one]
  have hd : ‖B⁻¹-A⁻¹‖ ≤ (K*δ)*‖B⁻¹‖ := by
    rw [hid]
    exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
  have hb : ‖B⁻¹‖ ≤ 2*K := by
    have ht := norm_add_le (B⁻¹-A⁻¹) A⁻¹
    rw [sub_add_cancel] at ht
    linarith only [ht, hK, hd, mul_le_mul_of_nonneg_right hsmall (norm_nonneg B⁻¹)]
  refine ⟨hB,hb,?_⟩
  rw [norm_sub_rev]
  exact hd.trans ((mul_le_mul_of_nonneg_left hb ((norm_nonneg H).trans hH)).trans_eq (by ring))

/-- The matrix whose inverse is the trace correction A₀. -/
noncomputable def traceCorrectionMatrix (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) : Two :=
  let S := empiricalGram Z
  1 + normalizedTraceMatrix n (reducedRidgeInverse dim x y S) S *
    deletionScoreMatrix (selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S)

/-- The trace correction exists, has bounded norm, and approximates all row inverses. -/
def traceCorrectionBounds (dim : 2 ≤ N) (x y B ε : ℝ)
    (r : Fin n → EuclideanSpace ℝ I) : Prop :=
  let T := traceCorrectionMatrix dim x y (design r)
  IsUnit T ∧ ‖T⁻¹‖ ≤ B ∧ ∀ i, let Q := rowCorrectionMatrix dim x y (design r) i
    IsUnit Q ∧ ‖Q⁻¹ - T⁻¹‖ ≤ ε

/-- Deterministic transfer from the row Gram deviations to their ordinary inverses. -/
theorem traceCorrectionBounds_of_row_bounds (dim : 2 ≤ N) {x y g c u : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hn : 0 < n) (r : Fin n → EuclideanSpace ℝ I)
    (hrows : allDeletedInverseBounds dim x y g c r)
    (hdev : ¬ rowResolventDeviationExceeds dim x y u r)
    (hsmall : (1+2/c)*(2*u) ≤ 1/2) :
    traceCorrectionBounds dim x y (2*(1+2/c)) (4*(1+2/c)^2*u) r := by
  let Z := design r
  let S := empiricalGram Z
  let k := (0 : Fin 2).castLE dim
  let E := deletionScoreMatrix (selectedRidgeRoot x y k S)
  let T := traceCorrectionMatrix dim x y Z
  let Q := rowCorrectionMatrix dim x y Z
  have hE : ‖E‖ ≤ 2 := by
    obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef Z) hx hy
    have hs := (isRidgeRoot_iff_exists_ordered_root S F).2 ⟨k,rfl⟩
    have h := abs_le.mpr (ridgeRoot_mem_Icc S (empiricalGram_posSemidef Z) hx hy hs)
    change ‖deletionScoreMatrix (selectedRidgeRoot x y k S)‖ ≤ 2
    rw [deletionScoreMatrix_opNorm, ← hr k]
    linarith
  have hpert (i : Fin n) :
      IsUnit T ∧ ‖T⁻¹‖ ≤ 2*(1+2/c) ∧ ‖(Q i)⁻¹ - T⁻¹‖ ≤ 2*(1+2/c)^2*(2*u) := by
    obtain ⟨hunit,hbound⟩ := hrows.2.2 i
    apply correction_inverse_perturbation _ _ hunit hbound _ hsmall
    let G := rowResolventGram dim x y Z i
    let m := meanRowResolventGram dim x y Z
    have hm : ‖G-m‖ ≤ u := le_of_not_gt fun h ↦ hdev ⟨i,h⟩
    have heq : Q i - T = (G-m)*E := by
      dsimp only [Q,T,traceCorrectionMatrix]
      rw [rowCorrectionMatrix_eq_rowResolventGram, ← meanRowResolventGram_eq_normalizedTraceMatrix]
      simp only [G,m,E,S,k,Matrix.sub_mul,add_sub_add_left_eq_sub]
    rw [heq]
    exact (l2_opNorm_mul _ _).trans ((mul_le_mul hm hE (norm_nonneg _)
      ((norm_nonneg _).trans hm)).trans_eq (mul_comm _ _))
  have hbase := hpert ⟨0,hn⟩
  exact ⟨hbase.1,hbase.2.1,fun i ↦ ⟨(hrows.2.2 i).1,
    (hpert i).2.2.trans_eq (by ring)⟩⟩

/-- The trace factor and all full-root row factors are measurable functions of the observations. -/
theorem measurable_traceCorrection_factors (dim : 2 ≤ N) (x y : ℝ) :
    Measurable (fun r : Fin n → EuclideanSpace ℝ I ↦ traceCorrectionMatrix dim x y (design r)) ∧
    ∀ i : Fin n, Measurable (fun r : Fin n → EuclideanSpace ℝ I ↦ rowCorrectionMatrix dim x y (design r) i) := by
  let T := fun r : Fin n → EuclideanSpace ℝ I ↦ traceCorrectionMatrix dim x y (design r)
  let Q := fun i (r : Fin n → EuclideanSpace ℝ I) ↦ rowCorrectionMatrix dim x y (design r) i
  let G := fun i (r : Fin n → EuclideanSpace ℝ I) ↦ rowResolventGram dim x y (design r) i
  let E := fun r : Fin n → EuclideanSpace ℝ I ↦ deletionScoreMatrix
    (selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram (design r)))
  have hcol : Measurable (observationColumns (n := n) (J := I)) := by unfold observationColumns; fun_prop
  have hG (i : Fin n) : Measurable (G i) := (measurable_rowResolventGram dim x y i).comp hcol
  have ht := ((measurable_selectedRidgeRoot x y ((0 : Fin 2).castLE dim)).comp
    (measurable_jointGram (n := n))).comp hcol
  have hE : Measurable E := (ht.smul_const (1 : Two)).sub measurable_const
  have hQ (i : Fin n) : Measurable (Q i) :=
    measurable_const.add ((hG i).mul hE)
  have hmean : Measurable (fun r : Fin n → EuclideanSpace ℝ I ↦ meanRowResolventGram dim x y (design r)) :=
    (Finset.measurable_fun_sum Finset.univ fun i _ ↦ hG i).const_smul ((n : ℝ)⁻¹)
  have hT : Measurable T := by
    dsimp only [T,traceCorrectionMatrix]
    simp_rw [← meanRowResolventGram_eq_normalizedTraceMatrix]
    exact measurable_const.add (hmean.mul hE)
  exact ⟨hT,hQ⟩

/-- The joint success event for the actual inverses is Borel for each sample size. -/
theorem measurableSet_traceCorrectionBounds (dim : 2 ≤ N) (x y B ε : ℝ) :
    MeasurableSet {r : Fin n → EuclideanSpace ℝ I | traceCorrectionBounds dim x y B ε r} := by
  let T := fun r : Fin n → EuclideanSpace ℝ I ↦ traceCorrectionMatrix dim x y (design r)
  let Q := fun i (r : Fin n → EuclideanSpace ℝ I) ↦ rowCorrectionMatrix dim x y (design r) i
  obtain ⟨hT,hQ⟩ := measurable_traceCorrection_factors (n := n) dim x y
  have hi : Measurable (fun M : Two ↦ M⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have hu : MeasurableSet {M : Two | IsUnit M} := by
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun continuous_id.matrix_det.measurable measurable_const).compl
  simp only [traceCorrectionBounds, ofPred_and]
  apply (hT hu).inter
  apply (measurableSet_le (hi.comp hT).norm measurable_const).inter
  change MeasurableSet {r | ∀ i, IsUnit (Q i r) ∧ ‖(Q i r)⁻¹ - (T r)⁻¹‖ ≤ ε}
  simp only [ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter fun i ↦ ((hQ i) hu).inter
    (measurableSet_le (((hi.comp (hQ i)).sub (hi.comp hT)).norm) measurable_const)

section Limit
variable {pDim qDim : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)

/-- The pointwise proof uses the same deterministic inverse bound at every
penalty pair in the rectangle. This lets a finite net be chosen before the data. -/
theorem gaussian_traceCorrectionBounds_explicit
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
    let c := g*ℓ/(16*((gaussianDesignBound D (σ^2))^2+L))
    let K := 1+2/c
    let J := 16*√8/g
    0 < 2*K ∧ 0 < 4*K^2*J ∧ Tendsto (fun n ↦ (P n).real {ω |
      traceCorrectionBounds (dim n) (x n) (y n) (2*K) ((4*K^2*J)*√(log n/n))
        (fun i ↦ R n i ω)}) atTop (𝓝 1) := by
  let c := g*ℓ/(16*((gaussianDesignBound D (σ^2))^2+L))
  let K := 1+2/c
  let J := 16*√8/g
  have ⟨hc, hgood⟩ := gaussian_allDeletedInverseBounds_tendsto_one
    P R S hS hi hlaw dim x y hx hy hℓ hσ hM hg hD hd hgap
  change 0 < c at hc
  have hK : 0 < K := by dsimp [K]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨show 0 < 2*K by positivity, show 0 < 4*K^2*J by positivity, ?_⟩
  have hbad := gaussian_rowResolventDeviation_tendsto_zero P R S hi hlaw dim x y
    (fun n ↦ hℓ.trans_le (hx n).1) (fun n ↦ hℓ.trans_le (hy n).1) hg hgap
  have hlim := hgood.sub hbad
  rw [sub_zero] at hlim
  have hlog : Tendsto (fun n : ℕ ↦ log n/n) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ log t/t) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ ↦ K*(2*(J*√(log n/n)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((((Real.continuous_sqrt.tendsto 0).comp hlog).const_mul J).const_mul 2).const_mul K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hsmall.eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
      with n hn hs
    let r (ω : Ω n) (i : Fin n) := R n i ω
    let u := J*√(log n/n)
    let Good := {ω | allDeletedInverseBounds (dim n) (x n) (y n) g c (r ω)}
    let Bad := {ω | rowResolventDeviationExceeds (dim n) (x n) (y n) u (r ω)}
    let Target := {ω | traceCorrectionBounds (dim n) (x n) (y n) (2*K)
      ((4*K^2*J)*√(log n/n)) (r ω)}
    have hsub : Good ⊆ Target ∪ Bad := by
      intro ω h
      by_cases hb : ω ∈ Bad
      · exact Or.inr hb
      apply Or.inl
      change traceCorrectionBounds _ _ _ _ _ _
      rw [mul_assoc (4*K^2)]
      exact traceCorrectionBounds_of_row_bounds (dim n) (hℓ.trans_le (hx n).1) (hℓ.trans_le (hy n).1)
        hn (r ω) h hb hs.le
    have hp := (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)
    change (P n).real Good - (P n).real Bad ≤ (P n).real Target
    linarith only [hp]
  · exact .of_forall fun _ ↦ measureReal_le_one

/-- With known means and a fixed deterministic penalty pair, the trace correction
and all row inverses exist with probability tending to one. Their maximum
operator norm difference has rate √(log n/n) on the same event. -/
theorem gaussian_traceCorrectionBounds_tendsto_one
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
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ Tendsto (fun n ↦ (P n).real {ω |
      traceCorrectionBounds (dim n) (x n) (y n) B (C*√(log n/n)) (fun i ↦ R n i ω)})
      atTop (𝓝 1) := by
  obtain ⟨hB, hC, h⟩ := gaussian_traceCorrectionBounds_explicit P R S hS hi hlaw dim x y
    hx hy hℓ hσ hM hg hD hd hgap
  exact ⟨_, _, hB, hC, h⟩

end Limit

end Papers.arxiv_2612_50207
