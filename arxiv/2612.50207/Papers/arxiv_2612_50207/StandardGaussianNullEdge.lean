/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.StrongSignalSeparation
import Mathlib.Tactic

/-! # The ordinary CCA null edge for the two centering conventions -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped Topology ENNReal MatrixOrder Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "J" => Fin p ⊕ Fin (q+1)
local notation "E" => EuclideanSpace ℝ J

/-- Leading ordinary root of the two column blocks of a data matrix. -/
noncomputable abbrev ordinaryCCARootOfMatrix (D : Matrix (Fin n) J ℝ) :=
  ordinaryLeadingRootOfPair (D.toCols₁, D.toCols₂)

/-- Leading ordinary root of the two coordinate blocks in an array of rows. -/
noncomputable abbrev ordinaryCCARootOfRows (z : Fin n → E) :=
  ordinaryCCARootOfMatrix (Matrix.of fun i j ↦ z i j)

private theorem measurable_ordinaryCCARootOfRows : Measurable (ordinaryCCARootOfRows (n := n) (p := p) (q := q)) := by
  apply measurable_ordinaryLeadingRootOfPair.comp
  apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro i <;>
    apply Measurable.of_eval <;> intro j <;> change Measurable (fun z : Fin n → E ↦ z i _) <;>
    fun_prop

/-- Upper tail of the leading ordinary CCA root for two independent standard Gaussian
views with N rows and feature dimensions p and q+1. Each joint row has identity covariance. -/
noncomputable def standardGaussianCCATail (N p q : ℕ) (t : ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin p ⊕ Fin (q+1))))
    {z | t < ordinaryCCARootOfRows z}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem sqrt_factor {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (h : S.PosDef) :
    IsUnit (CFC.sqrt S) ∧ (CFC.sqrt S)ᵀ * CFC.sqrt S = S := by
  constructor
  · apply (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    rw [CFC.sq_sqrt S h.posSemidef.nonneg]
    exact h.isUnit
  · have ht : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (CFC.sqrt_nonneg S).posSemidef.isHermitian.eq
    rw [ht, CFC.sqrt_mul_sqrt_self S h.posSemidef.nonneg]

/-- Whitening each marginal leaves the leading ordinary root unchanged in law. -/
theorem gaussian_blockDiagonal_ordinaryRoot_tail
    (Z : Ω → Fin n → E) (X : Matrix (Fin p) (Fin p) ℝ)
    (Y : Matrix (Fin (q+1)) (Fin (q+1)) ℝ) (hX : X.PosDef) (hY : Y.PosDef)
    (hl : HasLaw Z (Measure.pi fun _ ↦ multivariateGaussian 0 (fromBlocks X 0 0 Y)) P)
    (hd : max p (q+1) ≤ n) (t : ℝ) :
    P {ω | t < ordinaryCCARootOfRows (Z ω)} = standardGaussianCCATail n p q t := by
  let ν := stdGaussian E
  let π := Measure.pi fun _ : Fin n ↦ ν
  let A := CFC.sqrt X
  let B := CFC.sqrt Y
  let U := fromBlocks A 0 0 B
  let L := toEuclideanCLM (𝕜 := ℝ) Uᵀ
  obtain ⟨hA,hAA⟩ := sqrt_factor hX
  obtain ⟨hB,hBB⟩ := sqrt_factor hY
  have hcov : Uᵀ * 1 * U = fromBlocks X 0 0 Y := by
    simp [U, A, B, fromBlocks_transpose, fromBlocks_multiply, hAA, hBB]
  have hrow : MeasurePreserving L ν (multivariateGaussian 0 (fromBlocks X 0 0 Y)) := by
    simpa only [L, ν, multivariateGaussian_zero_one, map_zero, hcov] using
      (measurePreserving_gaussian_transpose U 0 1 PosSemidef.one)
  have hall := measurePreserving_pi _ _ (fun _ : Fin n ↦ hrow)
  have hs := measurableSet_lt (measurable_const (a := t)) (measurable_ordinaryCCARootOfRows (n := n) (p := p) (q := q))
  rw [hl.measure_eq hs, ← hall.hasLaw.measure_eq hs]
  let R := fun (i : Fin n) (z : Fin n → E) ↦ z i
  have hr (i : Fin n) : HasLaw (R i) (multivariateGaussian 0 1) π := by
    rw [multivariateGaussian_zero_one]
    exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw
  have hi : iIndepFun R π := (iIndepFun_iff_hasLaw_pi_pi hr).mpr (by
    simp only [multivariateGaussian_zero_one]
    change HasLaw id π π
    exact (MeasurePreserving.id π).hasLaw)
  have hpd := gaussian_knownMean_marginalGrams_posDef_ae R 0 1 PosSemidef.one
    ((PosDef.one : (1 : Matrix J J ℝ).PosDef).submatrix Sum.inl_injective)
    ((PosDef.one : (1 : Matrix J J ℝ).PosDef).submatrix Sum.inr_injective)
    hi hr hd
  apply measure_congr
  filter_upwards [hpd] with z hz
  simp only [sub_zero] at hz
  let D := rowData R z
  have hcols : D * U = fromCols (D.toCols₁ * A) (D.toCols₂ * B) := by
    conv_lhs => rw [← fromCols_toCols D]
    rw [fromCols_mul_fromBlocks]
    simp
  have he := empirical_ordinaryCCARoots_invariant D.toCols₁ D.toCols₂ hz.1 hz.2 A B hA hB
    (⟨0, by simp⟩ : Fin (Fintype.card J))
  apply Iff.of_eq
  change (t < ordinaryCCARootOfMatrix (rowData (fun i z ↦ L (R i z)) z)) =
    (t < ordinaryCCARootOfMatrix D)
  rw [rowData_transpose, hcols]
  exact congrArg (t < ·) he

private theorem reduced_gaussian_tail (R : Fin n → Ω → E) (μ : E)
    (X : Matrix (Fin p) (Fin p) ℝ) (Y : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (hX : X.PosDef) (hY : Y.PosDef) (hS : (fromBlocks X 0 0 Y).PosSemidef)
    (hi : iIndepFun R P) (hl : ∀ i, HasLaw (R i) (multivariateGaussian μ (fromBlocks X 0 0 Y)) P)
    (c : Bool) (hd : max p (q+1) ≤ (if c then n-1 else n)) (t : ℝ) :
    P {ω | t < ordinaryCCARootOfMatrix (ccaAnalysisRows R μ c ω)} =
      standardGaussianCCATail (if c then n-1 else n) p q t := by
  cases c with
  | false =>
    let Z := fun i ω ↦ R i ω - μ
    have hi' : iIndepFun Z P := hi.comp (fun _ x ↦ x - μ) (fun _ ↦ by fun_prop)
    have hl' (i) := (gaussian_shift_to_zero μ _).fun_comp_hasLaw (hl i)
    exact gaussian_blockDiagonal_ordinaryRoot_tail _ X Y hX hY (hi'.hasLaw_pi hl') hd t
  | true =>
    cases n with
    | zero => simp at hd
    | succ m =>
      have hd' : max p (q+1) ≤ m := by simpa using hd
      have hm : 0 < m := by omega
      obtain ⟨O,hO⟩ := exists_centeringContrast m
      let w := (m : ℝ)/(m+1 : ℕ)
      have hw : 0 < w := by dsimp [w]; positivity
      let Z := fun ω (k : Fin m) ↦ Real.sqrt w • toLp 2 ((Oᵀ * rowData R ω) k)
      have hz := hO.hasLaw_scaledGaussianContrastRows R μ _ hS hi hl hw.le
      have hcov : w • fromBlocks X 0 0 Y = fromBlocks (w • X) 0 0 (w • Y) := by
        ext (i|i) (j|j) <;> simp [fromBlocks]
      rw [hcov] at hz
      have he (ω) : ordinaryCCARootOfRows (Z ω) = ordinaryCCARootOfMatrix (ccaAnalysisRows R μ true ω) := by
        unfold ordinaryCCARootOfRows ordinaryCCARootOfMatrix ordinaryLeadingRootOfPair
        simp only [fromCols_toCols]
        exact congrArg (selectedRidgeRoot 0 0 _) (hO.empiricalGram_scaledContrast hm (rowData R ω))
      simpa only [he, Bool.true_eq, ite_true, Nat.add_one_sub_one] using
        (gaussian_blockDiagonal_ordinaryRoot_tail Z _ _ (hX.smul hw) (hY.smul hw) hz hd' t)

local notation "I" => Fin (p+1) ⊕ Fin (q+1)
local notation "F" => EuclideanSpace ℝ I

/-- Finite-sample null reduction after deleting the signal coordinate. Known means give
n standard rows. Sample centering gives n−1, with the original Gram divisor retained. -/
theorem ordinaryNullEdgeTail_eq_standardGaussian
    [IsProbabilityMeasure P] (R : Fin n → Ω → F) (μ : F) (S : Matrix I I ℝ)
    (hS : S.PosSemidef) (hX : S.toBlocks₁₁.PosDef) (hY : S.toBlocks₂₂.PosDef)
    (hi : iIndepFun R P) (hl : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P)
    (u : Fin (p+1) → ℝ) (v : Fin (q+1) → ℝ) (hxy : S.toBlocks₁₂ = vecMulVec u v)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (hA : IsUnit A) (hAu : Aᵀ *ᵥ u = Pi.single 0 1)
    (c : Bool) (hd : max p (q+1) ≤ (if c then n-1 else n)) (t : ℝ) :
    ordinaryNullEdgeTail P (ccaAnalysisRows R μ c) A t =
      standardGaussianCCATail (if c then n-1 else n) p q t := by
  let U := fromBlocks A 0 0 (1 : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
  let e := keepAfterDeletingXColumn (q := q+1) (0 : Fin (p+1))
  let T := Uᵀ * S * U
  let V := T.submatrix e e
  let L := toEuclideanCLM (𝕜 := ℝ) Uᵀ
  let M := (selectCoords e).comp L
  let R' := fun i ω ↦ M (R i ω)
  have hT : T.PosSemidef := by
    simpa only [T, conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same U
  have htx : T.toBlocks₁₁ = Aᵀ * S.toBlocks₁₁ * A := by
    dsimp only [T]
    conv_lhs => rw [← fromBlocks_toBlocks S]
    simp [U, fromBlocks_transpose, fromBlocks_multiply]
  have hty : T.toBlocks₂₂ = S.toBlocks₂₂ := by
    dsimp only [T]
    conv_lhs => rw [← fromBlocks_toBlocks S]
    simp [U, fromBlocks_transpose, fromBlocks_multiply]
  have hxx : T.toBlocks₁₁.PosDef := by
    rw [htx]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hX.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hA)
  have hx : V.toBlocks₁₁.PosDef := hxx.submatrix (Fin.succ_injective p)
  have hy : V.toBlocks₂₂.PosDef := hty ▸ hY
  have hz : V.toBlocks₁₂ = 0 := by
    ext i j
    change T.toBlocks₁₂ ((0 : Fin (p+1)).succAbove i) j = 0
    rw [rankOne_crossBlock_after_transform S u v hxy A hAu]
    simp [vecMulVec_apply]
  have hV : V.PosSemidef := hT.submatrix e
  have hz' : V.toBlocks₂₁ = 0 := by
    ext i j
    have he := congrFun₂ hV.isHermitian.eq (.inl j) (.inr i)
    change V (.inr i) (.inl j) = 0
    simpa only [conjTranspose_apply, star_trivial, Matrix.zero_apply] using he.trans (congrFun₂ hz j i)
  have hb : fromBlocks V.toBlocks₁₁ 0 0 V.toBlocks₂₂ = V := by
    simpa only [hz,hz'] using fromBlocks_toBlocks V
  have hi' : iIndepFun R' P := hi.comp (fun _ ↦ M) (fun _ ↦ M.continuous.measurable)
  have hl' (i) : HasLaw (R' i) (multivariateGaussian (M μ) V) P :=
    (gaussian_coordinate_law e (L μ) T hT).fun_comp_hasLaw
      ((measurePreserving_gaussian_transpose U μ S hS).fun_comp_hasLaw (hl i))
  have hh := reduced_gaussian_tail R' (M μ) _ _ hx hy (hb.symm ▸ hV) hi'
    (fun i ↦ hb.symm ▸ hl' i) c hd t
  have hrows (r : Fin n → Ω → F) (ω : Ω) :
      rowData (fun i η ↦ M (r i η)) ω = ((rowData r ω) * U).submatrix id e := by
    rw [← rowData_transpose U r ω]
    rfl
  have hcrows (ω) : ccaAnalysisRows R' (M μ) c ω =
      ((ccaAnalysisRows R μ c ω) * U).submatrix id e := by
    cases c
    · simpa only [ccaAnalysisRows, Bool.false_eq_true, ite_false, R', map_sub] using
        hrows (fun i η ↦ R i η - μ) ω
    · change sampleCenter n * rowData (fun i η ↦ M (R i η)) ω = _
      rw [hrows]
      change _ = ((sampleCenter n * rowData R ω) * U).submatrix id e
      rw [Matrix.mul_assoc]
      rfl
  have hpair (ω) : reducedCCAViews A (ccaAnalysisRows R μ c ω) =
      ((ccaAnalysisRows R' (M μ) c ω).toCols₁, (ccaAnalysisRows R' (M μ) c ω).toCols₂) := by
    rw [hcrows]
    let D := ccaAnalysisRows R μ c ω
    have he : D * U = fromCols (D.toCols₁ * A) D.toCols₂ := by
      conv_lhs => rw [← fromCols_toCols D]
      rw [fromCols_mul_fromBlocks]
      simp
    change reducedCCAViews A D = (((D*U).submatrix id e).toCols₁, ((D*U).submatrix id e).toCols₂)
    rw [he]
    rfl
  have hr : AEMeasurable (fun ω i ↦ R i ω) P := AEMeasurable.of_eval fun i ↦ (hl i).aemeasurable
  have hm : Measurable (fun r : Fin n → F ↦ ccaAnalysisRows (fun i (s : Fin n → F) ↦ s i) μ c r) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    cases c <;> simp [ccaAnalysisRows, rowData, Matrix.mul_apply] <;> fun_prop
  rw [nullTail_eq (ccaAnalysisRows R μ c) (hm.comp_aemeasurable hr) A _ t]
  · simpa only [hpair] using hh
  · obtain ⟨_,hmean,hcenter⟩ := gaussian_transformed_delete_first_indepFun_both_centerings
      R hS hi hl u v hxy A hAu
    cases c <;> assumption

/-- The sole random-matrix input. Both feature dimensions may vary with the row count.
The threshold is expressed on the correlation scale. -/
def StandardGaussianCCAUpperEdge (γx γy : ℝ) : Prop :=
  ∀ (p q : ℕ → ℕ),
    Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 γx) →
    Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 γy) →
    ∀ t : ℝ, Real.sqrt (γx*(1-γy)) + Real.sqrt (γy*(1-γx)) < t →
      Tendsto (fun n ↦ standardGaussianCCATail n (p n) (q n) t) atTop (𝓝 0)

private theorem contrast_aspect_ratio {d : ℕ → ℕ} {γ : ℝ}
    (h : Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 γ)) :
    Tendsto (fun m ↦ (d (m+1) : ℝ)/m) atTop (𝓝 γ) := by
  have h' := (tendsto_add_atTop_iff_nat 1).2 h
  have hr := (tendsto_natCast_div_add_atTop (1:ℝ)).inv₀ one_ne_zero
  rw [inv_one] at hr
  have hh := h'.mul hr
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  change (d (m+1) : ℝ)/(m+1 : ℕ) * ((m:ℝ)/(m+1))⁻¹ = _
  push_cast
  field_simp

/-- The two product-law tail hypotheses of the uniform separation theorem follow from
one standard Gaussian upper-edge estimate at the original limiting aspect ratios. -/
theorem gaussian_null_edges_of_standard_upper_edge
    {p q : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (μ : ∀ n, EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (S : ∀ n, Matrix (Fin (p n+1) ⊕ Fin (q n+1)) (Fin (p n+1) ⊕ Fin (q n+1)) ℝ)
    (hS : ∀ n, (S n).PosSemidef) (hX : ∀ n, (S n).toBlocks₁₁.PosDef)
    (hY : ∀ n, (S n).toBlocks₂₂.PosDef) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (S n)) (P n))
    (u : ∀ n, Fin (p n+1) → ℝ) (v : ∀ n, Fin (q n+1) → ℝ)
    (hxy : ∀ n, (S n).toBlocks₁₂ = vecMulVec (u n) (v n))
    (A : ∀ n, Matrix (Fin (p n+1)) (Fin (p n+1)) ℝ)
    (hA : ∀ n, IsUnit (A n)) (hAu : ∀ n, (A n)ᵀ *ᵥ u n = Pi.single 0 1)
    {γx γy : ℝ} (hx : Tendsto (fun n ↦ ((p n+1 : ℕ) : ℝ)/n) atTop (𝓝 γx))
    (hy : Tendsto (fun n ↦ ((q n+1 : ℕ) : ℝ)/n) atTop (𝓝 γy))
    (hx₀ : 0 < γx) (hy₀ : 0 < γy) (hs : γx + γy < 1)
    (hstandard : StandardGaussianCCAUpperEdge γx γy) :
    ∀ c : Bool, ∀ t : ℝ, Real.sqrt (γx*(1-γy)) + Real.sqrt (γy*(1-γx)) < t →
      Tendsto (fun n ↦ ordinaryNullEdgeTail (P n) (ccaAnalysisRows (R n) (μ n) c) (A n) t)
        atTop (𝓝 0) := by
  intro c t ht
  have hx' : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 γx) := by
    have h := hx.sub (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    rw [sub_zero] at h
    apply h.congr
    intro n
    change ((p n+1 : ℕ) : ℝ)/n - 1/n = _
    rw [← sub_div]
    simp
  have hstd : Tendsto (fun n ↦ standardGaussianCCATail (if c then n-1 else n) (p n) (q n) t)
      atTop (𝓝 0) := by
    cases c with
    | false => exact hstandard p q hx' hy t ht
    | true =>
      apply (tendsto_add_atTop_iff_nat 1).mp
      simpa only [ite_true, Nat.add_one_sub_one] using
        hstandard (fun m ↦ p (m+1)) (fun m ↦ q (m+1))
          (contrast_aspect_ratio hx') (contrast_aspect_ratio (d := fun n ↦ q n+1) hy) t ht
  apply hstd.congr'
  filter_upwards [eventual_sample_dimensions hx hy hx₀ hy₀ hs] with n hn
  apply (ordinaryNullEdgeTail_eq_standardGaussian (R n) (μ n) (S n) (hS n) (hX n) (hY n)
    (hi n) (hl n) (u n) (v n) (hxy n) (A n) (hA n) (hAu n) c _ t).symm
  cases c <;> simp <;> omega

end Papers.arxiv_2612_50207
