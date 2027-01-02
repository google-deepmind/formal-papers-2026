/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BaoNullUpperEdge
import Mathlib.Tactic

/-! # Uniform separation for the correlated-pair example in Appendix B

The two halves of each view have the same positive size. The covariance and
trial directions below are in the observed coordinates of the manuscript.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

/-- The interval of penalty pairs in Proposition `prop:nonspherical-path`. -/
noncomputable def correlatedPairPath : Set (ℝ × ℝ) :=
  (fun t : ℝ ↦ (t/10, 3*t/10)) '' Icc (1/50) 1

/-- The leading-root lower bound at the upper endpoints of the penalty path. -/
noncomputable def correlatedPairLowerBound : ℝ :=
  (9/10) / Real.sqrt ((1 + (1/10)*(5/8)) * (1 + (3/10)*(5/8)))

/-- The null edge at limiting aspect ratios 1/10 and 3/10. -/
noncomputable def correlatedPairNullEdge : ℝ :=
  Real.sqrt ((1/10)*(1-3/10)) + Real.sqrt ((3/10)*(1-1/10))

/-- Exact evaluations of b₀² and e₀ in the correlated-pair example. -/
theorem correlatedPair_edge_values :
    correlatedPairLowerBound ^ 2 = 5184/8075 ∧
    correlatedPairNullEdge = (Real.sqrt 7 + 3 * Real.sqrt 3)/10 := by
  constructor
  · unfold correlatedPairLowerBound
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · unfold correlatedPairNullEdge
    have h₁ : Real.sqrt ((1/10)*(1-3/10)) = Real.sqrt 7 / 10 := by
      rw [show (1/10:ℝ)*(1-3/10) = 7 / 100 by norm_num, Real.sqrt_div (by norm_num)]
      norm_num
    have h₂ : Real.sqrt ((3/10)*(1-1/10)) = 3 * Real.sqrt 3 / 10 := by
      rw [show (3/10:ℝ)*(1-1/10) = 9 * 3 / 100 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 9)]
      norm_num
    rw [h₁, h₂]
    ring

/-- The rational gap certificate, using the two radical bounds in the manuscript. -/
theorem correlatedPair_gap_margin : 1/100 < correlatedPairLowerBound - correlatedPairNullEdge := by
  obtain ⟨hb, he⟩ := correlatedPair_edge_values
  have hp : 0 ≤ correlatedPairLowerBound := by unfold correlatedPairLowerBound; positivity
  have h₁ : (4/5:ℝ) < correlatedPairLowerBound := by nlinarith
  have h₇ : Real.sqrt 7 < 53/20 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h₃ : Real.sqrt 3 < 26/15 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

/-- A view of dimension 2(k+1), indexed by the two consecutive coordinate halves. -/
abbrev CorrelatedPairIndex (k : ℕ) := Fin ((k+1)+(k+1))

/-- Concatenate the first and second halves of a view in their manuscript order. -/
abbrev correlatedPairHalves (k : ℕ) : (Fin (k+1) ⊕ Fin (k+1)) ≃ CorrelatedPairIndex k :=
  finSumFinEquiv

/-- A vector constant on each half, with coefficients x and y in the normalized indicators. -/
noncomputable def correlatedPairHalfVector (k : ℕ) (x y : ℝ) :
    CorrelatedPairIndex k → ℝ :=
  (Sum.elim (fun _ ↦ x / Real.sqrt (k+1)) (fun _ ↦ y / Real.sqrt (k+1))) ∘
    (correlatedPairHalves k).symm

private theorem correlatedPairHalfVector_dot (k : ℕ) (x y u v : ℝ) :
    correlatedPairHalfVector k x y ⬝ᵥ correlatedPairHalfVector k u v = x*u+y*v := by
  unfold correlatedPairHalfVector
  rw [comp_equiv_dotProduct_comp_equiv, dotProduct_block]
  simp [dotProduct]
  have h : 0 < (k:ℝ)+1 := by positivity
  field_simp
  rw [Real.sq_sqrt h.le]

/-- The two-by-two block matrix with blocks aI, bI, cI, dI in row order. -/
noncomputable def correlatedPairBlock (k : ℕ) (a b c d : ℝ) :
    Matrix (CorrelatedPairIndex k) (CorrelatedPairIndex k) ℝ :=
  let I : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := 1
  (fromBlocks (a • I) (b • I) (c • I) (d • I)).submatrix
    (correlatedPairHalves k).symm (correlatedPairHalves k).symm

private theorem correlatedPairBlock_mulVec (k : ℕ) (a b c d x y : ℝ) :
    correlatedPairBlock k a b c d *ᵥ correlatedPairHalfVector k x y =
      correlatedPairHalfVector k (a*x+b*y) (c*x+d*y) := by
  unfold correlatedPairBlock correlatedPairHalfVector
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.symm_symm, Equiv.symm_comp_self,
    Function.comp_id, fromBlocks_mulVec]
  apply congrArg (fun f ↦ f ∘ (correlatedPairHalves k).symm)
  ext i
  cases i <;> simp [smul_mulVec, Function.comp_def] <;> ring

/-- Marginal covariance, with variance 5/2 and covariance 3/2 between paired coordinates. -/
noncomputable def correlatedPairMarginal (k : ℕ) :
    Matrix (CorrelatedPairIndex k) (CorrelatedPairIndex k) ℝ :=
  correlatedPairBlock k (5/2) (3/2) (3/2) (5/2)

/-- The transformed canonical direction L⁻ᵀe. -/
noncomputable def correlatedPairDirection (k : ℕ) : CorrelatedPairIndex k → ℝ :=
  correlatedPairHalfVector k (3/4) (-1/4)

/-- The transformed signal Le. -/
noncomputable def correlatedPairSignal (k : ℕ) : CorrelatedPairIndex k → ℝ :=
  correlatedPairHalfVector k (3/2) (1/2)

/-- The marginal covariance sends the canonical direction to the signal, its score
has variance one, and its squared Euclidean norm is 5/8 in every dimension. -/
theorem correlatedPair_direction_moments (k : ℕ) :
    correlatedPairMarginal k *ᵥ correlatedPairDirection k = correlatedPairSignal k ∧
    correlatedPairDirection k ⬝ᵥ correlatedPairSignal k = 1 ∧
    ‖toLp 2 (correlatedPairDirection k)‖^2 = 5/8 := by
  unfold correlatedPairMarginal correlatedPairDirection correlatedPairSignal
  rw [correlatedPairBlock_mulVec, correlatedPairHalfVector_dot, ← dot_self_eq_normSq,
    correlatedPairHalfVector_dot]
  norm_num

private theorem correlatedPairBlock_transpose (k : ℕ) (a b c d : ℝ) :
    (correlatedPairBlock k a b c d)ᵀ = correlatedPairBlock k a c b d := by
  simp only [correlatedPairBlock, transpose_submatrix, fromBlocks_transpose,
    transpose_smul, transpose_one]

private theorem correlatedPairBlock_mul (k : ℕ) (a b c d u v w z : ℝ) :
    correlatedPairBlock k a b c d * correlatedPairBlock k u v w z =
      correlatedPairBlock k (a*u+b*w) (a*v+b*z) (c*u+d*w) (c*v+d*z) := by
  simp only [correlatedPairBlock, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_smul,
    mul_one, smul_smul, ← add_smul, mul_comm]

/-- The loading L_d from the manuscript for a view of dimension d=2(k+1). -/
noncomputable def correlatedPairLoading (k : ℕ) :
    Matrix (CorrelatedPairIndex k) (CorrelatedPairIndex k) ℝ :=
  let c := 1 / Real.sqrt 2
  correlatedPairBlock k c (2*c) (-c) (2*c)

/-- The observed marginal and signal are LLᵀ and Le for the manuscript's equal-coordinate
unit vector e. The canonical direction satisfies Lᵀa=e. -/
theorem correlatedPair_loading_identities (k : ℕ) :
    let L := correlatedPairLoading k
    let e : CorrelatedPairIndex k → ℝ := fun _ ↦ 1 / Real.sqrt (((k+1)+(k+1) : ℕ) : ℝ)
    L * Lᵀ = correlatedPairMarginal k ∧ L *ᵥ e = correlatedPairSignal k ∧
      Lᵀ *ᵥ correlatedPairDirection k = e := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc : c^2 = 1/2 := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have he : (fun _ : CorrelatedPairIndex k ↦ 1 / Real.sqrt (((k+1)+(k+1) : ℕ) : ℝ)) =
      correlatedPairHalfVector k c c := by
    funext i
    simp only [Nat.cast_add, Nat.cast_one, correlatedPairHalfVector, Function.comp_apply]
    rw [show (k:ℝ)+1+((k:ℝ)+1) = 2*((k:ℝ)+1) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    cases (correlatedPairHalves k).symm i <;> simp [c, div_eq_mul_inv, mul_comm]
  change correlatedPairBlock k c (2*c) (-c) (2*c) * _ = _ ∧ _ ∧ _
  simp only [correlatedPairLoading, he, correlatedPairDirection, correlatedPairSignal,
    correlatedPairMarginal, correlatedPairBlock_transpose, correlatedPairBlock_mul,
    correlatedPairBlock_mulVec]
  change correlatedPairBlock k (c*c+2*c*(2*c)) (c*(-c)+2*c*(2*c))
      ((-c)*c+2*c*(2*c)) ((-c)*(-c)+2*c*(2*c)) = _ ∧
    correlatedPairHalfVector k (c*c+2*c*c) ((-c)*c+2*c*c) = _ ∧
    correlatedPairHalfVector k (c*(3/4)+(-c)*(-1/4)) ((2*c)*(3/4)+(2*c)*(-1/4)) = _
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> nlinarith only [hc]

/-- Both marginal covariance matrices are positive definite. In the coordinates of
the two halves the covariance is I + (3/2)HHᵀ, where H stacks two identities. -/
theorem correlatedPairMarginal_posDef (k : ℕ) : (correlatedPairMarginal k).PosDef := by
  let I : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := 1
  let H := fromRows I I
  have hgram := (posSemidef_self_mul_conjTranspose H).smul (by norm_num : (0:ℝ) ≤ 3/2)
  have hpd := PosDef.one.add_posSemidef hgram
  have hdiag : I + (3/2:ℝ) • I = (5/2:ℝ) • I := by module
  have hmat : 1 + (3/2:ℝ) • (H * Hᴴ) =
      fromBlocks ((5/2:ℝ) • I) ((3/2:ℝ) • I) ((3/2:ℝ) • I) ((5/2:ℝ) • I) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_fromRows, fromRows_mul_fromCols]
    simp only [I, transpose_one, mul_one, fromBlocks_smul]
    rw [← fromBlocks_one (l := Fin (k+1)) (m := Fin (k+1)), fromBlocks_add]
    simpa only [zero_add] using congrArg₂ (fun x y ↦ fromBlocks x ((3/2:ℝ) • I)
      ((3/2:ℝ) • I) y) hdiag hdiag
  rw [hmat] at hpd
  exact hpd.submatrix (correlatedPairHalves k).symm.injective

/-- The observed joint covariance in the example. Its cross block is
(9/10)(Lₚeₚ)(L_qe_q)ᵀ. -/
noncomputable def correlatedPairCovariance (k l : ℕ) :
    Matrix (CorrelatedPairIndex k ⊕ CorrelatedPairIndex l)
      (CorrelatedPairIndex k ⊕ CorrelatedPairIndex l) ℝ :=
  let B := vecMulVec (correlatedPairSignal k) ((9/10:ℝ) • correlatedPairSignal l)
  fromBlocks (correlatedPairMarginal k) B Bᵀ (correlatedPairMarginal l)

private theorem cross_form (k l : ℕ) (x : CorrelatedPairIndex k → ℝ)
    (y : CorrelatedPairIndex l → ℝ) :
    x ⬝ᵥ ((correlatedPairCovariance k l).toBlocks₁₂ *ᵥ y) =
      (9/10) * (x ⬝ᵥ correlatedPairSignal k) * (y ⬝ᵥ correlatedPairSignal l) := by
  change x ⬝ᵥ (vecMulVec _ ((9/10:ℝ) • correlatedPairSignal l) *ᵥ y) = _
  rw [vecMulVec_mulVec, dotProduct_smul, smul_dotProduct]
  change (x ⬝ᵥ correlatedPairSignal k) * ((9/10) * (correlatedPairSignal l ⬝ᵥ y)) = _
  rw [dotProduct_comm (correlatedPairSignal l) y]
  ring

private theorem signal_quadratic_bound (k : ℕ) (x : CorrelatedPairIndex k → ℝ) :
    (x ⬝ᵥ correlatedPairSignal k)^2 ≤ x ⬝ᵥ (correlatedPairMarginal k *ᵥ x) := by
  obtain ⟨hdir, hunit, _⟩ := correlatedPair_direction_moments k
  simpa only [star_trivial, hdir, hunit, mul_one, sq] using
    (correlatedPairMarginal_posDef k).star_dotProduct_mulVec_mul_le x (correlatedPairDirection k)

/-- The rank-one cross block with correlation 9/10 defines a valid joint covariance. -/
theorem correlatedPairCovariance_posSemidef (k l : ℕ) :
    (correlatedPairCovariance k l).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (correlatedPairMarginal_posDef k).isHermitian.fromBlocks
      (conjTranspose_eq_transpose_of_trivial _) (correlatedPairMarginal_posDef l).isHermitian
  intro z
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  let B := (correlatedPairCovariance k l).toBlocks₁₂
  have hleft := signal_quadratic_bound k x
  have hright := signal_quadratic_bound l y
  have hcross := cross_form k l x y
  have hsym : y ⬝ᵥ (Bᵀ *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
    exact dotProduct_transpose_mulVec B y x
  rw [star_trivial, correlatedPairCovariance, fromBlocks_mulVec, dotProduct_block]
  change 0 ≤ x ⬝ᵥ (_ + B *ᵥ y) + y ⬝ᵥ (Bᵀ *ᵥ x + _)
  rw [dotProduct_add, dotProduct_add, hsym]
  change x ⬝ᵥ (B *ᵥ y) = _ at hcross
  rw [hcross]
  nlinarith only [hleft, hright, sq_nonneg ((x ⬝ᵥ correlatedPairSignal k) +
    (y ⬝ᵥ correlatedPairSignal l)), sq_nonneg (x ⬝ᵥ correlatedPairSignal k),
    sq_nonneg (y ⬝ᵥ correlatedPairSignal l)]

section Bounds

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The marginal covariance lies between I and 4I in the Löwner order in every dimension. -/
theorem correlatedPairMarginal_bounds (k : ℕ) :
    1 ≤ correlatedPairMarginal k ∧ correlatedPairMarginal k ≤ (4:ℝ) • 1 := by
  let I : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := 1
  let B := fromBlocks ((5/2:ℝ) • I) ((3/2:ℝ) • I) ((3/2:ℝ) • I) ((5/2:ℝ) • I)
  -- The lower and upper differences are Gram matrices of the sum and difference of each pair.
  have hlo : B - 1 = (3/2:ℝ) • (fromRows I I * (fromRows I I)ᴴ) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_fromRows, fromRows_mul_fromCols]
    ext (i|i) (j|j) <;> simp [B, I, Matrix.one_apply] <;> split_ifs <;> norm_num
  have hhi : (4:ℝ) • 1 - B = (3/2:ℝ) • (fromRows I (-I) * (fromRows I (-I))ᴴ) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_fromRows, fromRows_mul_fromCols]
    ext (i|i) (j|j) <;> simp [B, I, Matrix.one_apply] <;> split_ifs <;> norm_num
  have h₁ : (B-1).PosSemidef := hlo ▸
    (posSemidef_self_mul_conjTranspose _).smul (by norm_num : (0:ℝ) ≤ 3/2)
  have h₄ : ((4:ℝ) • 1-B).PosSemidef := hhi ▸
    (posSemidef_self_mul_conjTranspose _).smul (by norm_num : (0:ℝ) ≤ 3/2)
  constructor
  · apply Matrix.le_iff.mpr
    simpa only [B, I, correlatedPairMarginal, correlatedPairBlock, submatrix_sub, Pi.sub_apply,
      submatrix_one_equiv] using! h₁.submatrix (correlatedPairHalves k).symm
  · apply Matrix.le_iff.mpr
    simpa only [B, I, correlatedPairMarginal, correlatedPairBlock, submatrix_sub, submatrix_smul,
      Pi.sub_apply, Pi.smul_apply, submatrix_one_equiv] using! h₄.submatrix (correlatedPairHalves k).symm

/-- The full covariance has Euclidean operator norm at most 4(1+9/10). -/
theorem correlatedPairCovariance_norm_le (k l : ℕ) : ‖correlatedPairCovariance k l‖ ≤ 38/5 := by
  let S := correlatedPairCovariance k l
  have hS : S.PosSemidef := correlatedPairCovariance_posSemidef k l
  have upper (j : ℕ) (v : CorrelatedPairIndex j → ℝ) :
      v ⬝ᵥ (correlatedPairMarginal j *ᵥ v) ≤ 4 * (v ⬝ᵥ v) := by
    have h := (Matrix.le_iff.mp (correlatedPairMarginal_bounds j).2).dotProduct_mulVec_nonneg v
    simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] using h
  have hquad : ∀ z, z ⬝ᵥ (S *ᵥ z) ≤ (38/5:ℝ) * (z ⬝ᵥ z) := by
    intro z
    let x := z ∘ Sum.inl
    let y := z ∘ Sum.inr
    let B := S.toBlocks₁₂
    have hab := cross_form k l x y
    change x ⬝ᵥ (B *ᵥ y) = _ at hab
    rw [show z ⬝ᵥ z = x ⬝ᵥ x + y ⬝ᵥ y from dotProduct_block z z]
    unfold S correlatedPairCovariance
    rw [fromBlocks_mulVec, dotProduct_block]
    change x ⬝ᵥ (_ + B *ᵥ y) + y ⬝ᵥ (Bᵀ *ᵥ x + _) ≤ _
    rw [dotProduct_add, dotProduct_add, dotProduct_transpose_mulVec, hab]
    nlinarith only [upper k x, upper l y, signal_quadratic_bound k x, signal_quadratic_bound l y,
      sq_nonneg ((x ⬝ᵥ correlatedPairSignal k) - (y ⬝ᵥ correlatedPairSignal l))]
  let h := hS.isHermitian
  have he (i) := hquad (h.eigenvectorBasis i)
  simp only [h.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, dot_self_eq_normSq,
    toLp_ofLp, OrthonormalBasis.norm_eq_one, one_pow, mul_one] at he
  calc
    ‖S‖ = ‖diagonal h.eigenvalues‖ := by
      conv_lhs => rw [h.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
        ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    _ ≤ _ := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hS.eigenvalues_nonneg i)] using he i

/-- The full continuous path is nonempty and compact, and both penalties lie in [1/500,3/10]. -/
theorem correlatedPairPath_properties : correlatedPairPath.Nonempty ∧ IsCompact correlatedPairPath ∧
    ∀ z ∈ correlatedPairPath, z.1 ∈ Icc (1/500:ℝ) (3/10) ∧ z.2 ∈ Icc (1/500:ℝ) (3/10) := by
  refine ⟨⟨_, 1, ⟨by norm_num, le_rfl⟩, rfl⟩, isCompact_Icc.image (by fun_prop), ?_⟩
  rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
  exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩

end Bounds

section Sampling

variable {k l : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => CorrelatedPairIndex (k n) ⊕ CorrelatedPairIndex (l n)

/-- On the entire correlated-pair penalty path, the leading root is uniformly positive and its
gap is at least 1/200, simultaneously for known means and sample centering with probability
tending to one. The only external theorem used is Bao et al.'s Gaussian null edge bound. -/
theorem correlatedPair_uniform_separation (hBao : BaoGaussianNullUpperEdge)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n))
    (μ : ∀ n, EuclideanSpace ℝ (J n)) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n)
      (correlatedPairCovariance (k n) (l n))) (P n))
    (hx : Tendsto (fun n ↦ (((k n+1)+(k n+1) : ℕ) : ℝ)/n) atTop (𝓝 (1/10:ℝ)))
    (hy : Tendsto (fun n ↦ (((l n+1)+(l n+1) : ℕ) : ℝ)/n) atTop (𝓝 (3/10:ℝ))) :
    Tendsto (fun n ↦ (P n).real {ω | ∀ c : Bool, uniformRidgeSeparation
      (ccaAnalysisRows (R n) (μ n) c ω) (by simp; omega)
      correlatedPairPath (1/200)}) atTop (𝓝 1) := by
  let S := fun n ↦ correlatedPairCovariance (k n) (l n)
  let a := fun n ↦ correlatedPairDirection (k n)
  let b := fun n ↦ correlatedPairDirection (l n)
  let u := fun n ↦ correlatedPairSignal (k n)
  let v := fun n ↦ (9/10:ℝ) • correlatedPairSignal (l n)
  have hxpd n : (S n).toBlocks₁₁.PosDef := correlatedPairMarginal_posDef (k n)
  have hypd n : (S n).toBlocks₂₂.PosDef := correlatedPairMarginal_posDef (l n)
  have hxy n : (S n).toBlocks₁₂ = vecMulVec (u n) (v n) := rfl
  have hn n : u n ≠ 0 := by
    intro h
    have hunit : a n ⬝ᵥ u n = 1 := (correlatedPair_direction_moments (k n)).2.1
    simp [h] at hunit
  choose A hA hAu using fun n ↦ exists_isUnit_transpose_mulVec_eq_first (u n) (hn n)
  have hxx n : a n ⬝ᵥ ((S n).toBlocks₁₁ *ᵥ a n) = 1 := by
    obtain ⟨hm, hu, _⟩ := correlatedPair_direction_moments (k n)
    exact (congrArg (dotProduct (a n)) hm).trans hu
  have hyy n : b n ⬝ᵥ ((S n).toBlocks₂₂ *ᵥ b n) = 1 := by
    obtain ⟨hm, hu, _⟩ := correlatedPair_direction_moments (l n)
    exact (congrArg (dotProduct (b n)) hm).trans hu
  have hab n : a n ⬝ᵥ ((S n).toBlocks₁₂ *ᵥ b n) = 9/10 := by
    rw [cross_form (k n) (l n) (a n) (b n), (correlatedPair_direction_moments (k n)).2.1,
      (correlatedPair_direction_moments (l n)).2.1, mul_one, mul_one]
  have hnorm (j : ℕ → ℕ) : Tendsto (fun n ↦ ‖toLp 2 (correlatedPairDirection (j n))‖^2)
      atTop (𝓝 (5/8:ℝ)) := by
    simp_rw [(correlatedPair_direction_moments _).2.2]
    exact tendsto_const_nhds
  have hK : correlatedPairPath.Nonempty := ⟨_, 1, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hc : ∀ s ∈ correlatedPairPath,
      0 < s.1 ∧ 0 < s.2 ∧ s.1 ≤ 1/10 ∧ s.2 ≤ 3/10 := by
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    dsimp
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hp : (0:ℝ) < 1/10 := by norm_num
  have hq : (0:ℝ) < 3/10 := by norm_num
  have hs : (1/10:ℝ) + 3/10 < 1 := by norm_num
  have hed := gaussian_null_edges_of_standard_upper_edge
    (p := fun n ↦ (k n+1)+k n) (q := fun n ↦ (l n+1)+l n) P R μ S
    (fun n ↦ correlatedPairCovariance_posSemidef (k n) (l n)) hxpd hypd hi hl u v hxy
    A hA hAu hx hy hp hq hs (standardGaussianCCAUpperEdge_of_bao hBao hp hq hs)
  exact gaussian_uniform_separation_of_null_edge
    (p := fun n ↦ (k n+1)+k n) (q := fun n ↦ (l n+1)+l n) P R μ S
    (fun n ↦ correlatedPairCovariance_posSemidef (k n) (l n)) hxpd hypd hi hl
    u a v b hxy A hA hAu (by norm_num : (0:ℝ) < 9/10) hxx hyy hab (hnorm k) (hnorm l)
    hx hy hp hq hs correlatedPairPath hK hc hed (1/200) (by norm_num)
    (lt_trans (by norm_num : (1/200:ℝ) < 1/100) correlatedPair_gap_margin)

end Sampling

end Papers.arxiv_2612_50207
