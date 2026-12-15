/-
Copyright (c) 2026 Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang
-/
module

public import Papers.arxiv_2606_18867.Whitening

/-!
# Near-optimality of ridge on a fixed support (Lemmas B.3, B.4, Theorem B.1)

Whitened coordinates `u = Σ_SS^{1/2} η`: `u*_S = Σ_SS^{1/2} η*_S`,
`u^LS_S = Σ_SS^{1/2} θ^LS_S(S)`, `u_{λ,S} = Σ_SS^{1/2} θ^OR_S(λ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix

open scoped MatrixOrder

/-! ### Whitening toolkit -/

section Toolkit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `A^{1/2} A^{1/2} = A` for `A ⪰ 0`. -/
theorem msqrt_mul_self {A : Matrix n n ℝ} (hA : A.PosSemidef) : msqrt A * msqrt A = A := by
  rw [msqrt_def]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg

/-- `A^{1/2} ⪰ 0`. -/
theorem msqrt_posSemidef (A : Matrix n n ℝ) : (msqrt A).PosSemidef := by
  rw [msqrt_def]; exact (CFC.sqrt_nonneg A).posSemidef

/-- `A^{1/2}` is symmetric. -/
theorem msqrt_isSymm (A : Matrix n n ℝ) : (msqrt A).IsSymm :=
  posSemidef_isSymm (msqrt_posSemidef A)

/-- `A^{1/2}` is invertible for `A ≻ 0`. -/
theorem msqrt_det_isUnit {A : Matrix n n ℝ} (hA : A.PosDef) : IsUnit (msqrt A).det := by
  have h : IsUnit (msqrt A * msqrt A).det := by
    rw [msqrt_mul_self hA.posSemidef]; exact hA.isUnit.map Matrix.detMonoidHom
  rw [det_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- `(A⁻¹)^{1/2} A^{1/2} = 1` for `A ≻ 0`. -/
theorem msqrt_inv_mul {A : Matrix n n ℝ} (hA : A.PosDef) : msqrt A⁻¹ * msqrt A = 1 := by
  rw [msqrt_def A⁻¹, ← hA.posSemidef.inv_sqrt, ← msqrt_def]
  exact nonsing_inv_mul _ (msqrt_det_isUnit hA)

/-- `A^{1/2} (A⁻¹)^{1/2} = 1` for `A ≻ 0`. -/
theorem mul_msqrt_inv {A : Matrix n n ℝ} (hA : A.PosDef) : msqrt A * msqrt A⁻¹ = 1 := by
  rw [msqrt_def A⁻¹, ← hA.posSemidef.inv_sqrt, ← msqrt_def]
  exact mul_nonsing_inv _ (msqrt_det_isUnit hA)

omit [DecidableEq n] in
/-- Cauchy–Schwarz: `|v ⬝ w| ≤ ‖v‖₂ ‖w‖₂`. -/
theorem abs_dotProduct_le (v w : n → ℝ) : |v ⬝ᵥ w| ≤ l2norm v * l2norm w := by
  have := abs_real_inner_le_norm (WithLp.toLp 2 v : EuclideanSpace ℝ n) (WithLp.toLp 2 w)
  simpa [l2norm_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using this

/-- `‖M v‖₂ ≤ ‖M‖_op ‖v‖₂`. -/
theorem l2norm_mulVec_le (M : Matrix n n ℝ) (v : n → ℝ) :
    l2norm (M *ᵥ v) ≤ opNorm M * l2norm v := by
  rw [l2norm_def, l2norm_def, opNorm_def, ← toEuclideanCLM_toLp]
  exact ContinuousLinearMap.le_opNorm _ _

omit [DecidableEq n] in
/-- `‖c v‖₂ = |c| ‖v‖₂`. -/
theorem l2norm_smul (c : ℝ) (v : n → ℝ) : l2norm (c • v) = |c| * l2norm v := by
  rw [l2norm_def, l2norm_def, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

omit [DecidableEq n] in
/-- Triangle inequality for `‖·‖₂`. -/
theorem l2norm_add_le (v w : n → ℝ) : l2norm (v + w) ≤ l2norm v + l2norm w := by
  rw [l2norm_def, l2norm_def, l2norm_def, WithLp.toLp_add]; exact norm_add_le _ _

end Toolkit

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

/-- `Σ_SS^{1/2} Σ_SS^{1/2} = Σ_SS`. -/
theorem sqrtSS_mul_self (S : Finset ι) : D.sqrtSS S * D.sqrtSS S = bSS D.Sig S := by
  rw [sqrtSS_def]; exact msqrt_mul_self (bSS_posDef D.Sig_posDef S).posSemidef

/-- `Σ_SS^{-1/2} Σ_SS^{1/2} = 1`. -/
theorem invSqrtSS_mul_sqrtSS (S : Finset ι) : D.invSqrtSS S * D.sqrtSS S = 1 := by
  rw [sqrtSS_def, invSqrtSS_def]; exact msqrt_inv_mul (bSS_posDef D.Sig_posDef S)

/-- `Σ_SS^{1/2} Σ_SS^{-1/2} = 1`. -/
theorem sqrtSS_mul_invSqrtSS (S : Finset ι) : D.sqrtSS S * D.invSqrtSS S = 1 := by
  rw [sqrtSS_def, invSqrtSS_def]; exact mul_msqrt_inv (bSS_posDef D.Sig_posDef S)

/-- `Σ_SS^{1/2}` is symmetric. -/
theorem sqrtSS_isSymm (S : Finset ι) : (D.sqrtSS S).IsSymm := by
  rw [sqrtSS_def]; exact msqrt_isSymm _

/-- `Σ_SS^{-1/2}` is symmetric. -/
theorem invSqrtSS_isSymm (S : Finset ι) : (D.invSqrtSS S).IsSymm := by
  rw [invSqrtSS_def]; exact msqrt_isSymm _

/-- `(Σ_SS^{1/2} x) ⬝ z = x ⬝ (Σ_SS^{1/2} z)`. -/
theorem sqrtSS_dotProduct (S : Finset ι) (x z : S → ℝ) :
    (D.sqrtSS S *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (D.sqrtSS S *ᵥ z) := by
  rw [dotProduct_comm, dotProduct_mulVec_comm (D.sqrtSS_isSymm S)]

/-- `(Σ_SS^{1/2} x) ⬝ (Σ_SS^{1/2} y) = xᵀ Σ_SS y`. -/
theorem sqrtSS_dotProduct_sqrtSS (S : Finset ι) (x y : S → ℝ) :
    (D.sqrtSS S *ᵥ x) ⬝ᵥ (D.sqrtSS S *ᵥ y) = x ⬝ᵥ (bSS D.Sig S *ᵥ y) := by
  rw [sqrtSS_dotProduct, mulVec_mulVec, sqrtSS_mul_self]

/-- `(Σ_SS^{1/2} x) ⬝ (Σ_SS^{-1/2} r) = x ⬝ r`. -/
theorem sqrtSS_dotProduct_invSqrtSS (S : Finset ι) (x r : S → ℝ) :
    (D.sqrtSS S *ᵥ x) ⬝ᵥ (D.invSqrtSS S *ᵥ r) = x ⬝ᵥ r := by
  rw [sqrtSS_dotProduct, mulVec_mulVec, sqrtSS_mul_invSqrtSS, one_mulVec]

/-- `‖Σ_SS^{1/2} x‖₂² = xᵀ Σ_SS x`. -/
theorem l2norm_sqrtSS_sq (S : Finset ι) (x : S → ℝ) :
    l2norm (D.sqrtSS S *ᵥ x) ^ 2 = qf (bSS D.Sig S) x := by
  rw [l2norm_sq, sqrtSS_dotProduct_sqrtSS, qf_def]

/-- `Σ_SS^{-1/2} Σ_SS t = Σ_SS^{1/2} t`. -/
theorem invSqrtSS_mulVec_Sig (S : Finset ι) (t : S → ℝ) :
    D.invSqrtSS S *ᵥ (bSS D.Sig S *ᵥ t) = D.sqrtSS S *ᵥ t := by
  rw [← sqrtSS_mul_self, mulVec_mulVec, ← Matrix.mul_assoc, invSqrtSS_mul_sqrtSS, one_mul]

/-- Whitening of the `H⁻¹_SS` bilinear form:
`xᵀ H⁻¹_SS y = (Σ_SS^{1/2} x)ᵀ (Σ_SS^{-1/2} H⁻¹_SS Σ_SS^{-1/2}) (Σ_SS^{1/2} y)`. -/
theorem dotProduct_K_eq (S : Finset ι) (x y : S → ℝ) :
    x ⬝ᵥ (bSS D.K S *ᵥ y) = (D.sqrtSS S *ᵥ x) ⬝ᵥ
      ((D.invSqrtSS S * bSS D.K S * D.invSqrtSS S) *ᵥ (D.sqrtSS S *ᵥ y)) := by
  rw [mulVec_mulVec, Matrix.mul_assoc, invSqrtSS_mul_sqrtSS, Matrix.mul_one, ← mulVec_mulVec,
    sqrtSS_dotProduct_invSqrtSS]

/-- `|xᵀ H⁻¹_SS y| ≤ κ ‖Σ_SS^{1/2} x‖₂ ‖Σ_SS^{1/2} y‖₂` with
`κ = ‖Σ_SS^{-1/2} H⁻¹_SS Σ_SS^{-1/2}‖_op`. -/
theorem abs_dotProduct_K_le (S : Finset ι) (x y : S → ℝ) :
    |x ⬝ᵥ (bSS D.K S *ᵥ y)| ≤
      D.kappaW S * l2norm (D.sqrtSS S *ᵥ x) * l2norm (D.sqrtSS S *ᵥ y) := by
  rw [dotProduct_K_eq, kappaW_def]
  refine (abs_dotProduct_le _ _).trans ?_
  calc _ ≤ l2norm (D.sqrtSS S *ᵥ x) *
        (opNorm (D.invSqrtSS S * bSS D.K S * D.invSqrtSS S) * l2norm (D.sqrtSS S *ᵥ y)) :=
        mul_le_mul_of_nonneg_left (l2norm_mulVec_le _ _) (l2norm_nonneg _)
    _ = _ := by ring

/-- `0 ≤ ‖Σ_SS^{-1/2} H⁻¹_SS Σ_SS^{-1/2}‖_op`. -/
theorem kappaW_nonneg (S : Finset ι) : 0 ≤ D.kappaW S := by
  rw [kappaW_def]; exact opNorm_nonneg _

/-- If `xᵀ Σ_SS x ≤ x ⬝ r` then `‖Σ_SS^{1/2} x‖₂ ≤ ‖Σ_SS^{-1/2} r‖₂`. -/
theorem l2norm_sqrtSS_le (S : Finset ι) {x r : S → ℝ} (h : qf (bSS D.Sig S) x ≤ x ⬝ᵥ r) :
    l2norm (D.sqrtSS S *ᵥ x) ≤ l2norm (D.invSqrtSS S *ᵥ r) := by
  have h1 := D.l2norm_sqrtSS_sq S x
  have h2 := abs_dotProduct_le (D.sqrtSS S *ᵥ x) (D.invSqrtSS S *ᵥ r)
  rw [sqrtSS_dotProduct_invSqrtSS] at h2
  have h3 := le_abs_self (x ⬝ᵥ r)
  have h4 := l2norm_nonneg (D.sqrtSS S *ᵥ x)
  have h5 := l2norm_nonneg (D.invSqrtSS S *ᵥ r)
  nlinarith

/-- Resolvent contraction: `‖u_{λ,S}‖₂ ≤ ‖u^LS_S‖₂` for `λ ≥ 0`. -/
theorem l2norm_sqrtSS_thetaORSS_le (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    l2norm (D.sqrtSS S *ᵥ D.thetaORSS S lam) ≤ D.normLS S := by
  rw [normLS_def, ← D.invSqrtSS_mulVec_Sig S (D.thetaLSS S)]
  apply l2norm_sqrtSS_le
  have h := D.bSS_Sig_add_mulVec_thetaORSS S hlam
  rw [← h, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    qf_def]
  have := dotProduct_self_star_nonneg (D.thetaORSS S lam)
  simp only [star_trivial] at this
  nlinarith

/-- `‖u*_S‖₂ ≤ ‖u^LS_S‖₂` (from the generalised-ridge form of Lemma B.2). -/
theorem l2norm_sqrtSS_oracleS_le (S : Finset ι) :
    l2norm (D.sqrtSS S *ᵥ D.oracleS S) ≤ D.normLS S := by
  rw [normLS_def, ← D.invSqrtSS_mulVec_Sig S (D.thetaLSS S)]
  apply l2norm_sqrtSS_le
  rw [← D.lemB2_oracle_gr S, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, qf_def]
  have h1 := D.alphaS_nonneg S
  have h2 := qf_nonneg (bSS_posDef D.K_posDef S).posSemidef (D.oracleS S)
  rw [qf_def] at h2
  nlinarith

/-- The error equation `(Σ_SS + α_S γ I)(θ^OR_S(α_S γ) − η*_S) = α_S (H⁻¹_SS − γ I) η*_S`. -/
theorem bSS_Sig_add_mulVec_sub_oracleS (S : Finset ι) {γ : ℝ} (hγ : 0 ≤ γ) :
    (bSS D.Sig S + (D.alphaS S * γ) • 1) *ᵥ (D.thetaORSS S (D.alphaS S * γ) - D.oracleS S) =
      D.alphaS S • ((bSS D.K S - γ • 1) *ᵥ D.oracleS S) := by
  have hlam : 0 ≤ D.alphaS S * γ := mul_nonneg (D.alphaS_nonneg S) hγ
  rw [mulVec_sub, D.bSS_Sig_add_mulVec_thetaORSS S hlam, ← D.lemB2_oracle_gr S]
  simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, smul_sub, smul_smul]
  abel

/-- **Lemma B.3** (distance from the oracle to the ordinary ridge path): for `γ ≥ 0` and
`λ = α_S γ`, `‖u_{λ,S} − u*_S‖₂ ≤ α_S ‖Σ_SS^{-1/2}(H⁻¹_SS − γ I)Σ_SS^{-1/2} u*_S‖₂`. -/
theorem lemB3_ridge_path_distance (S : Finset ι) {γ : ℝ} (hγ : 0 ≤ γ) :
    l2norm (D.sqrtSS S *ᵥ (D.thetaORSS S (D.alphaS S * γ) - D.oracleS S)) ≤
      D.alphaS S * l2norm (D.hetOp S γ *ᵥ (D.sqrtSS S *ᵥ D.oracleS S)) := by
  set e := D.thetaORSS S (D.alphaS S * γ) - D.oracleS S
  have hlam : 0 ≤ D.alphaS S * γ := mul_nonneg (D.alphaS_nonneg S) hγ
  have he := D.bSS_Sig_add_mulVec_sub_oracleS S hγ
  have hle : qf (bSS D.Sig S) e ≤ e ⬝ᵥ (D.alphaS S • ((bSS D.K S - γ • 1) *ᵥ D.oracleS S)) := by
    rw [← he, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      qf_def]
    have := dotProduct_self_star_nonneg e
    simp only [star_trivial] at this
    nlinarith
  refine (D.l2norm_sqrtSS_le S hle).trans (le_of_eq ?_)
  rw [mulVec_smul, l2norm_smul, abs_of_nonneg (D.alphaS_nonneg S), hetOp_def]
  simp only [mulVec_mulVec, Matrix.mul_assoc, invSqrtSS_mul_sqrtSS, Matrix.mul_one]

/-- **Lemma B.3**, consequence:
`inf_{λ ≥ 0} ‖u_{λ,S} − u*_S‖₂ ≤ α_S δ_H(S) ‖u*_S‖₂`. -/
theorem lemB3_inf (S : Finset ι) :
    sInf ((fun lam => l2norm (D.sqrtSS S *ᵥ (D.thetaORSS S lam - D.oracleS S))) '' Set.Ici 0) ≤
      D.alphaS S * D.deltaH S * l2norm (D.sqrtSS S *ᵥ D.oracleS S) := by
  set I := sInf ((fun lam => l2norm (D.sqrtSS S *ᵥ (D.thetaORSS S lam - D.oracleS S))) ''
    Set.Ici 0)
  set c := D.alphaS S * l2norm (D.sqrtSS S *ᵥ D.oracleS S)
  have hbdd : BddBelow ((fun lam => l2norm (D.sqrtSS S *ᵥ (D.thetaORSS S lam - D.oracleS S))) ''
      Set.Ici 0) := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact l2norm_nonneg _⟩
  have hc : 0 ≤ c := mul_nonneg (D.alphaS_nonneg S) (l2norm_nonneg _)
  have key : ∀ γ, 0 ≤ γ → I ≤ c * opNorm (D.hetOp S γ) := by
    intro γ hγ
    have h1 : I ≤ l2norm (D.sqrtSS S *ᵥ (D.thetaORSS S (D.alphaS S * γ) - D.oracleS S)) :=
      csInf_le hbdd ⟨_, mul_nonneg (D.alphaS_nonneg S) hγ, rfl⟩
    refine h1.trans ((D.lemB3_ridge_path_distance S hγ).trans ?_)
    calc _ ≤ D.alphaS S * (opNorm (D.hetOp S γ) * l2norm (D.sqrtSS S *ᵥ D.oracleS S)) :=
          mul_le_mul_of_nonneg_left (l2norm_mulVec_le _ _) (D.alphaS_nonneg S)
      _ = _ := by simp only [c]; ring
  have hgoal : D.alphaS S * D.deltaH S * l2norm (D.sqrtSS S *ᵥ D.oracleS S) = c * D.deltaH S := by
    simp only [c]; ring
  rw [hgoal]
  rcases hc.eq_or_lt with h0 | hpos
  · have := key 0 le_rfl
    rw [← h0] at this ⊢
    simpa using this
  · have hδ : I / c ≤ D.deltaH S := by
      rw [deltaH_def]
      refine le_csInf ⟨_, 0, le_rfl, rfl⟩ ?_
      rintro _ ⟨γ, hγ, rfl⟩
      rw [div_le_iff₀ hpos, mul_comm]
      exact key γ hγ
    rwa [div_le_iff₀ hpos, mul_comm] at hδ

/-- Exact second-order expansion of the strategic-burden objective around the oracle (proof of
**Lemma B.4**): with `q* = η*_Sᵀ H⁻¹_SS η*_S`, `Γ-obj(η*_S + v) − Γ-obj(η*_S) =
vᵀ Σ_SS v + 2 q* vᵀ H⁻¹_SS v + ((2 η*_S + v)ᵀ H⁻¹_SS v)²`. -/
theorem gammaObj_add_oracleS (S : Finset ι) (v : S → ℝ) :
    D.gammaObj S (D.oracleS S + v) - D.gammaObj S (D.oracleS S) =
      qf (bSS D.Sig S) v + 2 * qf (bSS D.K S) (D.oracleS S) * qf (bSS D.K S) v +
        (((2 : ℝ) • D.oracleS S + v) ⬝ᵥ (bSS D.K S *ᵥ v)) ^ 2 := by
  have hA := bSS_isSymm D.Sig_isSymm S
  have hK := bSS_isSymm D.K_isSymm S
  have hst : bSS D.Sig S *ᵥ (D.oracleS S - D.thetaLSS S) =
      -(D.alphaS S • (bSS D.K S *ᵥ D.oracleS S)) := by
    rw [mulVec_sub, ← D.lemB2_oracle_gr S, add_mulVec, smul_mulVec]; abel
  have h1 : (D.oracleS S - D.thetaLSS S) ⬝ᵥ (bSS D.Sig S *ᵥ v) =
      -(D.alphaS S * (D.oracleS S ⬝ᵥ (bSS D.K S *ᵥ v))) := by
    rw [dotProduct_mulVec_comm hA, hst, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec_comm hK]
  have h2 : D.oracleS S + v - D.thetaLSS S = (D.oracleS S - D.thetaLSS S) + v := by abel
  rw [gammaObj_def, gammaObj_def, h2, qf_add hA, qf_add hK, h1, alphaS_def, add_dotProduct,
    smul_dotProduct, smul_eq_mul, ← qf_def (bSS D.K S) v]
  ring

/-- `u*_Sᵀ H⁻¹_SS u*_S ≤ κ_W(S) R(S)²` for the support-restricted oracle. -/
theorem qf_K_oracleS_le (S : Finset ι) :
    qf (bSS D.K S) (D.oracleS S) ≤ D.kappaW S * D.normLS S ^ 2 := by
  have hu := D.l2norm_sqrtSS_oracleS_le S
  have hu0 := l2norm_nonneg (D.sqrtSS S *ᵥ D.oracleS S)
  have := D.abs_dotProduct_K_le S (D.oracleS S) (D.oracleS S)
  rw [← qf_def] at this
  calc qf (bSS D.K S) (D.oracleS S) ≤
        D.kappaW S * l2norm (D.sqrtSS S *ᵥ D.oracleS S) *
          l2norm (D.sqrtSS S *ᵥ D.oracleS S) :=
        (le_abs_self _).trans this
    _ ≤ D.kappaW S * D.normLS S * D.normLS S := by
        have := D.kappaW_nonneg S
        have : 0 ≤ D.normLS S := hu0.trans hu
        gcongr
    _ = D.kappaW S * D.normLS S ^ 2 := by ring

/-- `α_S ≤ 2 κ_W(S) R(S)²`. -/
theorem alphaS_le (S : Finset ι) : D.alphaS S ≤ 2 * D.kappaW S * D.normLS S ^ 2 := by
  rw [alphaS_def]
  linarith [D.qf_K_oracleS_le S]

/-- **Lemma B.4** (curvature bound on the fixed support): for every `λ ≥ 0`,
`MSE_strat(θ^OR(S, λ)) − OPT~(S) ≤ L_H(S) ‖u_{λ,S} − u*_S‖²₂`. -/
theorem lemB4_curvature (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    D.Phi S lam - D.OPTtS S ≤
      D.LH S * l2norm (D.sqrtSS S *ᵥ (D.thetaORSS S lam - D.oracleS S)) ^ 2 := by
  set v := D.thetaORSS S lam - D.oracleS S
  set κ := D.kappaW S
  set R := D.normLS S
  set N := l2norm (D.sqrtSS S *ᵥ v)
  have hκ := D.kappaW_nonneg S
  have hN := l2norm_nonneg (D.sqrtSS S *ᵥ v)
  have hR1 := D.l2norm_sqrtSS_thetaORSS_le S hlam
  have hR2 := D.l2norm_sqrtSS_oracleS_le S
  have hRu := l2norm_nonneg (D.sqrtSS S *ᵥ D.oracleS S)
  have hRt := l2norm_nonneg (D.sqrtSS S *ᵥ D.thetaORSS S lam)
  have hR : 0 ≤ R := hRu.trans hR2
  have hth : D.thetaORSS S lam = D.oracleS S + v := by simp only [v]; abel
  have hdiff : D.Phi S lam - D.OPTtS S =
      D.gammaObj S (D.oracleS S + v) - D.gammaObj S (D.oracleS S) := by
    rw [Phi_def, thetaORS_def, ← mse0_extend_oracleS, mse0_extend, mse0_extend, ← hth]
    ring
  rw [hdiff, gammaObj_add_oracleS, LH_def, ← D.l2norm_sqrtSS_sq S v]
  -- the three bounds
  set q := qf (bSS D.K S) (D.oracleS S)
  set c := qf (bSS D.K S) v
  set a := ((2 : ℝ) • D.oracleS S + v) ⬝ᵥ (bSS D.K S *ᵥ v)
  have hq0 : 0 ≤ q := qf_nonneg (bSS_posDef D.K_posDef S).posSemidef _
  have hc0 : 0 ≤ c := qf_nonneg (bSS_posDef D.K_posDef S).posSemidef _
  have hq : q ≤ κ * R ^ 2 := D.qf_K_oracleS_le S
  have hc : c ≤ κ * N ^ 2 := by
    have := D.abs_dotProduct_K_le S v v
    rw [← qf_def] at this
    calc c ≤ κ * N * N := (le_abs_self c).trans this
      _ = κ * N ^ 2 := by ring
  have ha : |a| ≤ κ * (2 * R) * N := by
    have h2 : (2 : ℝ) • D.oracleS S + v = D.thetaORSS S lam + D.oracleS S := by
      rw [hth, two_smul]; abel
    have e : a = (D.thetaORSS S lam + D.oracleS S) ⬝ᵥ (bSS D.K S *ᵥ v) := by
      simp only [a]; rw [h2]
    have := D.abs_dotProduct_K_le S (D.thetaORSS S lam + D.oracleS S) v
    rw [mulVec_add] at this
    rw [e]
    refine this.trans ?_
    have h3 := l2norm_add_le (D.sqrtSS S *ᵥ D.thetaORSS S lam) (D.sqrtSS S *ᵥ D.oracleS S)
    gcongr
    linarith
  have ha2 : a ^ 2 ≤ (κ * (2 * R) * N) ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hqc : q * c ≤ (κ * R ^ 2) * (κ * N ^ 2) :=
    mul_le_mul hq hc hc0 (mul_nonneg hκ (sq_nonneg R))
  nlinarith

/-- The bound of Theorem B.1 for a single `γ ≥ 0`:
`min_{λ ≥ 0} MSE_strat(θ^OR(S, λ)) − OPT~(S) ≤ C_H(S) ‖H⁻¹_SS-heterogeneity at γ‖²_op`, obtained
at `λ = α_S γ` from Lemmas B.3 and B.4. -/
theorem ridgeMin_sub_OPTtS_le (S : Finset ι) {γ : ℝ} (hγ : 0 ≤ γ) :
    D.ridgeMin S - D.OPTtS S ≤ D.CH S * opNorm (D.hetOp S γ) ^ 2 := by
  set κ := D.kappaW S
  set R := D.normLS S
  have hLH : 0 ≤ D.LH S := by rw [LH_def]; positivity
  have hκ := D.kappaW_nonneg S
  have hu := D.l2norm_sqrtSS_oracleS_le S
  have hu0 := l2norm_nonneg (D.sqrtSS S *ᵥ D.oracleS S)
  have hR : 0 ≤ R := hu0.trans hu
  have hα0 := D.alphaS_nonneg S
  have hα : D.alphaS S ≤ 2 * κ * R ^ 2 := D.alphaS_le S
  have hg := opNorm_nonneg (D.hetOp S γ)
  have hlam : 0 ≤ D.alphaS S * γ := mul_nonneg hα0 hγ
  have h1 : D.ridgeMin S - D.OPTtS S ≤ D.Phi S (D.alphaS S * γ) - D.OPTtS S := by
    linarith [D.ridgeMin_le_Phi S hlam]
  have h2 := D.lemB4_curvature S hlam
  have h3 : l2norm (D.sqrtSS S *ᵥ (D.thetaORSS S (D.alphaS S * γ) - D.oracleS S)) ≤
      2 * κ * R ^ 3 * opNorm (D.hetOp S γ) := by
    refine (D.lemB3_ridge_path_distance S hγ).trans ?_
    calc _ ≤ D.alphaS S * (opNorm (D.hetOp S γ) * l2norm (D.sqrtSS S *ᵥ D.oracleS S)) :=
          mul_le_mul_of_nonneg_left (l2norm_mulVec_le _ _) hα0
      _ ≤ (2 * κ * R ^ 2) * (opNorm (D.hetOp S γ) * R) := by gcongr
      _ = _ := by ring
  have h4 : l2norm (D.sqrtSS S *ᵥ (D.thetaORSS S (D.alphaS S * γ) - D.oracleS S)) ^ 2 ≤
      (2 * κ * R ^ 3 * opNorm (D.hetOp S γ)) ^ 2 :=
    pow_le_pow_left₀ (l2norm_nonneg _) h3 2
  calc D.ridgeMin S - D.OPTtS S ≤ D.LH S * (2 * κ * R ^ 3 * opNorm (D.hetOp S γ)) ^ 2 :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left h4 hLH))
    _ = D.CH S * opNorm (D.hetOp S γ) ^ 2 := by rw [CH_def]; ring

/-- Passing a family of bounds `X ≤ C g(γ)²` (`γ ≥ 0`) to the infimum of `g ≥ 0` over `[0, ∞)`. -/
private theorem le_mul_sInf_sq {X C : ℝ} {g : ℝ → ℝ} (hC : 0 ≤ C) (hg : ∀ γ, 0 ≤ g γ)
    (key : ∀ γ, 0 ≤ γ → X ≤ C * g γ ^ 2) : X ≤ C * sInf (g '' Set.Ici 0) ^ 2 := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (mul_nonneg hC (sq_nonneg _))
  rcases hC.eq_or_lt with h0 | hCpos
  · have := key 0 le_rfl
    rw [← h0] at this ⊢
    simpa using this
  have hs : Real.sqrt (X / C) ≤ sInf (g '' Set.Ici 0) := by
    refine le_csInf ⟨_, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [Real.sqrt_le_left (hg γ), div_le_iff₀ hCpos, mul_comm]
    exact key γ hγ
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt (div_nonneg hX.le hC), div_le_iff₀ hCpos, mul_comm] at this
  exact this

/-- **Theorem B.1** (near-optimality of ridge on a fixed support):
`0 ≤ min_{λ ≥ 0} {MSE_strat(θ^OR(S, λ)) − OPT~(S)} ≤ C_H(S) δ_H(S)²`. -/
theorem thmB1_fixed_support (S : Finset ι) :
    0 ≤ D.ridgeMin S - D.OPTtS S ∧ D.ridgeMin S - D.OPTtS S ≤ D.CH S * D.deltaH S ^ 2 := by
  have hLH : 0 ≤ D.LH S := by rw [LH_def]; positivity
  have hCH : 0 ≤ D.CH S := by rw [CH_def]; positivity
  refine ⟨sub_nonneg.mpr (D.OPTtS_le_ridgeMin S), ?_⟩
  rw [deltaH_def]
  exact le_mul_sInf_sq hCH (fun γ => opNorm_nonneg (D.hetOp S γ))
    fun γ hγ => D.ridgeMin_sub_OPTtS_le S hγ

end StratData

end Papers.arxiv_2606_18867
