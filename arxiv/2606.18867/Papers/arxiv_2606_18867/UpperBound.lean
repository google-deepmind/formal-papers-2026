/-
Copyright (c) 2026 Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang
-/
module

public import Papers.arxiv_2606_18867.FixedSupport
public import Papers.arxiv_2606_18867.LowerBound
public import Papers.arxiv_2606_18867.RidgePath

/-!
# Upper bound on the excess strategic MSE (Theorem 2) and its consequences

* **Theorem 2** (Eq. (9)) and the `ε`-optimality condition following it;
* **Corollary B.1** and **Example 1** (zero heterogeneity gap under isotropic costs);
* **Proposition B.4** (exact fixed-support ridge optimality iff the oracle is an eigenvector of
  `H⁻¹_SS`);
* **Proposition B.5**, **Corollary B.2** and **Example 2** (the two-level cost model).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix

open scoped MatrixOrder

/-! ### The spectral norm of a diagonal matrix -/

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- The spectral norm of a real diagonal matrix is the sup norm of its diagonal. -/
theorem opNorm_diagonal (v : n → ℝ) : opNorm (diagonal v) = ‖v‖ := by
  rw [opNorm_def, l2_opNorm_toEuclideanCLM, l2_opNorm_diagonal]

/-- Each diagonal entry is bounded in modulus by the spectral norm. -/
theorem abs_le_opNorm_diagonal (v : n → ℝ) (i : n) : |v i| ≤ opNorm (diagonal v) := by
  rw [opNorm_diagonal, ← Real.norm_eq_abs]
  exact norm_le_pi_norm v i

/-- A uniform bound on the diagonal entries bounds the spectral norm. -/
theorem opNorm_diagonal_le {v : n → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) :
    opNorm (diagonal v) ≤ c := by
  rw [opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hc).2 fun i => by rw [Real.norm_eq_abs]; exact h i

/-- The spectral norm of the zero matrix is zero. -/
theorem opNorm_zero : opNorm (0 : Matrix n n ℝ) = 0 := by
  rw [opNorm_def, map_zero, norm_zero]

end Diagonal

/-! ### Blocks of scalar and diagonal matrices -/

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The `S`-block of a diagonal matrix is diagonal. -/
theorem bSS_diagonal (S : Finset ι) (d : ι → ℝ) :
    bSS (diagonal d) S = diagonal fun i : S => d i := by
  ext i j
  rw [bSS_apply]
  by_cases h : i = j
  · subst h
    rw [diagonal_apply_eq, diagonal_apply_eq]
  · have h' : (i : ι) ≠ j := fun e => h (Subtype.ext e)
    rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h']

omit [Fintype ι] in
/-- The `S`-block of `c I` is `c I`. -/
theorem bSS_smul_one (S : Finset ι) (c : ℝ) : bSS (c • (1 : Matrix ι ι ℝ)) S = c • 1 := by
  rw [smul_one_eq_diagonal, smul_one_eq_diagonal, bSS_diagonal]

omit [Fintype ι] in
/-- The `S`-block of `I` is `I`. -/
theorem bSS_one (S : Finset ι) : bSS (1 : Matrix ι ι ℝ) S = 1 := by
  simpa using bSS_smul_one S 1

end Blocks

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

/-! ### Theorem 2 -/

/-- **Theorem 2** (upper bound on the excess strategic MSE), Eq. (9): for every support `S`,
`min_{λ ≥ 0} MSE_strat(θ^OR(S, λ)) − OPT~ ≤ −(Γ([d]) − Γ(S)) + L_pred(S) + C_H(S) δ_H(S)²`. -/
theorem thm2_upper_bound (S : Finset ι) :
    D.ridgeMin S - D.OPTt ≤
      -(D.Gamma Finset.univ - D.Gamma S) + D.Lpred S + D.CH S * D.deltaH S ^ 2 := by
  have h1 := D.propB2_support_restriction S
  have h2 := (D.thmB1_fixed_support S).2
  linarith

/-- The `ε`-optimality condition following **Theorem 2**: if some support `S` satisfies
`L_pred(S) − (Γ([d]) − Γ(S)) + C_H(S) δ_H(S)² ≤ ε`, then some `(T, λ)` with `λ ≥ 0` achieves
`MSE_strat(θ^OR(T, λ)) ≤ OPT~ + ε`. -/
theorem epsilon_optimality {ε : ℝ}
    (h : ∃ S : Finset ι,
      D.Lpred S - (D.Gamma Finset.univ - D.Gamma S) + D.CH S * D.deltaH S ^ 2 ≤ ε) :
    ∃ (T : Finset ι) (lam : ℝ), 0 ≤ lam ∧ D.Phi T lam ≤ D.OPTt + ε := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨lam, hlam, heq⟩ := D.exists_ridgeMin_attained S
  refine ⟨S, lam, hlam, ?_⟩
  have := D.thm2_upper_bound S
  linarith

/-- The value `MSE_strat(θ^OR(T, λ))` is bounded below (by `OPT~`) over all `(T, λ)`. -/
theorem bddBelow_range_Phi :
    BddBelow (Set.range fun p : {p : Finset ι × ℝ // 0 ≤ p.2} => D.Phi p.1.1 p.1.2) := by
  refine ⟨D.OPTt, ?_⟩
  rintro _ ⟨p, rfl⟩
  dsimp only
  rw [Phi_def]
  exact D.OPTt_le _

/-- The `ε`-optimality condition following **Theorem 2**, infimum form:
`min_{T ⊆ [d], λ ≥ 0} MSE_strat(θ^OR(T, λ)) ≤ OPT~ + ε`. -/
theorem epsilon_optimality_iInf {ε : ℝ}
    (h : ∃ S : Finset ι,
      D.Lpred S - (D.Gamma Finset.univ - D.Gamma S) + D.CH S * D.deltaH S ^ 2 ≤ ε) :
    ⨅ p : {p : Finset ι × ℝ // 0 ≤ p.2}, D.Phi p.1.1 p.1.2 ≤ D.OPTt + ε := by
  obtain ⟨T, lam, hlam, hT⟩ := D.epsilon_optimality h
  exact (ciInf_le D.bddBelow_range_Phi ⟨(T, lam), hlam⟩).trans hT

/-! ### The ridge path through the oracle -/

/-- If the ridge path passes through the oracle at `λ`, then `Φ(S, λ) = OPT~(S)`. -/
theorem Phi_eq_OPTtS_of_thetaORSS_eq {S : Finset ι} {lam : ℝ}
    (h : D.thetaORSS S lam = D.oracleS S) : D.Phi S lam = D.OPTtS S := by
  rw [Phi_def, thetaORS_def, h, mse0_extend_oracleS]

/-- If the ridge path passes through the oracle at some `λ ≥ 0`, the ridge gap is zero. -/
theorem ridgeMin_eq_OPTtS_of_thetaORSS_eq {S : Finset ι} {lam : ℝ} (hlam : 0 ≤ lam)
    (h : D.thetaORSS S lam = D.oracleS S) : D.ridgeMin S = D.OPTtS S :=
  le_antisymm ((D.ridgeMin_le_Phi S hlam).trans (D.Phi_eq_OPTtS_of_thetaORSS_eq h).le)
    (D.OPTtS_le_ridgeMin S)

/-- Conversely, if `Φ(S, λ) = OPT~(S)` then `θ^OR_S(S, λ) = η*_S` (uniqueness of the oracle). -/
theorem thetaORSS_eq_oracleS_of_Phi_eq {S : Finset ι} {lam : ℝ}
    (h : D.Phi S lam = D.OPTtS S) : D.thetaORSS S lam = D.oracleS S := by
  apply D.lemB2_oracleS_unique S
  intro ζ
  have h1 : D.gammaObj S (D.thetaORSS S lam) = D.gammaObj S (D.oracleS S) := by
    have e1 := D.mse0_extend S (D.thetaORSS S lam)
    have e2 := D.mse0_extend S (D.oracleS S)
    rw [D.mse0_extend_oracleS, ← h, Phi_def, thetaORS_def] at e2
    linarith
  rw [h1]
  exact D.gammaObj_oracleS_le S ζ

/-- If `H⁻¹_SS η*_S = γ η*_S` with `γ ≥ 0`, the ordinary ridge estimator at `λ = α_S γ` is the
oracle. -/
theorem thetaORSS_eq_oracleS_of_eigen (S : Finset ι) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : bSS D.K S *ᵥ D.oracleS S = γ • D.oracleS S) :
    D.thetaORSS S (D.alphaS S * γ) = D.oracleS S := by
  symm
  apply D.eq_thetaORSS_of_normal S (mul_nonneg (D.alphaS_nonneg S) hγ)
  rw [← D.lemB2_oracle_gr S, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, h,
    smul_smul]

/-! ### Corollary B.1 and Example 1 -/

/-- **Corollary B.1** (zero heterogeneity gap under isotropy): if `H⁻¹_SS = γ I` with `γ ≥ 0`,
then `min_{λ ≥ 0} MSE_strat(θ^OR(S, λ)) = OPT~(S)`; moreover the minimum is attained at
`λ = α_S γ`, where `θ^OR_S(S, α_S γ) = η*_S`. -/
theorem corB1_zero_gap_isotropic (S : Finset ι) {γ : ℝ} (hγ : 0 ≤ γ)
    (hK : bSS D.K S = γ • 1) :
    D.ridgeMin S = D.OPTtS S ∧ D.thetaORSS S (D.alphaS S * γ) = D.oracleS S ∧
      D.Phi S (D.alphaS S * γ) = D.ridgeMin S := by
  have he : bSS D.K S *ᵥ D.oracleS S = γ • D.oracleS S := by
    rw [hK, smul_mulVec, one_mulVec]
  have hθ := D.thetaORSS_eq_oracleS_of_eigen S hγ he
  have hmin := D.ridgeMin_eq_OPTtS_of_thetaORSS_eq (mul_nonneg (D.alphaS_nonneg S) hγ) hθ
  exact ⟨hmin, hθ, by rw [D.Phi_eq_OPTtS_of_thetaORSS_eq hθ, hmin]⟩

/-- **Example 1** (isotropic cost model): if `H⁻¹ = γ I` with `γ ≥ 0`, then on every support
`min_{λ ≥ 0} MSE_strat(θ^OR(S, λ)) = OPT~(S)`. -/
theorem example1_isotropic {γ : ℝ} (hγ : 0 ≤ γ) (hK : D.K = γ • 1) (S : Finset ι) :
    D.ridgeMin S = D.OPTtS S :=
  (D.corB1_zero_gap_isotropic S hγ (by rw [hK, bSS_smul_one])).1

/-! ### Proposition B.4 -/

/-- **Proposition B.4** (necessary and sufficient condition for exact fixed-support ridge
optimality): `min_{λ ≥ 0} MSE_strat(θ^OR(S, λ)) = OPT~(S)` iff `(H⁻¹_SS − γ I) η*_S = 0` for
some `γ ≥ 0`. -/
theorem propB4_ridge_opt_iff (S : Finset ι) :
    D.ridgeMin S = D.OPTtS S ↔
      ∃ γ : ℝ, 0 ≤ γ ∧ (bSS D.K S - γ • 1) *ᵥ D.oracleS S = 0 := by
  constructor
  · intro hmin
    obtain ⟨lam, hlam, hPhi⟩ := D.exists_ridgeMin_attained S
    have hθ := D.thetaORSS_eq_oracleS_of_Phi_eq (hPhi.trans hmin)
    have hn := D.bSS_Sig_add_mulVec_thetaORSS S hlam
    rw [hθ, add_mulVec, smul_mulVec, one_mulVec] at hn
    have hg := D.lemB2_oracle_gr S
    rw [add_mulVec, smul_mulVec] at hg
    -- subtracting the two normal equations: `α_S H⁻¹_SS η*_S = λ η*_S`
    have hdiff : D.alphaS S • (bSS D.K S *ᵥ D.oracleS S) = lam • D.oracleS S :=
      add_left_cancel (hg.trans hn.symm)
    rcases (D.alphaS_nonneg S).lt_or_eq with hα | hα
    · refine ⟨lam / D.alphaS S, div_nonneg hlam hα.le, ?_⟩
      have he : bSS D.K S *ᵥ D.oracleS S = (lam / D.alphaS S) • D.oracleS S := by
        rw [div_eq_inv_mul, mul_smul, ← hdiff, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
      rw [sub_mulVec, smul_mulVec, one_mulVec, he, sub_self]
    · -- `α_S = 0` forces `η*_S = 0` since `H⁻¹_SS ≻ 0`
      have h0 : D.oracleS S = 0 := by
        have : qf (bSS D.K S) (D.oracleS S) = 0 := by rw [alphaS_def] at hα; linarith
        exact (qf_eq_zero_iff (bSS_posDef D.K_posDef S)).1 this
      exact ⟨0, le_rfl, by rw [h0, mulVec_zero]⟩
  · rintro ⟨γ, hγ, h⟩
    have he : bSS D.K S *ᵥ D.oracleS S = γ • D.oracleS S := by
      rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h
    exact D.ridgeMin_eq_OPTtS_of_thetaORSS_eq (mul_nonneg (D.alphaS_nonneg S) hγ)
      (D.thetaORSS_eq_oracleS_of_eigen S hγ he)

/-! ### The two-level cost model -/

/-- With `Σ = I`, the whitened heterogeneity operator is `H⁻¹_TT − γ I`. -/
theorem hetOp_of_Sig_eq_one (hSig : D.Sig = 1) (T : Finset ι) (γ : ℝ) :
    D.hetOp T γ = bSS D.K T - γ • 1 := by
  rw [hetOp_def, invSqrtSS_def, hSig, bSS_one, inv_one, msqrt_def, CFC.sqrt_one, one_mul,
    mul_one]

/-- With `Σ = I` and `H⁻¹_TT = c I`, `c ≥ 0`, the heterogeneity defect vanishes. -/
theorem deltaH_eq_zero_of_scalar (hSig : D.Sig = 1) {T : Finset ι} {c : ℝ} (hc : 0 ≤ c)
    (hK : bSS D.K T = c • 1) : D.deltaH T = 0 := by
  rw [deltaH_def]
  refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨c, hc, ?_⟩) (le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_)
  · rintro _ ⟨γ, -, rfl⟩
    exact opNorm_nonneg _
  · change opNorm (D.hetOp T c) = 0
    rw [D.hetOp_of_Sig_eq_one hSig, hK, sub_self, opNorm_zero]
  · rintro _ ⟨γ, -, rfl⟩
    exact opNorm_nonneg _

variable {D} in
/-- In the two-level model, `H⁻¹_TT − γ I` is diagonal with entries `κ − γ` on `T ∩ S_m` and
`μ − γ` on `T ∩ S_b`. -/
theorem hetOp_two_level {Sm : Finset ι} {κ μ : ℝ} (hSig : D.Sig = 1)
    (hK : D.K = diagonal fun i => if i ∈ Sm then κ else μ) (T : Finset ι) (γ : ℝ) :
    D.hetOp T γ = diagonal fun i : T => (if (i : ι) ∈ Sm then κ else μ) - γ := by
  rw [D.hetOp_of_Sig_eq_one hSig, hK, bSS_diagonal, smul_one_eq_diagonal, diagonal_sub]

variable {D} in
/-- On a support inside one cost class, `H⁻¹_TT` is a scalar multiple of the identity. -/
theorem bSS_K_two_level_of_subset {Sm : Finset ι} {κ μ : ℝ}
    (hK : D.K = diagonal fun i => if i ∈ Sm then κ else μ) {T : Finset ι}
    (hT : T ⊆ Sm ∨ T ⊆ Smᶜ) :
    bSS D.K T = (if T ⊆ Sm then κ else μ) • 1 := by
  rw [hK, bSS_diagonal, smul_one_eq_diagonal]
  congr 1
  funext i
  rcases hT with hT | hT
  · simp [hT i.2, hT]
  · have hi : (i : ι) ∉ Sm := Finset.mem_compl.1 (hT i.2)
    have hT' : ¬ T ⊆ Sm := fun h => hi (h i.2)
    simp [hi, hT']

/-- **Proposition B.5** (homogeneity and heterogeneity in the two-level cost model). Assume
`Σ = I` and `H⁻¹ = diag(κ I_{S_m}, μ I_{S_b})` with `κ > μ > 0`, where `S_b = [d] \ S_m`. Then
for every support `T`: `δ_H(T) = 0` if `T ⊆ S_m` or `T ⊆ S_b`; `δ_H(T) = (κ − μ)/2` if `T`
meets both `S_m` and `S_b`; and consequently, if `T ⊆ S_m` or `T ⊆ S_b`,
`min_{λ ≥ 0} MSE_strat(θ^OR(T, λ)) = OPT~(T)`. -/
theorem propB5_two_level (Sm : Finset ι) {κ μ : ℝ} (hμ : 0 < μ) (hκμ : μ < κ)
    (hSig : D.Sig = 1) (hK : D.K = diagonal fun i => if i ∈ Sm then κ else μ)
    (T : Finset ι) :
    ((T ⊆ Sm ∨ T ⊆ Smᶜ) → D.deltaH T = 0) ∧
      (((∃ i ∈ T, i ∈ Sm) ∧ (∃ j ∈ T, j ∉ Sm)) → D.deltaH T = (κ - μ) / 2) ∧
      ((T ⊆ Sm ∨ T ⊆ Smᶜ) → D.ridgeMin T = D.OPTtS T) := by
  have hc : 0 ≤ (if T ⊆ Sm then κ else μ) := by split_ifs <;> linarith
  refine ⟨fun hT => D.deltaH_eq_zero_of_scalar hSig hc (bSS_K_two_level_of_subset hK hT),
    ?_, fun hT => (D.corB1_zero_gap_isotropic T hc (bSS_K_two_level_of_subset hK hT)).1⟩
  rintro ⟨⟨i, hiT, hiS⟩, ⟨j, hjT, hjS⟩⟩
  rw [deltaH_def]
  have hbdd : BddBelow ((fun γ => opNorm (D.hetOp T γ)) '' Set.Ici 0) :=
    ⟨0, by rintro _ ⟨γ, -, rfl⟩; exact opNorm_nonneg _⟩
  refine le_antisymm ((csInf_le hbdd ⟨(κ + μ) / 2, Set.mem_Ici.2 (by linarith), rfl⟩).trans ?_)
    (le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_)
  · -- at `γ = (κ + μ)/2` both entries have modulus `(κ − μ)/2`
    change opNorm (D.hetOp T ((κ + μ) / 2)) ≤ (κ - μ) / 2
    rw [hetOp_two_level hSig hK]
    refine opNorm_diagonal_le (by linarith) fun k => ?_
    by_cases hk : (k : ι) ∈ Sm
    · simp only [hk, ite_true]; rw [abs_le]
      constructor <;> linarith
    · simp only [hk, ite_false]; rw [abs_le]
      constructor <;> linarith
  · -- for every `γ`, `‖H⁻¹_TT − γ I‖_op ≥ max(|κ − γ|, |μ − γ|) ≥ (κ − μ)/2`
    rintro _ ⟨γ, -, rfl⟩
    change (κ - μ) / 2 ≤ opNorm (D.hetOp T γ)
    rw [hetOp_two_level hSig hK]
    have h1 := abs_le_opNorm_diagonal (fun k : T => (if (k : ι) ∈ Sm then κ else μ) - γ)
      ⟨i, hiT⟩
    have h2 := abs_le_opNorm_diagonal (fun k : T => (if (k : ι) ∈ Sm then κ else μ) - γ)
      ⟨j, hjT⟩
    simp only [hiS, hjS, ite_true, ite_false] at h1 h2
    have := le_abs_self (κ - γ)
    have := neg_abs_le (μ - γ)
    linarith

/-- **Corollary B.2** (near-optimality of support-restricted ridge in the two-level cost model):
in the setup of Proposition B.5, if some `T ⊆ S_m` or `T ⊆ S_b` satisfies
`L_pred(T) − (Γ([d]) − Γ(T)) ≤ ε`, then
`min_{S ⊆ [d], λ ≥ 0} MSE_strat(θ^OR(S, λ)) ≤ OPT~ + ε`. -/
theorem corB2_two_level (Sm : Finset ι) {κ μ : ℝ} (hμ : 0 < μ) (hκμ : μ < κ)
    (hSig : D.Sig = 1) (hK : D.K = diagonal fun i => if i ∈ Sm then κ else μ) {ε : ℝ}
    (h : ∃ T : Finset ι, (T ⊆ Sm ∨ T ⊆ Smᶜ) ∧
      D.Lpred T - (D.Gamma Finset.univ - D.Gamma T) ≤ ε) :
    ∃ (S : Finset ι) (lam : ℝ), 0 ≤ lam ∧ D.Phi S lam ≤ D.OPTt + ε := by
  obtain ⟨T, hT, hε⟩ := h
  have hmin := (D.propB5_two_level Sm hμ hκμ hSig hK T).2.2 hT
  obtain ⟨lam, hlam, hPhi⟩ := D.exists_ridgeMin_attained T
  refine ⟨T, lam, hlam, ?_⟩
  have := D.propB2_support_restriction T
  linarith

/-- **Corollary B.2**, infimum form:
`⨅_{S ⊆ [d], λ ≥ 0} MSE_strat(θ^OR(S, λ)) ≤ OPT~ + ε`. -/
theorem corB2_two_level_iInf (Sm : Finset ι) {κ μ : ℝ} (hμ : 0 < μ) (hκμ : μ < κ)
    (hSig : D.Sig = 1) (hK : D.K = diagonal fun i => if i ∈ Sm then κ else μ) {ε : ℝ}
    (h : ∃ T : Finset ι, (T ⊆ Sm ∨ T ⊆ Smᶜ) ∧
      D.Lpred T - (D.Gamma Finset.univ - D.Gamma T) ≤ ε) :
    ⨅ p : {p : Finset ι × ℝ // 0 ≤ p.2}, D.Phi p.1.1 p.1.2 ≤ D.OPTt + ε := by
  obtain ⟨S, lam, hlam, hS⟩ := D.corB2_two_level Sm hμ hκμ hSig hK h
  exact (ciInf_le D.bddBelow_range_Phi ⟨(S, lam), hlam⟩).trans hS

/-- **Example 2** (two-level cost model, `μ = 1`): with `Σ = I` and
`H⁻¹ = diag(κ I_{S_m}, I_{S_b})`, `κ > 1`, we have `δ_H(S) = 0` if `S ⊆ S_m` or `S ⊆ S_b`
(and then `min_{λ ≥ 0} MSE_strat(θ^OR(S, λ)) = OPT~(S)`), and `δ_H(S) = (κ − 1)/2` if `S` meets
both groups. -/
theorem example2_two_level (Sm : Finset ι) {κ : ℝ} (hκ : 1 < κ) (hSig : D.Sig = 1)
    (hK : D.K = diagonal fun i => if i ∈ Sm then κ else 1) (S : Finset ι) :
    ((S ⊆ Sm ∨ S ⊆ Smᶜ) → D.deltaH S = 0 ∧ D.ridgeMin S = D.OPTtS S) ∧
      (((∃ i ∈ S, i ∈ Sm) ∧ (∃ j ∈ S, j ∉ Sm)) → D.deltaH S = (κ - 1) / 2) := by
  obtain ⟨h1, h2, h3⟩ := D.propB5_two_level Sm one_pos hκ hSig hK S
  exact ⟨fun h => ⟨h1 h, h3 h⟩, h2⟩

end StratData

/-! ### A concrete two-level model (non-vacuity) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two-level cost model of Proposition B.5 as a `StratData`: `Σ = I`,
`H⁻¹ = diag(κ I_{S_m}, μ I_{S_b})` with `κ > μ > 0`, and arbitrary `θ*`, `σ²`. -/
def twoLevelData (Sm : Finset ι) {κ μ : ℝ} (hμ : 0 < μ) (hκμ : μ < κ) (θ : ι → ℝ) (s2 : ℝ) :
    StratData ι where
  Sig := 1
  K := diagonal fun i => if i ∈ Sm then κ else μ
  thetaStar := θ
  sigmaSq := s2
  Sig_posDef := PosDef.one
  K_posDef := posDef_diagonal_iff.2 fun i => by split_ifs <;> linarith

/-- In the two-level model, `Σ = I`. -/
theorem twoLevelData_Sig (Sm : Finset ι) {κ μ : ℝ} (hμ : 0 < μ) (hκμ : μ < κ) (θ : ι → ℝ)
    (s2 : ℝ) : (twoLevelData Sm hμ hκμ θ s2).Sig = 1 := (rfl)

/-- In the two-level model, `H⁻¹ = diag(κ I_{S_m}, μ I_{S_b})`. -/
theorem twoLevelData_K (Sm : Finset ι) {κ μ : ℝ} (hμ : 0 < μ) (hκμ : μ < κ) (θ : ι → ℝ)
    (s2 : ℝ) :
    (twoLevelData Sm hμ hκμ θ s2).K = diagonal fun i => if i ∈ Sm then κ else μ := (rfl)

/-- Non-vacuity of Proposition B.5: in the two-level model on `Fin 2` with `S_m = {0}`,
`κ = 2`, `μ = 1`, the full support is mixed and has `δ_H([2]) = 1/2`, while `{0}` has
`δ_H = 0` and zero ridge gap. -/
example :
    let D := twoLevelData (ι := Fin 2) {0} one_pos one_lt_two (fun _ => 1) 0
    D.deltaH Finset.univ = 1 / 2 ∧ D.deltaH {0} = 0 ∧ D.ridgeMin {0} = D.OPTtS {0} := by
  intro D
  have hB := fun T => D.propB5_two_level {0} one_pos one_lt_two (twoLevelData_Sig ..)
    (twoLevelData_K ..) T
  refine ⟨?_, (hB {0}).1 (Or.inl le_rfl), (hB {0}).2.2 (Or.inl le_rfl)⟩
  rw [(hB Finset.univ).2.1 ⟨⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩⟩]
  norm_num

end Papers.arxiv_2606_18867
