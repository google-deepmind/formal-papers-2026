/-
Copyright (c) 2026 Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang
-/
module

public import Papers.arxiv_2606_18867.Core

/-!
# The policy levers: closed forms (Lemma A.5, Corollary A.1, Lemma D.1)

For a support `S` and `λ ≥ 0` we define the support-restricted ridge estimator by its closed
form `θ^OR(S, λ) = ((Σ_SS + λ I)⁻¹ Σ_Sy, 0_R)` and prove (Lemma A.5) that `(θ^OR(S, λ), 0)` is
the unique minimiser of the population program (7)

`min_{θ ∈ Θ(S), b ∈ ℝ} E[(Y − θᵀX − b)²] + λ ‖θ‖²`,

where, by the projection decomposition (Lemma A.2, proved in `Model.lean`), the population
squared error equals `lsObj θ b = (θ − θ*)ᵀ Σ (θ − θ*) + b² + σ²`. Support-restricted least
squares (5) and ordinary ridge (6) are the special cases `λ = 0` and `S = [d]` (Corollary A.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix

/-- Completing the square: if `B = A + λ I` and `B η₀ = A t`, then
`(η − t)ᵀ A (η − t) + λ ηᵀη = (η − η₀)ᵀ B (η − η₀) + tᵀ A t − η₀ᵀ B η₀`. -/
theorem qf_sub_add_smul_dot {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (lam : ℝ) {t η₀ : n → ℝ} (h : (A + lam • 1) *ᵥ η₀ = A *ᵥ t) (η : n → ℝ) :
    qf A (η - t) + lam * (η ⬝ᵥ η) =
      qf (A + lam • 1) (η - η₀) + qf A t - qf (A + lam • 1) η₀ := by
  have hB : (A + lam • (1 : Matrix n n ℝ)).IsSymm := by
    unfold Matrix.IsSymm
    rw [transpose_add, transpose_smul, transpose_one, hA.eq]
  rw [qf_sub hA, qf_sub hB, h]
  simp only [qf_def, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  ring

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

/-- The population least-squares objective with intercept,
`E[(Y − θᵀX − b)²] = (θ − θ*)ᵀ Σ (θ − θ*) + b² + σ²` (Lemma A.2 and the intercept computation in
the proof of Lemma A.5). -/
def lsObj (θ : ι → ℝ) (b : ℝ) : ℝ := qf D.Sig (θ - D.thetaStar) + b ^ 2 + D.sigmaSq

theorem lsObj_def (θ : ι → ℝ) (b : ℝ) :
    D.lsObj θ b = qf D.Sig (θ - D.thetaStar) + b ^ 2 + D.sigmaSq := (rfl)

/-- The support-restricted ridge objective of (7): `E[(Y − θᵀX − b)²] + λ ‖θ‖²`. -/
def ridgeObj (lam : ℝ) (θ : ι → ℝ) (b : ℝ) : ℝ := D.lsObj θ b + lam * (θ ⬝ᵥ θ)

theorem ridgeObj_def (lam : ℝ) (θ : ι → ℝ) (b : ℝ) :
    D.ridgeObj lam θ b = D.lsObj θ b + lam * (θ ⬝ᵥ θ) := (rfl)

/-- Retained coordinates of support-restricted ridge, `(Σ_SS + λ I)⁻¹ Σ_Sy`. -/
def thetaORSS (S : Finset ι) (lam : ℝ) : S → ℝ := (bSS D.Sig S + lam • 1)⁻¹ *ᵥ D.SigSy S

theorem thetaORSS_def (S : Finset ι) (lam : ℝ) :
    D.thetaORSS S lam = (bSS D.Sig S + lam • 1)⁻¹ *ᵥ D.SigSy S := (rfl)

/-- Support-restricted ridge `θ^OR(S, λ) = (θ^OR_S(S, λ), 0_R)` (7). -/
def thetaORS (S : Finset ι) (lam : ℝ) : ι → ℝ := extend S (D.thetaORSS S lam)

theorem thetaORS_def (S : Finset ι) (lam : ℝ) :
    D.thetaORS S lam = extend S (D.thetaORSS S lam) := (rfl)

/-- Support-restricted least squares `θ^LS(S) = (θ^LS_S(S), 0_R)` (5). -/
def thetaLS (S : Finset ι) : ι → ℝ := extend S (D.thetaLSS S)

theorem thetaLS_def (S : Finset ι) : D.thetaLS S = extend S (D.thetaLSS S) := (rfl)

/-- Ordinary ridge `θ^OR(λ) = (Σ + λ I)⁻¹ Σ θ*` (6). -/
def thetaOR (lam : ℝ) : ι → ℝ := (D.Sig + lam • 1)⁻¹ *ᵥ (D.Sig *ᵥ D.thetaStar)

theorem thetaOR_def (lam : ℝ) :
    D.thetaOR lam = (D.Sig + lam • 1)⁻¹ *ᵥ (D.Sig *ᵥ D.thetaStar) := (rfl)

/-- The fixed-`λ` design objective `Φ(S, λ) = MSE_strat(θ^OR(S, λ), 0)` of Section 5. -/
def Phi (S : Finset ι) (lam : ℝ) : ℝ := D.mse0 (D.thetaORS S lam)

theorem Phi_def (S : Finset ι) (lam : ℝ) : D.Phi S lam = D.mse0 (D.thetaORS S lam) := (rfl)

theorem thetaORS_mem_Theta (S : Finset ι) (lam : ℝ) : D.thetaORS S lam ∈ Theta S :=
  extend_mem_Theta _ _

theorem bSS_Sig_add_posDef (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    (bSS D.Sig S + lam • (1 : Matrix S S ℝ)).PosDef :=
  (bSS_posDef D.Sig_posDef S).add_posSemidef (PosSemidef.one.smul hlam)

theorem bSS_Sig_add_isSymm (S : Finset ι) (lam : ℝ) :
    (bSS D.Sig S + lam • (1 : Matrix S S ℝ)).IsSymm := by
  unfold Matrix.IsSymm
  rw [transpose_add, transpose_smul, transpose_one, (bSS_isSymm D.Sig_isSymm S).eq]

/-- The ridge normal equations `(Σ_SS + λ I) θ^OR_S(S, λ) = Σ_Sy = Σ_SS θ^LS_S(S)`. -/
theorem bSS_Sig_add_mulVec_thetaORSS (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    (bSS D.Sig S + lam • 1) *ᵥ D.thetaORSS S lam = bSS D.Sig S *ᵥ D.thetaLSS S := by
  have hu : IsUnit (bSS D.Sig S + lam • (1 : Matrix S S ℝ)).det :=
    (D.bSS_Sig_add_posDef S hlam).isUnit.map Matrix.detMonoidHom
  rw [thetaORSS, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, bSS_Sig_mulVec_thetaLSS]

/-- Uniqueness of the solution of the ridge normal equations. -/
theorem eq_thetaORSS_of_normal (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) {η : S → ℝ}
    (h : (bSS D.Sig S + lam • 1) *ᵥ η = bSS D.Sig S *ᵥ D.thetaLSS S) :
    η = D.thetaORSS S lam := by
  have hu : IsUnit (bSS D.Sig S + lam • (1 : Matrix S S ℝ)).det :=
    (D.bSS_Sig_add_posDef S hlam).isUnit.map Matrix.detMonoidHom
  rw [thetaORSS, ← bSS_Sig_mulVec_thetaLSS, ← h, mulVec_mulVec, nonsing_inv_mul _ hu,
    one_mulVec]

theorem thetaORSS_sub_thetaLSS (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    bSS D.Sig S *ᵥ (D.thetaORSS S lam - D.thetaLSS S) = -(lam • D.thetaORSS S lam) := by
  have h := D.bSS_Sig_add_mulVec_thetaORSS S hlam
  rw [add_mulVec, smul_mulVec, one_mulVec] at h
  rw [mulVec_sub, ← h]
  abel

/-- The exact value of the ridge objective on `Θ(S) × ℝ` after completing the square. -/
theorem ridgeObj_extend (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) (η : S → ℝ) (b : ℝ) :
    D.ridgeObj lam (extend S η) b =
      qf (bSS D.Sig S + lam • 1) (η - D.thetaORSS S lam) + b ^ 2 +
        (D.ridgeObj lam (D.thetaORS S lam) 0) := by
  have hA := bSS_isSymm D.Sig_isSymm S
  have key := qf_sub_add_smul_dot hA lam (D.bSS_Sig_add_mulVec_thetaORSS S hlam)
  have hdot : ∀ ζ : S → ℝ, extend S ζ ⬝ᵥ extend S ζ = ζ ⬝ᵥ ζ := by
    intro ζ
    rw [dotProduct_split S, vS_extend, vR_extend]
    simp
  simp only [ridgeObj_def, lsObj_def, thetaORS_def, D.lemB1_support_pythagorean, hdot]
  have k1 := key η
  have k2 := key (D.thetaORSS S lam)
  rw [sub_self, qf_zero_right] at k2
  linarith

/-- **Lemma A.5** (closed form of support-restricted ridge, item 3, and zero intercept):
`(θ^OR(S, λ), 0)` minimises the ridge program (7) over `Θ(S) × ℝ`. -/
theorem lemA5_thetaORS_isMinOn (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsMinOn (fun p : (ι → ℝ) × ℝ => D.ridgeObj lam p.1 p.2) (Theta S ×ˢ Set.univ)
      (D.thetaORS S lam, 0) := by
  rintro ⟨θ, b⟩ hp
  have hθ : θ ∈ Theta S := hp.1
  change D.ridgeObj lam (D.thetaORS S lam) 0 ≤ D.ridgeObj lam θ b
  rw [← extend_vS_of_mem_Theta hθ, D.ridgeObj_extend S hlam]
  have := qf_nonneg (D.bSS_Sig_add_posDef S hlam).posSemidef (vS S θ - D.thetaORSS S lam)
  nlinarith [sq_nonneg b]

/-- **Lemma A.5** (uniqueness): the minimiser of (7) over `Θ(S) × ℝ` is unique; in particular
every minimiser has intercept `0`. -/
theorem lemA5_thetaORS_unique (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) {θ : ι → ℝ} {b : ℝ}
    (hθ : θ ∈ Theta S) (h : D.ridgeObj lam θ b ≤ D.ridgeObj lam (D.thetaORS S lam) 0) :
    θ = D.thetaORS S lam ∧ b = 0 := by
  rw [← extend_vS_of_mem_Theta hθ, D.ridgeObj_extend S hlam] at h
  have h1 := qf_nonneg (D.bSS_Sig_add_posDef S hlam).posSemidef (vS S θ - D.thetaORSS S lam)
  have hb : b = 0 := by nlinarith [sq_nonneg b]
  have hq : qf (bSS D.Sig S + lam • 1) (vS S θ - D.thetaORSS S lam) = 0 := by
    nlinarith [sq_nonneg b]
  rw [qf_eq_zero_iff (D.bSS_Sig_add_posDef S hlam), sub_eq_zero] at hq
  refine ⟨?_, hb⟩
  rw [← extend_vS_of_mem_Theta hθ, hq, thetaORS]

/-- **Lemma A.5**, item 1: support-restricted least squares is the `λ = 0` case. -/
theorem lemA5_thetaLS_isMinOn (S : Finset ι) :
    IsMinOn (fun p : (ι → ℝ) × ℝ => D.lsObj p.1 p.2) (Theta S ×ˢ Set.univ)
      (D.thetaLS S, 0) := by
  have h := D.lemA5_thetaORS_isMinOn S le_rfl
  have he : D.thetaORS S 0 = D.thetaLS S := by
    rw [thetaORS, thetaLS]
    congr 1
    exact (D.eq_thetaORSS_of_normal S le_rfl (by simp)).symm
  rw [he] at h
  intro p hp
  have := h hp
  simpa [ridgeObj] using this

/-- **Corollary A.1** (nesting), first part: `θ^OR(S, 0) = θ^LS(S)`. -/
theorem corA1_thetaORS_zero (S : Finset ι) : D.thetaORS S 0 = D.thetaLS S := by
  rw [thetaORS, thetaLS]
  congr 1
  exact (D.eq_thetaORSS_of_normal S le_rfl (by simp)).symm

omit [DecidableEq ι] in
theorem Theta_univ : Theta (Finset.univ : Finset ι) = Set.univ := by
  ext θ
  simp [mem_Theta]

omit [DecidableEq ι] in
theorem vR_univ (v : ι → ℝ) : vR (Finset.univ : Finset ι) v = 0 := by
  funext i
  exact absurd (Finset.mem_univ _) i.2

/-- **Corollary A.1** (nesting), second part: `θ^OR([d], λ) = θ^OR(λ)`. -/
theorem corA1_thetaORS_univ {lam : ℝ} (hlam : 0 ≤ lam) :
    D.thetaORS Finset.univ lam = D.thetaOR lam := by
  have hpd : (D.Sig + lam • (1 : Matrix ι ι ℝ)).PosDef :=
    D.Sig_posDef.add_posSemidef (PosSemidef.one.smul hlam)
  have hu : IsUnit (D.Sig + lam • (1 : Matrix ι ι ℝ)).det := hpd.isUnit.map Matrix.detMonoidHom
  have hnorm : (D.Sig + lam • 1) *ᵥ D.thetaOR lam = D.Sig *ᵥ D.thetaStar := by
    rw [thetaOR, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have key : vS Finset.univ (D.thetaOR lam) = D.thetaORSS Finset.univ lam := by
    apply D.eq_thetaORSS_of_normal _ hlam
    rw [bSS_Sig_mulVec_thetaLSS, SigSy_def, ← hnorm, add_mulVec, add_mulVec, vS_add,
      mulVec_vS, vR_univ, mulVec_zero, add_zero, smul_mulVec, one_mulVec,
      smul_mulVec, one_mulVec, vS_smul]
  rw [thetaORS, ← key, extend_vS_of_mem_Theta (by rw [Theta_univ]; trivial)]

/-- **Lemma A.5**, item 2: ordinary ridge minimises (6) over `ℝᵈ × ℝ`. -/
theorem lemA5_thetaOR_isMinOn {lam : ℝ} (hlam : 0 ≤ lam) :
    IsMinOn (fun p : (ι → ℝ) × ℝ => D.ridgeObj lam p.1 p.2) Set.univ (D.thetaOR lam, 0) := by
  have h := D.lemA5_thetaORS_isMinOn Finset.univ hlam
  rw [D.corA1_thetaORS_univ hlam, Theta_univ, Set.univ_prod_univ] at h
  exact h

/-- `θᵀ K θ` only sees the retained block for `θ ∈ Θ(S)`. -/
theorem qf_K_extend (S : Finset ι) (η : S → ℝ) : qf D.K (extend S η) = qf (bSS D.K S) η :=
  qf_extend D.K_isSymm S η

/-- **Lemma D.1** (exact strategic MSE on a support):
`Φ(S, λ) = σ² + L_pred(S) + λ² θ^OR_Sᵀ Σ_SS⁻¹ θ^OR_S + (θ^OR_Sᵀ K_SS θ^OR_S)²`. -/
theorem lemD1_exact_risk (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    D.Phi S lam = D.sigmaSq + D.Lpred S +
      lam ^ 2 * qf (bSS D.Sig S)⁻¹ (D.thetaORSS S lam) +
        (qf (bSS D.K S) (D.thetaORSS S lam)) ^ 2 := by
  have hAu := D.bSS_Sig_det_isUnit S
  have hdiff : D.thetaORSS S lam - D.thetaLSS S =
      -(lam • ((bSS D.Sig S)⁻¹ *ᵥ D.thetaORSS S lam)) := by
    have h := congrArg (fun v => (bSS D.Sig S)⁻¹ *ᵥ v) (D.thetaORSS_sub_thetaLSS S hlam)
    rw [mulVec_mulVec, nonsing_inv_mul _ hAu, one_mulVec, mulVec_neg, mulVec_smul] at h
    exact h
  have hq : qf (bSS D.Sig S) (D.thetaORSS S lam - D.thetaLSS S) =
      lam ^ 2 * qf (bSS D.Sig S)⁻¹ (D.thetaORSS S lam) := by
    rw [hdiff, qf_neg, qf_smul]
    congr 1
    rw [qf_def, qf_def, mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec, dotProduct_comm]
  rw [Phi_def, mse0_def, thetaORS_def, D.lemB1_support_pythagorean, qf_K_extend, hq]
  ring

end StratData

end Papers.arxiv_2606_18867
