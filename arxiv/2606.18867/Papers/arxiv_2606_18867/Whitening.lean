/-
Copyright (c) 2026 Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang
-/
module

public import Papers.arxiv_2606_18867.Oracle
public import Mathlib.Analysis.Matrix.Order

/-!
# Whitened coordinates and the constants of Theorems 2 and B.1

* `msqrt A = A^{1/2}` (Mathlib's `CFC.sqrt` for the Loewner order on matrices), the Euclidean
  norm `‖v‖₂` and the spectral norm `‖A‖_op` (operator norm of `A` acting on `ℓ²`);
* the heterogeneity defect `δ_H(S) = inf_{γ ≥ 0} ‖Σ_SS^{-1/2}(H⁻¹_SS − γ I)Σ_SS^{-1/2}‖_op`;
* `L_H(S)` and `C_H(S)` of Theorem 2 / Theorem B.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix

open scoped MatrixOrder

section Norms

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive semidefinite square root `A^{1/2}` (for `A ⪰ 0`). -/
def msqrt (A : Matrix n n ℝ) : Matrix n n ℝ := CFC.sqrt A

theorem msqrt_def (A : Matrix n n ℝ) : msqrt A = CFC.sqrt A := (rfl)

/-- The Euclidean norm `‖v‖₂`. -/
def l2norm (v : n → ℝ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖

omit [DecidableEq n] in
theorem l2norm_def (v : n → ℝ) : l2norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := (rfl)

/-- The spectral norm `‖A‖_op`: the operator norm of `A` acting on `ℓ²(n)`. -/
def opNorm (A : Matrix n n ℝ) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖

theorem opNorm_def (A : Matrix n n ℝ) : opNorm A = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := (rfl)

omit [DecidableEq n] in
/-- `‖v‖₂² = v ⬝ v`. -/
theorem l2norm_sq (v : n → ℝ) : l2norm v ^ 2 = v ⬝ᵥ v := by
  rw [l2norm_def, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [dotProduct, sq]

omit [DecidableEq n] in
/-- `0 ≤ ‖v‖₂`. -/
theorem l2norm_nonneg (v : n → ℝ) : 0 ≤ l2norm v := by
  rw [l2norm_def]
  exact norm_nonneg _

/-- `0 ≤ ‖A‖_op`. -/
theorem opNorm_nonneg (A : Matrix n n ℝ) : 0 ≤ opNorm A := by
  rw [opNorm_def]
  exact norm_nonneg _

end Norms

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

/-- `Σ_SS^{1/2}`. -/
def sqrtSS (S : Finset ι) : Matrix S S ℝ := msqrt (bSS D.Sig S)

theorem sqrtSS_def (S : Finset ι) : D.sqrtSS S = msqrt (bSS D.Sig S) := (rfl)

/-- `Σ_SS^{-1/2}`. -/
def invSqrtSS (S : Finset ι) : Matrix S S ℝ := msqrt (bSS D.Sig S)⁻¹

theorem invSqrtSS_def (S : Finset ι) : D.invSqrtSS S = msqrt (bSS D.Sig S)⁻¹ := (rfl)

/-- `Σ_SS^{-1/2} (H⁻¹_SS − γ I) Σ_SS^{-1/2}`. -/
def hetOp (S : Finset ι) (γ : ℝ) : Matrix S S ℝ :=
  D.invSqrtSS S * (bSS D.K S - γ • 1) * D.invSqrtSS S

theorem hetOp_def (S : Finset ι) (γ : ℝ) :
    D.hetOp S γ = D.invSqrtSS S * (bSS D.K S - γ • 1) * D.invSqrtSS S := (rfl)

/-- The heterogeneity defect
`δ_H(S) = inf_{γ ≥ 0} ‖Σ_SS^{-1/2}(H⁻¹_SS − γ I)Σ_SS^{-1/2}‖_op`. -/
def deltaH (S : Finset ι) : ℝ := sInf ((fun γ => opNorm (D.hetOp S γ)) '' Set.Ici 0)

theorem deltaH_def (S : Finset ι) :
    D.deltaH S = sInf ((fun γ => opNorm (D.hetOp S γ)) '' Set.Ici 0) := (rfl)

/-- `‖Σ_SS^{-1/2} H⁻¹_SS Σ_SS^{-1/2}‖_op`. -/
def kappaW (S : Finset ι) : ℝ := opNorm (D.invSqrtSS S * bSS D.K S * D.invSqrtSS S)

theorem kappaW_def (S : Finset ι) :
    D.kappaW S = opNorm (D.invSqrtSS S * bSS D.K S * D.invSqrtSS S) := (rfl)

/-- `‖Σ_SS^{1/2} θ^LS_S(S)‖₂`. -/
def normLS (S : Finset ι) : ℝ := l2norm (D.sqrtSS S *ᵥ D.thetaLSS S)

theorem normLS_def (S : Finset ι) : D.normLS S = l2norm (D.sqrtSS S *ᵥ D.thetaLSS S) := (rfl)

/-- `L_H(S) = 1 + 6 ‖Σ_SS^{-1/2} H⁻¹_SS Σ_SS^{-1/2}‖²_op ‖Σ_SS^{1/2} θ^LS_S(S)‖²₂`. -/
def LH (S : Finset ι) : ℝ := 1 + 6 * D.kappaW S ^ 2 * D.normLS S ^ 2

theorem LH_def (S : Finset ι) : D.LH S = 1 + 6 * D.kappaW S ^ 2 * D.normLS S ^ 2 := (rfl)

/-- `C_H(S) = 4 L_H(S) ‖Σ_SS^{-1/2} H⁻¹_SS Σ_SS^{-1/2}‖²_op ‖Σ_SS^{1/2} θ^LS_S(S)‖⁶₂`. -/
def CH (S : Finset ι) : ℝ := 4 * D.LH S * D.kappaW S ^ 2 * D.normLS S ^ 6

theorem CH_def (S : Finset ι) : D.CH S = 4 * D.LH S * D.kappaW S ^ 2 * D.normLS S ^ 6 := (rfl)

end StratData

end Papers.arxiv_2606_18867
