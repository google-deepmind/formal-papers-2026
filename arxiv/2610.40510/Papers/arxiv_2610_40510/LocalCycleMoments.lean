module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2610_40510.LocalCycleComb
public import Papers.arxiv_2610_40510.TruncationToZeroFree

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Local Cycle Moments and Log-Determinant Series (Lemma 5.5(3), Appendix D.3)

Formalizes **Lemma 5.5(3)** (`eq:common-cycle-moments`), the paired Kronecker determinant
factorization, the log-determinant series identity, and the truncation-transfer lemmas
(Lemma 5.5 with Eq. (39), the proof of Theorem 5.1 in Section 5.3, and the proof of
Lemma 5.5(2)–(3) in Appendix D.3 with Eq. (65)) of Zejia Chen, Chunyang Wang,
and Xinyuan Zhang, *Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking
Threshold* (arXiv:2610.40510v2):

1. **Paired Determinant Factorization & Log-Determinant Series**:
   `det_one_sub_pairedCenteredKernel`, `det_one_sub_kronecker_realCenteredKernel_pos`,
   `neg_half_log_det_one_sub_kronecker_eq_tsum_cycleFactorDelta`, and
   `inv_sqrt_det_one_sub_kronecker_eq_exp_tsum_*` discharging `(B4)` under `StrictKS bk d s`.
2. **Weighted Short-Cycle Factorial Moments (`eq:common-cycle-moments`)**:
   `weighted_short_cycle_factorial_moments_of_quad`, `weighted_short_cycle_factorial_moments`,
   `BetheKernel.reindex`, `weighted_short_cycle_factorial_moments_equiv`, and
   `weighted_short_cycle_factorial_moments_complex`.
3. **Truncation Transfer (`(B2)` for `Y_n = 𝒵_G · 1_{E_n}`)**:
   `truncated_short_cycle_factorial_moments_real`,
   `truncated_short_cycle_factorial_moments_complex`.
-/

public section

namespace Papers.arxiv_2610_40510

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles
open scoped BigOperators ENNReal Finset Matrix Kronecker ProbabilityTheory

/-! ### 1. Paired Kronecker Determinant Factorization and Log-Determinant Series -/

section LogDetSeries

/-- Centered transition matrix `R(a, b) = P(a, b) / π(a) - π(b)` over any field `K` and finite
index type `Ω`. Agrees definitionally with `centeredKernel` when `Ω = Fin m`. -/
@[expose] noncomputable def realCenteredKernel {Ω : Type*} {K : Type*} [Field K]
    (π : Ω → K) (P : Matrix Ω Ω K) : Matrix Ω Ω K :=
  Matrix.of fun a b ↦ P a b / π a - π b

/-- Paired centered transition matrix `R^{(2)}((a₁, a₂), (b₁, b₂))` for the product kernel
`P₁ ⊗ₖ P₂` with vertex marginal `π₁ ⊗ π₂`. -/
@[expose] noncomputable def pairedCenteredKernel {Ω₁ Ω₂ : Type*} {K : Type*} [Field K]
    (π₁ : Ω₁ → K) (P₁ : Matrix Ω₁ Ω₁ K) (π₂ : Ω₂ → K) (P₂ : Matrix Ω₂ Ω₂ K) :
    Matrix (Ω₁ × Ω₂) (Ω₁ × Ω₂) K :=
  realCenteredKernel (fun p : Ω₁ × Ω₂ ↦ π₁ p.1 * π₂ p.2) (P₁ ⊗ₖ P₂)

private lemma realCenteredKernel_mul_J {Ω K : Type*} [Fintype Ω] [Field K]
    {π : Ω → K} {P : Matrix Ω Ω K} (hπ : ∀ a, π a ≠ 0) (hπ_sum : ∑ a : Ω, π a = 1)
    (hrow : ∀ a, ∑ b : Ω, P a b = π a) (hcol : ∀ b, ∑ a : Ω, P a b = π b) :
    realCenteredKernel π P * Matrix.of (fun (_ : Ω) b ↦ π b) = 0 ∧
    Matrix.of (fun (_ : Ω) b ↦ π b) * realCenteredKernel π P = 0 := by
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, realCenteredKernel, Matrix.of_apply, Matrix.zero_apply,
      ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div, hrow a, hπ_sum,
      div_self (hπ a), sub_self, zero_mul]
  · ext a b
    simp only [Matrix.mul_apply, realCenteredKernel, Matrix.of_apply, Matrix.zero_apply]
    have hterm : ∀ x : Ω, π x * (P x b / π x - π b) = P x b - π x * π b := fun x ↦ by
      rw [mul_sub, mul_div_cancel₀ _ (hπ x)]
    simp_rw [hterm, Finset.sum_sub_distrib, hcol b, ← Finset.sum_mul, hπ_sum, one_mul, sub_self]

/-- **Algebraic Paired Determinant Factorization (Appendix D.3, Eq. `eq:paired-limit`)**:
over any field `K`, if `P₁, P₂` have nowhere-zero marginals `π₁, π₂` summing to `1` with
row and column sums equal to `π₁, π₂`, then for every `c : K`,
`det(I - c R^{(2)}) = det(I - c R₁) * det(I - c R₂) * det(I - c (R₁ ⊗ₖ R₂))`. -/
theorem det_one_sub_pairedCenteredKernel {Ω₁ Ω₂ K : Type*}
    [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂] [DecidableEq Ω₂] [Field K]
    {π₁ : Ω₁ → K} {P₁ : Matrix Ω₁ Ω₁ K} {π₂ : Ω₂ → K} {P₂ : Matrix Ω₂ Ω₂ K}
    (hπ₁ : ∀ a, π₁ a ≠ 0) (hπ₁_sum : ∑ a : Ω₁, π₁ a = 1)
    (hrow₁ : ∀ a, ∑ b : Ω₁, P₁ a b = π₁ a) (hcol₁ : ∀ b, ∑ a : Ω₁, P₁ a b = π₁ b)
    (hπ₂ : ∀ a, π₂ a ≠ 0) (hπ₂_sum : ∑ a : Ω₂, π₂ a = 1)
    (hrow₂ : ∀ a, ∑ b : Ω₂, P₂ a b = π₂ a) (hcol₂ : ∀ b, ∑ a : Ω₂, P₂ a b = π₂ b)
    (c : K) :
    (1 - c • pairedCenteredKernel π₁ P₁ π₂ P₂).det =
      (1 - c • realCenteredKernel π₁ P₁).det *
      (1 - c • realCenteredKernel π₂ P₂).det *
      (1 - c • (realCenteredKernel π₁ P₁ ⊗ₖ realCenteredKernel π₂ P₂)).det := by
  let R₁ := realCenteredKernel π₁ P₁; let R₂ := realCenteredKernel π₂ P₂
  let J₁ : Matrix Ω₁ Ω₁ K := Matrix.of fun _ b ↦ π₁ b
  let J₂ : Matrix Ω₂ Ω₂ K := Matrix.of fun _ b ↦ π₂ b
  obtain ⟨hRJ₁, hJR₁⟩ := realCenteredKernel_mul_J hπ₁ hπ₁_sum hrow₁ hcol₁
  obtain ⟨_, hJR₂⟩ := realCenteredKernel_mul_J hπ₂ hπ₂_sum hrow₂ hcol₂
  have hR₁₂ : pairedCenteredKernel π₁ P₁ π₂ P₂ = R₁ ⊗ₖ J₂ + J₁ ⊗ₖ R₂ + R₁ ⊗ₖ R₂ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [pairedCenteredKernel, realCenteredKernel, R₁, R₂, J₁, J₂, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.of_apply]
    field_simp [hπ₁ a₁, hπ₂ a₂]; ring
  let A := R₁ ⊗ₖ J₂; let B := J₁ ⊗ₖ R₂; let C := R₁ ⊗ₖ R₂
  have hAB : A * B = 0 := by
    dsimp only [A, B]; rw [← Matrix.mul_kronecker_mul, hRJ₁, Matrix.zero_kronecker]
  have hAC : A * C = 0 := by
    dsimp only [A, C]; rw [← Matrix.mul_kronecker_mul, hJR₂, Matrix.kronecker_zero]
  have hBC : B * C = 0 := by
    dsimp only [B, C]; rw [← Matrix.mul_kronecker_mul, hJR₁, Matrix.zero_kronecker]
  have hfac : 1 - c • pairedCenteredKernel π₁ P₁ π₂ P₂ =
      (1 - c • A) * (1 - c • B) * (1 - c • C) := by
    rw [hR₁₂]
    calc 1 - c • (A + B + C)
        = (1 - c • A - c • B) * (1 - c • C) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.smul_mul, Matrix.mul_smul, hAC, hBC, smul_zero, sub_zero, smul_add]; abel
      _ = (1 - c • A) * (1 - c • B) * (1 - c • C) := by
            congr 1
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.smul_mul, Matrix.mul_smul, hAB, smul_zero, sub_zero]
  have hdetA : (1 - c • A).det = (1 - c • R₁).det := by
    let X : Matrix (Ω₁ × Ω₂) Ω₁ K := Matrix.of fun p a ↦ -c * R₁ p.1 a
    let Y : Matrix Ω₁ (Ω₁ × Ω₂) K := Matrix.of fun a q ↦ if a = q.1 then π₂ q.2 else 0
    have hXY : 1 + X * Y = 1 - c • A := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        A, J₂, X, Y, Matrix.kronecker_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hYX : 1 + Y * X = 1 - c • R₁ := by
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        X, Y, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_mul, hπ₂_sum, one_mul]; ring
    rw [← hXY, Matrix.det_one_add_mul_comm, hYX]
  have hdetB : (1 - c • B).det = (1 - c • R₂).det := by
    let X : Matrix (Ω₁ × Ω₂) Ω₂ K := Matrix.of fun p b ↦ -c * R₂ p.2 b
    let Y : Matrix Ω₂ (Ω₁ × Ω₂) K := Matrix.of fun b q ↦ if b = q.2 then π₁ q.1 else 0
    have hXY : 1 + X * Y = 1 - c • B := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        B, J₁, X, Y, Matrix.kronecker_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hYX : 1 + Y * X = 1 - c • R₂ := by
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        X, Y, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hπ₁_sum, one_mul]; ring
    rw [← hXY, Matrix.det_one_add_mul_comm, hYX]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, hdetA, hdetB]

/-- Spectral determinant formula for `1 - c • (T ⊗ₖ T)` where `T` is real symmetric. -/
theorem det_one_sub_kronecker_isHermitian_eq_prod {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {T : Matrix Ω Ω ℝ} (hT : T.IsHermitian) (c : ℝ) :
    (1 - c • (T ⊗ₖ T)).det =
      ∏ p : Ω × Ω, (1 - c * (hT.eigenvalues p.1 * hT.eigenvalues p.2)) := by
  let U : Matrix Ω Ω ℝ := (hT.eigenvectorUnitary : Matrix Ω Ω ℝ)
  let V : Matrix Ω Ω ℝ := star U
  let D : Matrix Ω Ω ℝ := Matrix.diagonal hT.eigenvalues
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hT.eigenvectorUnitary
  have hT_eq : T = U * D * V := by
    simpa [U, V, D, Unitary.conjStarAlgAut_apply] using hT.spectral_theorem
  have hUV_kron : (U ⊗ₖ U) * (V ⊗ₖ V) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hUV, Matrix.one_kronecker_one]
  have hconj : 1 - c • (T ⊗ₖ T) = (U ⊗ₖ U) * (1 - c • (D ⊗ₖ D)) * (V ⊗ₖ V) := by
    calc 1 - c • (T ⊗ₖ T)
        = (U ⊗ₖ U) * (V ⊗ₖ V) - c • ((U ⊗ₖ U) * (D ⊗ₖ D) * (V ⊗ₖ V)) := by
            rw [hUV_kron, hT_eq, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
      _ = (U ⊗ₖ U) * (1 - c • (D ⊗ₖ D)) * (V ⊗ₖ V) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
              Matrix.smul_mul]
  have hdiag : 1 - c • (D ⊗ₖ D) =
      Matrix.diagonal (fun p : Ω × Ω ↦ 1 - c * (hT.eigenvalues p.1 * hT.eigenvalues p.2)) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [D, Matrix.diagonal_kronecker_diagonal, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUV_kron,
    Matrix.det_one, one_mul, hdiag, Matrix.det_diagonal]

private lemma trace_pow_real_isHermitian_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {T : Matrix Ω Ω ℝ} (hT : T.IsHermitian) (ℓ : ℕ) :
    Matrix.trace (T ^ ℓ) = ∑ j : Ω, hT.eigenvalues j ^ ℓ := by
  let U : Matrix Ω Ω ℝ := (hT.eigenvectorUnitary : Matrix Ω Ω ℝ)
  let V : Matrix Ω Ω ℝ := star U; let D : Matrix Ω Ω ℝ := Matrix.diagonal hT.eigenvalues
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hT.eigenvectorUnitary
  have hVU : V * U = 1 := Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hT_eq : T = U * D * V := by
    simpa [U, V, D, Unitary.conjStarAlgAut_apply] using hT.spectral_theorem
  have hpow : ∀ m : ℕ, T ^ m = U * D ^ m * V := fun m ↦ by
    induction m with
    | zero => simp [hUV]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, hT_eq]
      calc U * D ^ m * V * (U * D * V) = U * D ^ m * (V * U) * D * V := by
              simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * V := by rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hpow ℓ, Matrix.trace_mul_cycle, hVU, Matrix.one_mul,
    show D ^ ℓ = Matrix.diagonal (fun j : Ω ↦ hT.eigenvalues j ^ ℓ) by
      simp [D, Matrix.diagonal_pow],
    Matrix.trace_diagonal]

private lemma conj_realCenteredKernel_eq_symmCenteredKernel {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ} (hπ : ∀ a, 0 < π₀ a) :
    Matrix.diagonal (fun a ↦ Real.sqrt (π₀ a)) * realCenteredKernel π₀ P₀ *
        Matrix.diagonal (fun a ↦ (Real.sqrt (π₀ a))⁻¹) =
      symmCenteredKernel π₀ P₀ := by
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, realCenteredKernel, symmCenteredKernel,
    Matrix.of_apply]
  have hsqa : Real.sqrt (π₀ a) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ a)
  have hsqb : Real.sqrt (π₀ b) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ b)
  rw [Real.sqrt_mul (hπ a).le (π₀ b)]
  calc Real.sqrt (π₀ a) * (P₀ a b / π₀ a - π₀ b) * (Real.sqrt (π₀ b))⁻¹
      = Real.sqrt (π₀ a) * (P₀ a b / (Real.sqrt (π₀ a) * Real.sqrt (π₀ a)) -
          Real.sqrt (π₀ b) * Real.sqrt (π₀ b)) * (Real.sqrt (π₀ b))⁻¹ := by
            rw [Real.mul_self_sqrt (hπ a).le, Real.mul_self_sqrt (hπ b).le]
    _ = P₀ a b / (Real.sqrt (π₀ a) * Real.sqrt (π₀ b)) -
          Real.sqrt (π₀ a) * Real.sqrt (π₀ b) := by field_simp [hsqa, hsqb]

/-- Spectral determinant formula for `1 - c • (R₀ ⊗ₖ R₀)` via `symmCenteredKernel π₀ P₀`. -/
theorem det_one_sub_kronecker_realCenteredKernel_eq_prod {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ} (hπ : ∀ a, 0 < π₀ a) (hP_symm : P₀.IsSymm) (c : ℝ) :
    (1 - c • (realCenteredKernel π₀ P₀ ⊗ₖ realCenteredKernel π₀ P₀)).det =
      ∏ p : Ω × Ω, (1 - c * ((symmCenteredKernel_isHermitian π₀ hP_symm).eigenvalues p.1 *
        (symmCenteredKernel_isHermitian π₀ hP_symm).eigenvalues p.2)) := by
  let D : Matrix Ω Ω ℝ := Matrix.diagonal (fun a ↦ Real.sqrt (π₀ a))
  let Dinv : Matrix Ω Ω ℝ := Matrix.diagonal (fun a ↦ (Real.sqrt (π₀ a))⁻¹)
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun a ↦ Real.sqrt (π₀ a) * (Real.sqrt (π₀ a))⁻¹) = fun _ ↦ (1 : ℝ) from
        funext fun a ↦ mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hπ a)), Matrix.diagonal_one]
  have hDD_kron : (D ⊗ₖ D) * (Dinv ⊗ₖ Dinv) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hDD, Matrix.one_kronecker_one]
  have hconj : (D ⊗ₖ D) * (1 - c • (realCenteredKernel π₀ P₀ ⊗ₖ realCenteredKernel π₀ P₀)) *
      (Dinv ⊗ₖ Dinv) = 1 - c • (symmCenteredKernel π₀ P₀ ⊗ₖ symmCenteredKernel π₀ P₀) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      hDD_kron]
    congr 2
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      conj_realCenteredKernel_eq_symmCenteredKernel hπ]
  rw [← det_one_sub_kronecker_isHermitian_eq_prod (symmCenteredKernel_isHermitian π₀ hP_symm) c,
    ← hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hDD_kron,
    Matrix.det_one, one_mul]

private lemma symmCenteredKernel_eig_nonconst_local {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {s : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Ω, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (j : Ω) (hμ0 : (symmCenteredKernel_isHermitian π₀ hP_symm).eigenvalues j ≠ 0) :
    IsNonconstantEigenvalue bk (s : ℂ)
      (((symmCenteredKernel_isHermitian π₀ hP_symm).eigenvalues j : ℝ) : ℂ) := by
  let hT := symmCenteredKernel_isHermitian π₀ hP_symm
  let z : Ω → ℝ := (hT.eigenvectorBasis j).ofLp
  let u₀ : Ω → ℝ := fun a ↦ Real.sqrt (π₀ a)
  have hTu₀ : (symmCenteredKernel π₀ P₀).mulVec u₀ = 0 := by
    funext a
    simp only [symmCenteredKernel, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, u₀]
    have hterm : ∀ b : Ω, (P₀ a b / Real.sqrt (π₀ a * π₀ b) - Real.sqrt (π₀ a * π₀ b)) *
        Real.sqrt (π₀ b) = P₀ a b / Real.sqrt (π₀ a) - Real.sqrt (π₀ a) * π₀ b := fun b ↦ by
      rw [sub_mul, Real.sqrt_mul (hπ a).le (π₀ b), div_mul_eq_mul_div,
        mul_div_mul_right _ _ (Real.sqrt_ne_zero'.mpr (hπ b)), mul_assoc,
        Real.mul_self_sqrt (hπ b).le]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hrow a, hπsum,
      mul_one]
    rw [sub_eq_zero, div_eq_iff (Real.sqrt_ne_zero'.mpr (hπ a)), Real.mul_self_sqrt (hπ a).le]
  have hz_orth : dotProduct z u₀ = 0 := by
    have h1 : hT.eigenvalues j * dotProduct z u₀ = 0 := by
      calc hT.eigenvalues j * dotProduct z u₀
          = dotProduct ((symmCenteredKernel π₀ P₀).mulVec z) u₀ := by
              rw [hT.mulVec_eigenvectorBasis j, smul_dotProduct, smul_eq_mul]
        _ = dotProduct z ((symmCenteredKernel π₀ P₀).mulVec u₀) := by
              simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              have hab : symmCenteredKernel π₀ P₀ b a = symmCenteredKernel π₀ P₀ a b := by
                simpa using congrFun (congrFun hT.eq a) b
              rw [hab]; ring
        _ = 0 := by rw [hTu₀, dotProduct_zero]
    exact (mul_eq_zero.mp h1).resolve_left hμ0
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have hE0 : hT.eigenvectorBasis j = 0 := by ext a; exact congrFun h0 a
    have hn : ‖hT.eigenvectorBasis j‖ = 1 := hT.eigenvectorBasis.orthonormal.1 j
    rw [hE0, norm_zero] at hn; exact zero_ne_one hn
  have hπC : ∀ a : Ω, bk.π (s : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
    simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
  let v : Ω → ℂ := fun a ↦ ((z a / Real.sqrt (π₀ a) : ℝ) : ℂ)
  refine ⟨v, fun hv0 ↦ hz0 (funext fun a ↦ ?_), ?_, fun a ↦ ?_⟩
  · exact (div_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp (congrFun hv0 a))).resolve_right
      (Real.sqrt_ne_zero'.mpr (hπ a))
  · have hterm : ∀ a : Ω, bk.π (s : ℂ) a * v a = ((z a * u₀ a : ℝ) : ℂ) := fun a ↦ by
      rw [hπC a]; simp only [v, u₀, ← Complex.ofReal_mul]; congr 1
      field_simp [Real.sqrt_ne_zero'.mpr (hπ a)]
      rw [Real.sq_sqrt (hπ a).le]; ring
    simp_rw [hterm, ← Complex.ofReal_sum]; exact_mod_cast hz_orth
  · have ha := congrFun (hT.mulVec_eigenvectorBasis j) a
    simp only [symmCenteredKernel, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul] at ha
    change ∑ b : Ω, (P₀ a b / Real.sqrt (π₀ a * π₀ b) - Real.sqrt (π₀ a * π₀ b)) * z b =
      hT.eigenvalues j * z a at ha
    have hcross : ∑ b : Ω, Real.sqrt (π₀ a * π₀ b) * z b = 0 := by
      have h1 : ∀ b : Ω, Real.sqrt (π₀ a * π₀ b) * z b = Real.sqrt (π₀ a) * (z b * u₀ b) :=
        fun b ↦ by rw [Real.sqrt_mul (hπ a).le (π₀ b)]; simp only [u₀]; ring
      simp_rw [h1, ← Finset.mul_sum]
      rw [show ∑ b : Ω, z b * u₀ b = dotProduct z u₀ from rfl, hz_orth, mul_zero]
    have hSz : ∑ b : Ω, P₀ a b / Real.sqrt (π₀ a * π₀ b) * z b = hT.eigenvalues j * z a := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hcross, sub_zero] at ha; exact ha
    have hterm : ∀ b : Ω, bk.K (s : ℂ) a b * v b =
        ((P₀ a b / Real.sqrt (π₀ a * π₀ b) * z b / Real.sqrt (π₀ a) : ℝ) : ℂ) := fun b ↦ by
      rw [BetheKernel.K, hP_eq a b, hπC a]
      simp only [v, ← Complex.ofReal_div, ← Complex.ofReal_mul]; congr 1
      rw [Real.sqrt_mul (hπ a).le (π₀ b)]
      field_simp [Real.sqrt_ne_zero'.mpr (hπ a), Real.sqrt_ne_zero'.mpr (hπ b), (hπ a).ne']
      rw [Real.sq_sqrt (hπ a).le]; ring
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.sum_div, hSz]
    simp only [v, ← Complex.ofReal_mul]; congr 1; ring

private lemma map_ofReal_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Matrix Ω Ω ℝ) (k : ℕ) :
    (A.map ((↑) : ℝ → ℂ)) ^ k = (A ^ k).map ((↑) : ℝ → ℂ) := by
  induction k with
  | zero => ext a b; by_cases h : a = b <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]; ext a b
    simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma cycleFactorDelta_real_eq_sum_eig_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {s : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Ω, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    cycleFactorDelta bk ℓ (s : ℂ) =
      ((∑ j : Ω, (symmCenteredKernel_isHermitian π₀ hP_symm).eigenvalues j ^ ℓ : ℝ) : ℂ) := by
  have hπC : ∀ a : Ω, bk.π (s : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
    simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
  have hπ_ne : ∀ a : Ω, bk.π (s : ℂ) a ≠ 0 := fun a ↦ by
    rw [hπC a]; exact Complex.ofReal_ne_zero.mpr (hπ a).ne'
  have hsumC : ∑ a : Ω, bk.π (s : ℂ) a = 1 := by
    simp only [hπC, ← Complex.ofReal_sum, hπsum, Complex.ofReal_one]
  have hRmap : bk.RMat (s : ℂ) = (realCenteredKernel π₀ P₀).map ((↑) : ℝ → ℂ) := by
    ext a b
    simp only [BetheKernel.RMat, BetheKernel.KMat, BetheKernel.JMat, BetheKernel.K,
      realCenteredKernel, Matrix.sub_apply, Matrix.of_apply, Matrix.map_apply, hP_eq, hπC,
      Complex.ofReal_sub, Complex.ofReal_div]
  let D : Matrix Ω Ω ℝ := Matrix.diagonal (fun a ↦ Real.sqrt (π₀ a))
  let Dinv : Matrix Ω Ω ℝ := Matrix.diagonal (fun a ↦ (Real.sqrt (π₀ a))⁻¹)
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun a ↦ (Real.sqrt (π₀ a))⁻¹ * Real.sqrt (π₀ a)) = fun _ ↦ (1 : ℝ) from
        funext fun a ↦ inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hπ a)), Matrix.diagonal_one]
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun a ↦ Real.sqrt (π₀ a) * (Real.sqrt (π₀ a))⁻¹) = fun _ ↦ (1 : ℝ) from
        funext fun a ↦ mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hπ a)), Matrix.diagonal_one]
  have hconj_pow : ∀ k : ℕ, (symmCenteredKernel π₀ P₀) ^ k =
      D * (realCenteredKernel π₀ P₀) ^ k * Dinv := fun k ↦ by
    induction k with
    | zero => simp [hDDinv]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, ← conj_realCenteredKernel_eq_symmCenteredKernel hπ]
      calc D * (realCenteredKernel π₀ P₀) ^ k * Dinv * (D * realCenteredKernel π₀ P₀ * Dinv)
          = D * (realCenteredKernel π₀ P₀) ^ k * (Dinv * D) * realCenteredKernel π₀ P₀ * Dinv := by
              simp only [Matrix.mul_assoc]
        _ = D * ((realCenteredKernel π₀ P₀) ^ k * realCenteredKernel π₀ P₀) * Dinv := by
              rw [hDinvD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr_real : Matrix.trace ((realCenteredKernel π₀ P₀) ^ ℓ) =
      ∑ j : Ω, (symmCenteredKernel_isHermitian π₀ hP_symm).eigenvalues j ^ ℓ := by
    rw [← trace_pow_real_isHermitian_eq_sum (symmCenteredKernel_isHermitian π₀ hP_symm) ℓ,
      hconj_pow ℓ, Matrix.trace_mul_cycle, hDinvD, Matrix.one_mul]
  rw [cycleFactorDelta_eq_trace_RMat bk hπ_ne hsumC hℓ, hRmap, map_ofReal_pow, ← htr_real]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.ofReal_sum]

private lemma symmCenteredKernel_eig_prod_abs_lt_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} (hd : 2 ≤ d) {s : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Ω, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hKS : StrictKS bk d s) (p : Ω × Ω) :
    |((d : ℝ) - 1) * ((symmCenteredKernel_isHermitian π₀ hP_symm).eigenvalues p.1 *
      (symmCenteredKernel_isHermitian π₀ hP_symm).eigenvalues p.2)| < 1 := by
  let μ := (symmCenteredKernel_isHermitian π₀ hP_symm).eigenvalues
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
  have hsq : ∀ j : Ω, ((d : ℝ) - 1) * μ j ^ 2 < 1 := fun j ↦ by
    by_cases h0 : μ j = 0
    · simp [h0]
    · have hks := hKS _ (symmCenteredKernel_eig_nonconst_local hP_eq hπ hπsum hP_symm hrow j h0)
      simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hks
  rw [abs_mul, abs_of_pos hd1, abs_mul]
  have h2 : 2 * (|μ p.1| * |μ p.2|) ≤ μ p.1 ^ 2 + μ p.2 ^ 2 := by
    nlinarith [sq_nonneg (|μ p.1| - |μ p.2|), sq_abs (μ p.1), sq_abs (μ p.2)]
  nlinarith [hsq p.1, hsq p.2]

/-- Under `StrictKS bk d s` (`d ≥ 2`), `det(I - (d - 1)(R_s ⊗ₖ R_s)) > 0`. -/
theorem det_one_sub_kronecker_realCenteredKernel_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} (hd : 2 ≤ d) {s : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Ω, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hKS : StrictKS bk d s) :
    0 < (1 - ((d : ℝ) - 1) • (realCenteredKernel π₀ P₀ ⊗ₖ realCenteredKernel π₀ P₀)).det := by
  rw [det_one_sub_kronecker_realCenteredKernel_eq_prod hπ hP_symm]
  refine Finset.prod_pos fun p _ ↦ ?_
  linarith [(abs_lt.mp (symmCenteredKernel_eig_prod_abs_lt_one hd hP_eq hπ hπsum hP_symm hrow
    hKS p)).2]

/-- **Log-Determinant Series Identity (Appendix D.3, proof of Lemma 5.5(3) from Eq. (65))**:
under `StrictKS bk d s` (`d ≥ 2`),
`-1/2 * log det(I - (d - 1)(R_s ⊗ₖ R_s)) = ∑' ℓ, λ_{ℓ+1} * (Re δ_{ℓ+1}(s))²`. -/
theorem neg_half_log_det_one_sub_kronecker_eq_tsum_cycleFactorDelta {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {bk : BetheKernel Ω} {d : ℕ} (hd : 2 ≤ d) {s : ℝ} {π₀ : Ω → ℝ}
    {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Ω, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hKS : StrictKS bk d s) :
    -(1 / 2 : ℝ) *
        Real.log (1 - ((d : ℝ) - 1) •
          (realCenteredKernel π₀ P₀ ⊗ₖ realCenteredKernel π₀ P₀)).det =
      ∑' ℓ : ℕ, cyclePoissonMean d (ℓ + 1) * (cycleFactorDelta bk (ℓ + 1) (s : ℂ)).re ^ 2 := by
  let μ := (symmCenteredKernel_isHermitian π₀ hP_symm).eigenvalues
  have habs_lt : ∀ p : Ω × Ω, |((d : ℝ) - 1) * (μ p.1 * μ p.2)| < 1 :=
    symmCenteredKernel_eig_prod_abs_lt_one hd hP_eq hπ hπsum hP_symm hrow hKS
  have hpos_fac : ∀ p : Ω × Ω, 0 < 1 - ((d : ℝ) - 1) * (μ p.1 * μ p.2) := fun p ↦ by
    linarith [(abs_lt.mp (habs_lt p)).2]
  have hsum_all :
      HasSum (fun ℓ : ℕ ↦ ∑ p : Ω × Ω, (1 / 2 : ℝ) *
          ((((d : ℝ) - 1) * (μ p.1 * μ p.2)) ^ (ℓ + 1) / ((ℓ : ℝ) + 1)))
        (∑ p : Ω × Ω, -(1 / 2 : ℝ) * Real.log (1 - ((d : ℝ) - 1) * (μ p.1 * μ p.2))) := by
    have h0 := hasSum_sum fun p (_ : p ∈ (Finset.univ : Finset (Ω × Ω))) ↦
      (Real.hasSum_pow_div_log_of_abs_lt_one (habs_lt p)).mul_left (1 / 2 : ℝ)
    simpa only [mul_neg, neg_mul] using h0
  have hlhs : ∑ p : Ω × Ω, -(1 / 2 : ℝ) * Real.log (1 - ((d : ℝ) - 1) * (μ p.1 * μ p.2)) =
      -(1 / 2 : ℝ) *
        Real.log (1 - ((d : ℝ) - 1) •
          (realCenteredKernel π₀ P₀ ⊗ₖ realCenteredKernel π₀ P₀)).det := by
    rw [det_one_sub_kronecker_realCenteredKernel_eq_prod hπ hP_symm,
      Real.log_prod fun p _ ↦ (hpos_fac p).ne', Finset.mul_sum]
  have hfn : (fun ℓ : ℕ ↦ ∑ p : Ω × Ω, (1 / 2 : ℝ) *
        ((((d : ℝ) - 1) * (μ p.1 * μ p.2)) ^ (ℓ + 1) / ((ℓ : ℝ) + 1))) =
      fun ℓ : ℕ ↦ cyclePoissonMean d (ℓ + 1) * (cycleFactorDelta bk (ℓ + 1) (s : ℂ)).re ^ 2 := by
    funext ℓ
    have hδ : (cycleFactorDelta bk (ℓ + 1) (s : ℂ)).re = ∑ j : Ω, μ j ^ (ℓ + 1) := by
      rw [cycleFactorDelta_real_eq_sum_eig_pow hP_eq hπ hπsum hP_symm hrow (Nat.succ_pos ℓ),
        Complex.ofReal_re]
    rw [hδ, cyclePoissonMean, sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hℓ_ne : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_pow, mul_pow]; push_cast; field_simp [hℓ_ne]
  rw [hlhs, hfn] at hsum_all
  exact hsum_all.tsum_eq.symm

/-- **Exponential Log-Determinant Identity (`(B4)`, Appendix D.3, proof of Lemma 5.5(3))**:
under `StrictKS bk d s` (`d ≥ 2`),
`(√det(I - (d - 1)(R_s ⊗ₖ R_s)))⁻¹ = exp(∑' ℓ, λ_{ℓ+1} * (Re δ_{ℓ+1}(s))²)`. -/
theorem inv_sqrt_det_one_sub_kronecker_eq_exp_tsum_cycleFactorDelta {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {bk : BetheKernel Ω} {d : ℕ} (hd : 2 ≤ d) {s : ℝ} {π₀ : Ω → ℝ}
    {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Ω, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hKS : StrictKS bk d s) :
    (Real.sqrt (1 - ((d : ℝ) - 1) •
        (realCenteredKernel π₀ P₀ ⊗ₖ realCenteredKernel π₀ P₀)).det)⁻¹ =
      Real.exp (∑' ℓ : ℕ,
        cyclePoissonMean d (ℓ + 1) * (cycleFactorDelta bk (ℓ + 1) (s : ℂ)).re ^ 2) := by
  have hdet_pos := det_one_sub_kronecker_realCenteredKernel_pos hd hP_eq hπ hπsum hP_symm hrow hKS
  rw [← neg_half_log_det_one_sub_kronecker_eq_tsum_cycleFactorDelta hd hP_eq hπ hπsum hP_symm hrow
    hKS]
  set Δ : ℝ := (1 - ((d : ℝ) - 1) •
    (realCenteredKernel π₀ P₀ ⊗ₖ realCenteredKernel π₀ P₀)).det
  rw [show -(1 / 2 : ℝ) * Real.log Δ = -(Real.log Δ * (1 / 2 : ℝ)) by ring, Real.exp_neg,
    ← Real.rpow_def_of_pos hdet_pos, ← Real.sqrt_eq_rpow]

/-- Norm-squared variant of `inv_sqrt_det_one_sub_kronecker_eq_exp_tsum_cycleFactorDelta`,
directly matching the RHS of `TruncatedRSSCData.hB4` on the real line. -/
theorem inv_sqrt_det_one_sub_kronecker_eq_exp_tsum_norm_sq {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {bk : BetheKernel Ω} {d : ℕ} (hd : 2 ≤ d) {s : ℝ} {π₀ : Ω → ℝ}
    {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Ω, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hKS : StrictKS bk d s) :
    (Real.sqrt (1 - ((d : ℝ) - 1) •
        (realCenteredKernel π₀ P₀ ⊗ₖ realCenteredKernel π₀ P₀)).det)⁻¹ =
      Real.exp (∑' ℓ : ℕ,
        cyclePoissonMean d (ℓ + 1) * ‖cycleFactorDelta bk (ℓ + 1) (s : ℂ)‖ ^ 2) := by
  rw [inv_sqrt_det_one_sub_kronecker_eq_exp_tsum_cycleFactorDelta hd hP_eq hπ hπsum hP_symm hrow
    hKS]
  congr 1; refine tsum_congr fun ℓ ↦ ?_
  rw [cycleFactorDelta_real_eq_sum_eig_pow hP_eq hπ hπsum hP_symm hrow (Nat.succ_pos ℓ),
    Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Specialization to `centeredKernel π₀ P₀` on `Fin m`, matching `MomentBoundsAsymp.lean`. -/
theorem inv_sqrt_det_one_sub_kronecker_centeredKernel_eq_exp_tsum {m d : ℕ} (hd : 2 ≤ d)
    {bk : BetheKernel (Fin m)} {s : ℝ} {π₀ : Fin m → ℝ} {P₀ : Matrix (Fin m) (Fin m) ℝ}
    (hP_eq : ∀ a b : Fin m, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Fin m, 0 < π₀ a) (hπsum : ∑ a : Fin m, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Fin m, ∑ b : Fin m, P₀ a b = π₀ a)
    (hKS : StrictKS bk d s) :
    (Real.sqrt (1 - ((d : ℝ) - 1) • (centeredKernel π₀ P₀ ⊗ₖ centeredKernel π₀ P₀)).det)⁻¹ =
      Real.exp (∑' ℓ : ℕ,
        cyclePoissonMean d (ℓ + 1) * (cycleFactorDelta bk (ℓ + 1) (s : ℂ)).re ^ 2) :=
  inv_sqrt_det_one_sub_kronecker_eq_exp_tsum_cycleFactorDelta hd hP_eq hπ hπsum hP_symm hrow hKS

end LogDetSeries

/-! ### 2. Weighted Short-Cycle Joint Factorial-Moment Ratios (`eq:common-cycle-moments`) -/

section WeightedCycleMoments

private lemma integral_cmMeasure_ofReal {d n : ℕ} (f : RegPairing d n → ℝ) :
    ∫ g, (f g : ℂ) ∂cmMeasure d n = ((∫ g, f g ∂cmMeasure d n : ℝ) : ℂ) := by
  simp only [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]

private lemma integral_cmMeasure_add {d n : ℕ} (f h : RegPairing d n → ℝ) :
    ∫ g, (f g + h g) ∂cmMeasure d n = (∫ g, f g ∂cmMeasure d n) + ∫ g, h g ∂cmMeasure d n := by
  simp only [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    smul_eq_mul, Finset.sum_add_distrib, mul_add]

private lemma integral_cmMeasure_sub {d n : ℕ} (f h : RegPairing d n → ℝ) :
    ∫ g, (f g - h g) ∂cmMeasure d n = (∫ g, f g ∂cmMeasure d n) - ∫ g, h g ∂cmMeasure d n := by
  simp only [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    smul_eq_mul, Finset.sum_sub_distrib, mul_sub]

private lemma half_le_log_two_local : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg,
      inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul; linarith
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) h2

private lemma integral_weighted_shortCycleFallProd_eq_sum_profiles {d n m L : ℕ}
    (bk : BetheKernel (Fin m)) (s : ℝ) (j : Fin L → ℕ) :
    ∫ g, (normPartitionFnPairing bk g (s : ℂ)).re * (shortCycleFallProd d n L j g : ℝ)
        ∂cmMeasure d n =
      ∑ p ∈ feasibleProfilesFinset n d m,
        (profileComplexWeight bk (s : ℂ) p.1 p.2).re *
          ((#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ)⁻¹ *
            ∑ σ ∈ (Finset.univ : Finset (Fin n → Fin m)).filter (fun σ ↦ vertexSpinCount σ = p.1),
              (#(compatiblePairings d σ p.2) : ℝ) *
                ∫ g, (shortCycleFallProd d n L j g : ℝ) ∂(ProbabilityTheory.cond (cmMeasure d n)
                  {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = p.2})) := by
  classical
  let P_all : Finset (RegPairing d n) := SimpleGraph.pairingFinset (RegHalfEdge d n)
  have hinner : ∀ σ : Fin n → Fin m, ∀ E : Fin m → Fin m → ℕ,
      (#(compatiblePairings d σ E) : ℝ) *
        ∫ g, (shortCycleFallProd d n L j g : ℝ) ∂(ProbabilityTheory.cond (cmMeasure d n)
          {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E}) =
        ∑ g ∈ compatiblePairings d σ E, (shortCycleFallProd d n L j g : ℝ) := fun σ E ↦ by
    rw [cond_configPairingMeasure_profile_eq_uniformOn, Finset.integral_uniformOn_finset,
      smul_eq_mul, ← mul_assoc]
    by_cases h0 : #(compatiblePairings d σ E) = 0
    · rw [Finset.card_eq_zero.mp h0, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul,
        Finset.sum_empty]
    · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h0), one_mul]
  simp_rw [hinner]
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    smul_eq_mul]
  have hrewrite :
      ∑ p ∈ feasibleProfilesFinset n d m,
        (profileComplexWeight bk (s : ℂ) p.1 p.2).re *
          ((#P_all : ℝ)⁻¹ *
            ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦ vertexSpinCount σ = p.1),
              ∑ g ∈ compatiblePairings d σ p.2, (shortCycleFallProd d n L j g : ℝ)) =
      (#P_all : ℝ)⁻¹ *
        ∑ p ∈ feasibleProfilesFinset n d m, ∑ g ∈ P_all,
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦ spinProfile σ g = p),
            (normConfigWeightPairing bk g (s : ℂ) σ).re * (shortCycleFallProd d n L j g : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
    have hswap :
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦ vertexSpinCount σ = p.1),
          (profileComplexWeight bk (s : ℂ) p.1 p.2).re *
            ∑ g ∈ compatiblePairings d σ p.2, (shortCycleFallProd d n L j g : ℝ) =
        ∑ σ : Fin n → Fin m, ∑ g ∈ P_all,
          if spinProfile σ g = p then
            (profileComplexWeight bk (s : ℂ) p.1 p.2).re * (shortCycleFallProd d n L j g : ℝ)
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hv : vertexSpinCount σ = p.1
      · simp only [hv, ↓reduceIte, Finset.mul_sum, compatiblePairings, Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ ↦ by
          rw [mul_ite, mul_zero]
          have heq : (halfEdgeEdgeCount (fun h ↦ σ h.1) g = p.2) ↔ spinProfile σ g = p := by
            simp [spinProfile, hv, Prod.ext_iff]
          simp only [heq]
      · simp only [hv, ↓reduceIte]
        exact (Finset.sum_eq_zero fun g _ ↦ by
          have hne : spinProfile σ g ≠ p := fun h ↦ hv (congrArg Prod.fst h); simp [hne]).symm
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [normConfigWeightPairing_eq_profileComplexWeight bk (SimpleGraph.mem_pairingFinset.mp hg)
      (s : ℂ) σ]
    rcases Prod.mk.inj (Finset.mem_filter.mp hσ).2 with ⟨h1, h2⟩; rw [h1, h2]
  rw [hrewrite]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rw [normPartitionFnPairing, Complex.re_sum, Finset.sum_mul]
  exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := feasibleProfilesFinset n d m)
    (g := fun σ : Fin n → Fin m ↦ spinProfile σ g)
    (fun σ _ ↦ spinProfile_mem_feasibleProfilesFinset σ (SimpleGraph.mem_pairingFinset.mp hg))
    (fun σ ↦ (normConfigWeightPairing bk g (s : ℂ) σ).re *
      (shortCycleFallProd d n L j g : ℝ))).symm

private lemma expectedProfileContrib_re_eq_profile_sum {d n m : ℕ}
    (bk : BetheKernel (Fin m)) (s : ℝ) (p : (Fin m → ℕ) × (Fin m → Fin m → ℕ)) :
    (expectedProfileContrib d n m bk (s : ℂ) p.1 p.2).re =
      (profileComplexWeight bk (s : ℂ) p.1 p.2).re *
        ((#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ)⁻¹ *
          ∑ σ ∈ (Finset.univ : Finset (Fin n → Fin m)).filter (fun σ ↦ vertexSpinCount σ = p.1),
            (#(compatiblePairings d σ p.2) : ℝ)) := by
  classical
  rcases p with ⟨vCount, E⟩
  let P_all : Finset (RegPairing d n) := SimpleGraph.pairingFinset (RegHalfEdge d n)
  rw [expectedProfileContrib_eq_weight_mul_count, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  congr 1
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    smul_eq_mul]
  congr 1
  have hnat :
      ∑ g ∈ P_all, #(Finset.univ.filter fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦ vertexSpinCount σ = vCount),
        #(compatiblePairings d σ E) := by
    calc ∑ g ∈ P_all, #(Finset.univ.filter fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E))
        = ∑ g ∈ P_all, ∑ σ : Fin n → Fin m, if spinProfile σ g = (vCount, E) then 1 else 0 := by
            simp_rw [Finset.card_filter]
      _ = ∑ σ : Fin n → Fin m, ∑ g ∈ P_all, if spinProfile σ g = (vCount, E) then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦ vertexSpinCount σ = vCount),
            #(compatiblePairings d σ E) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            by_cases hv : vertexSpinCount σ = vCount
            · simp only [hv, ↓reduceIte, compatiblePairings, Finset.card_filter, spinProfile,
                Prod.mk.injEq, true_and]; rfl
            · simp only [hv, ↓reduceIte]
              exact Finset.sum_eq_zero fun g _ ↦ by
                have hne : spinProfile σ g ≠ (vCount, E) := fun h ↦ hv (congrArg Prod.fst h)
                simp [hne]
  exact_mod_cast hnat

private lemma profileComplexWeight_real_nonneg {m : ℕ}
    {bk : BetheKernel (Fin m)} {s : ℝ} {π₀ : Fin m → ℝ} {P₀ : Fin m → Fin m → ℝ}
    (hP_eq : ∀ a b : Fin m, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hP_nn : ∀ a b : Fin m, 0 ≤ P₀ a b) (hπ_pos : ∀ a : Fin m, 0 < π₀ a)
    (hrow : ∀ a : Fin m, ∑ b : Fin m, P₀ a b = π₀ a)
    (vCount : Fin m → ℕ) (E : Fin m → Fin m → ℕ) :
    (profileComplexWeight bk (s : ℂ) vCount E).im = 0 ∧
      0 ≤ (profileComplexWeight bk (s : ℂ) vCount E).re := by
  have hπC : ∀ a : Fin m, bk.π (s : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
    simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
  have hMC : ∀ a b : Fin m, bk.M (s : ℂ) a b = ((P₀ a b / (π₀ a * π₀ b) : ℝ) : ℂ) := fun a b ↦ by
    rw [BetheKernel.M, hP_eq a b, hπC a, hπC b, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  let r : ℝ := (∏ a : Fin m, π₀ a ^ vCount a) *
    ((∏ p ∈ strictUpperPairs m, (P₀ p.1 p.2 / (π₀ p.1 * π₀ p.2)) ^ E p.1 p.2) *
      ∏ a : Fin m, (P₀ a a / (π₀ a * π₀ a)) ^ (E a a / 2))
  have hr_nn : 0 ≤ r := mul_nonneg (Finset.prod_nonneg fun a _ ↦ pow_nonneg (hπ_pos a).le _)
    (mul_nonneg (Finset.prod_nonneg fun p _ ↦ pow_nonneg
        (div_nonneg (hP_nn p.1 p.2) (mul_pos (hπ_pos p.1) (hπ_pos p.2)).le) _)
      (Finset.prod_nonneg fun a _ ↦ pow_nonneg
        (div_nonneg (hP_nn a a) (mul_pos (hπ_pos a) (hπ_pos a)).le) _))
  have hr_eq : profileComplexWeight bk (s : ℂ) vCount E = (r : ℂ) := by
    simp only [r, profileComplexWeight, hπC, hMC, Complex.ofReal_mul, Complex.ofReal_prod,
      Complex.ofReal_pow]
  rw [hr_eq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, hr_nn⟩

/-- **Weighted Short-Cycle Joint Factorial-Moment Ratios (`eq:common-cycle-moments`, general
quadratic-form hypothesis)**: for `d ≥ 3`, real nonnegative `P(s) = P₀` with positive marginal
`π₀`, `ρᵀ M(s) ρ ≤ 1` on the simplex, and an eventual positive lower bound on `Re a_n(s)`,
`𝔼[Re(𝒵_G(s)) C_{L,n}] / Re(a_n(s)) → ∏_{ℓ=1}^L (λ_ℓ (1 + Re δ_ℓ(s)))^{j_ℓ}`. -/
theorem weighted_short_cycle_factorial_moments_of_quad {d m L : ℕ} (hd : 3 ≤ d)
    {bk : BetheKernel (Fin m)} {s : ℝ} {π₀ : Fin m → ℝ} {P₀ : Fin m → Fin m → ℝ}
    (hP_eq : ∀ a b : Fin m, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hP_nn : ∀ a b : Fin m, 0 ≤ P₀ a b) (hπ_pos : ∀ a : Fin m, 0 < π₀ a)
    (hπ_sum : ∑ a : Fin m, π₀ a = 1) (hrow : ∀ a : Fin m, ∑ b : Fin m, P₀ a b = π₀ a)
    (hquad : ∀ ρ : Fin m → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a : Fin m, ρ a = 1 →
      ∑ a : Fin m, ∑ b : Fin m, ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b ≤ 1)
    (ha_lb : ∃ c_a > (0 : ℝ), ∀ᶠ n in admissibleFilter d,
      c_a ≤ (cmFirstMoment d n bk (s : ℂ)).re)
    (j : Fin L → ℕ) :
    Tendsto (fun n ↦
      (∫ g, (normPartitionFnPairing bk g (s : ℂ)).re *
        (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n) /
      (cmFirstMoment d n bk (s : ℂ)).re)
      (admissibleFilter d)
      (𝓝 (∏ ℓ : Fin L,
        (cyclePoissonMean d (ℓ.1 + 1) *
          (1 + (cycleFactorDelta bk (ℓ.1 + 1) (s : ℂ)).re)) ^ (j ℓ))) := by
  classical
  have hm_ne : Nonempty (Fin m) := by
    by_contra hempty
    have : IsEmpty (Fin m) := not_nonempty_iff.mp hempty
    simp at hπ_sum
  let targetFn : (Fin m → ℝ) × (Fin m → Fin m → ℝ) → ℝ := fun p ↦
    ∏ ℓ : Fin L, (cyclePoissonMean d (ℓ.1 + 1) *
      Matrix.trace ((profileTransMat p.1 p.2) ^ (ℓ.1 + 1))) ^ (j ℓ)
  have htarget_eq : targetFn (π₀, P₀) =
      ∏ ℓ : Fin L, (cyclePoissonMean d (ℓ.1 + 1) *
        (1 + (cycleFactorDelta bk (ℓ.1 + 1) (s : ℂ)).re)) ^ (j ℓ) := by
    dsimp only [targetFn]; refine Finset.prod_congr rfl fun ℓ _ ↦ ?_; congr 2
    have hπC : ∀ a : Fin m, bk.π (s : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
      simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
    have hKmap : bk.KMat (s : ℂ) = (profileTransMat π₀ P₀).map ((↑) : ℝ → ℂ) := by
      ext a b
      simp only [BetheKernel.KMat, BetheKernel.K, profileTransMat, Matrix.of_apply,
        Matrix.map_apply, hP_eq, hπC, Complex.ofReal_div]
    have htrC : ((Matrix.trace ((profileTransMat π₀ P₀) ^ (ℓ.1 + 1)) : ℝ) : ℂ) =
        1 + cycleFactorDelta bk (ℓ.1 + 1) (s : ℂ) := by
      rw [cycleFactorDelta, add_sub_cancel, hKmap, map_ofReal_pow]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.ofReal_sum]
    simpa only [Complex.ofReal_re, Complex.add_re, Complex.one_re] using congrArg Complex.re htrC
  have htarget_cont : ContinuousAt targetFn (π₀, P₀) := by
    have htrans_cont : ∀ a b : Fin m,
        ContinuousAt (fun p : (Fin m → ℝ) × (Fin m → Fin m → ℝ) ↦ profileTransMat p.1 p.2 a b)
          (π₀, P₀) := fun a b ↦ by
      have hnum : ContinuousAt (fun p : (Fin m → ℝ) × (Fin m → Fin m → ℝ) ↦ p.2 a b) (π₀, P₀) :=
        ((continuous_apply b).comp ((continuous_apply a).comp continuous_snd)).continuousAt
      have hden : ContinuousAt (fun p : (Fin m → ℝ) × (Fin m → Fin m → ℝ) ↦ p.1 a) (π₀, P₀) :=
        ((continuous_apply a).comp continuous_fst).continuousAt
      exact hnum.div hden (hπ_pos a).ne'
    have hpow_cont : ∀ (k : ℕ) (a b : Fin m),
        ContinuousAt (fun p : (Fin m → ℝ) × (Fin m → Fin m → ℝ) ↦
          ((profileTransMat p.1 p.2) ^ k) a b) (π₀, P₀) := fun k ↦ by
      induction k with
      | zero => intro a b; simp only [pow_zero]; exact continuousAt_const
      | succ k ih =>
        intro a b; simp only [pow_succ, Matrix.mul_apply]
        exact tendsto_finsetSum Finset.univ fun c _ ↦ (ih a c).mul (htrans_cont c b)
    exact tendsto_finsetProd Finset.univ fun ℓ _ ↦
      (continuousAt_const.mul (tendsto_finsetSum Finset.univ fun a _ ↦
        hpow_cont (ℓ.1 + 1) a a)).pow (j ℓ)
  let L₀ : ℝ := targetFn (π₀, P₀)
  rw [← htarget_eq, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c_a, hc_a, ha_ev⟩ := ha_lb
  let π_min : ℝ := Finset.univ.inf' Finset.univ_nonempty π₀
  have hπ_min_pos : 0 < π_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hπ_pos a
  let c₀ : ℝ := π_min / 2; have hc₀_pos : 0 < c₀ := half_pos hπ_min_pos
  obtain ⟨r_cont, hr_cont, hcont_ball⟩ :=
    Metric.continuousAt_iff.mp htarget_cont (ε / 3) (by positivity)
  let δ : ℝ := min c₀ r_cont; have hδ_pos : 0 < δ := lt_min hc₀_pos hr_cont
  obtain ⟨C_cond, _, hC_cond⟩ :=
    cond_shortCycleFallProd_expect_approx (d := d) (m := m) (by omega) j hc₀_pos
  let E_tot := totalEdges j
  let C₁ : ℝ := ((m : ℝ) + 1) + 2 * (m : ℝ) * Real.log (d : ℝ) + 4 * ((m : ℝ) + 1)
  let C_bad : ℝ := C₁ + ((m + m * m : ℕ) : ℝ) + 2 * ((m * m : ℕ) : ℝ) * Real.log (d : ℝ)
  let η : ℝ := (1 / 8 : ℝ) * δ ^ 2; have hη_pos : 0 < η := by positivity
  have hbad_tend : Tendsto (fun n : ℕ ↦
      ((((n * d * d : ℕ) : ℝ) ^ E_tot + |L₀|) *
        (((n : ℝ) + 1) ^ C_bad * Real.exp (-η * (n : ℝ)))) / c_a) atTop (𝓝 0) := by
    have h1 : ∀ C_p : ℝ,
        Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ C_p * Real.exp (-η * (n : ℝ))) atTop (𝓝 0) :=
      fun C_p ↦ by
        have h0 : Tendsto (fun x : ℝ ↦ x ^ C_p * Real.exp (-η * x)) atTop (𝓝 0) := by
          simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C_p η hη_pos
        have hshift : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ C_p * Real.exp (-η * ((n : ℝ) + 1)))
            atTop (𝓝 0) :=
          h0.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hscaled := hshift.const_mul (Real.exp η)
        rw [mul_zero] at hscaled
        refine hscaled.congr fun n ↦ ?_
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hdom : Tendsto (fun n : ℕ ↦
        (((d * d : ℕ) : ℝ) ^ E_tot * (((n : ℝ) + 1) ^ (C_bad + (E_tot : ℝ)) *
            Real.exp (-η * (n : ℝ))) +
          |L₀| * (((n : ℝ) + 1) ^ C_bad * Real.exp (-η * (n : ℝ)))) / c_a)
        atTop (𝓝 0) := by
      have hnum := ((h1 (C_bad + (E_tot : ℝ))).const_mul (((d * d : ℕ) : ℝ) ^ E_tot)).add
        ((h1 C_bad).const_mul |L₀|)
      simpa using hnum.div_const c_a
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hdom
    refine div_le_div_of_nonneg_right ?_ hc_a.le
    have hpow_le : (((n * d * d : ℕ) : ℝ) ^ E_tot) * ((n : ℝ) + 1) ^ C_bad ≤
        ((d * d : ℕ) : ℝ) ^ E_tot * ((n : ℝ) + 1) ^ (C_bad + (E_tot : ℝ)) := by
      conv_rhs => rw [Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1), Real.rpow_natCast]
      have hn_le : (n : ℝ) ^ E_tot ≤ ((n : ℝ) + 1) ^ E_tot :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) E_tot
      rw [show (((n * d * d : ℕ) : ℝ) ^ E_tot) = ((d * d : ℕ) : ℝ) ^ E_tot * (n : ℝ) ^ E_tot by
        push_cast; ring]
      calc ((d * d : ℕ) : ℝ) ^ E_tot * (n : ℝ) ^ E_tot * ((n : ℝ) + 1) ^ C_bad
          ≤ ((d * d : ℕ) : ℝ) ^ E_tot * ((n : ℝ) + 1) ^ E_tot * ((n : ℝ) + 1) ^ C_bad := by gcongr
        _ = ((d * d : ℕ) : ℝ) ^ E_tot * (((n : ℝ) + 1) ^ C_bad * ((n : ℝ) + 1) ^ E_tot) := by ring
    rw [add_mul]
    have h1' := mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos (-η * (n : ℝ))).le
    linarith
  have hcond_ev : ∀ᶠ n : ℕ in atTop, C_cond / (n : ℝ) < ε / 3 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by positivity))
  have hbad_ev : ∀ᶠ n : ℕ in atTop,
      ((((n * d * d : ℕ) : ℝ) ^ E_tot + |L₀|) *
        (((n : ℝ) + 1) ^ C_bad * Real.exp (-η * (n : ℝ)))) / c_a < ε / 3 :=
    hbad_tend.eventually (gt_mem_nhds (by positivity))
  have hadm_ev : ∀ᶠ n in admissibleFilter d, AdmissibleN d n :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [ha_ev, hadm_ev, hcond_ev.filter_mono inf_le_left,
    hbad_ev.filter_mono inf_le_left] with n ha_n hadm hcond_n hbad_n
  have hn1 : 1 ≤ n := by have := hadm.2.1; omega
  have hS : Even (d * n) := hadm.2.2
  have ha_pos : 0 < (cmFirstMoment d n bk (s : ℂ)).re := lt_of_lt_of_le hc_a ha_n
  let P_all : Finset (RegPairing d n) := SimpleGraph.pairingFinset (RegHalfEdge d n)
  let sqDist : (Fin m → ℕ) × (Fin m → Fin m → ℕ) → ℝ := fun p ↦
    (∑ a : Fin m, (profileVertexDensity n m p.1 a - π₀ a) ^ 2) +
      ∑ a : Fin m, ∑ b : Fin m, (profileEdgeDensity n d m p.2 a b - P₀ a b) ^ 2
  let Good := (feasibleProfilesFinset n d m).filter (fun p ↦ sqDist p < δ ^ 2)
  let Bad := (feasibleProfilesFinset n d m).filter (fun p ↦ ¬ sqDist p < δ ^ 2)
  let condExp : (Fin n → Fin m) → (Fin m → Fin m → ℕ) → ℝ := fun σ E ↦
    ∫ g, (shortCycleFallProd d n L j g : ℝ) ∂(ProbabilityTheory.cond (cmMeasure d n)
      {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E})
  let σSet (vCount : Fin m → ℕ) : Finset (Fin n → Fin m) :=
    Finset.univ.filter fun σ : Fin n → Fin m ↦ vertexSpinCount σ = vCount
  let profileNum (p : (Fin m → ℕ) × (Fin m → Fin m → ℕ)) : ℝ :=
    (profileComplexWeight bk (s : ℂ) p.1 p.2).re *
      ((#P_all : ℝ)⁻¹ * ∑ σ ∈ σSet p.1, (#(compatiblePairings d σ p.2) : ℝ) * condExp σ p.2)
  let profileW (p : (Fin m → ℕ) × (Fin m → Fin m → ℕ)) : ℝ :=
    (expectedProfileContrib d n m bk (s : ℂ) p.1 p.2).re
  have hW_nn : ∀ p ∈ feasibleProfilesFinset n d m, 0 ≤ profileW p := fun p hp ↦
    (prop_profile_moments_part1 (by omega) hn1 hS hP_eq hP_nn hπ_pos hrow
      (mem_feasibleProfilesFinset.mp hp)).2.1
  have hsum_W : ∑ p ∈ feasibleProfilesFinset n d m, profileW p =
      (cmFirstMoment d n bk (s : ℂ)).re := by
    rw [cmFirstMoment_eq_sum_feasibleProfiles, Complex.re_sum]
  have hnum_sub :
      (∫ g, (normPartitionFnPairing bk g (s : ℂ)).re *
        (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n) -
      (cmFirstMoment d n bk (s : ℂ)).re * L₀ =
      (∑ p ∈ Good, (profileNum p - profileW p * L₀)) +
      (∑ p ∈ Bad, (profileNum p - profileW p * L₀)) := by
    rw [integral_weighted_shortCycleFallProd_eq_sum_profiles, ← hsum_W, Finset.sum_mul,
      ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not (feasibleProfilesFinset n d m)
        (fun p ↦ sqDist p < δ ^ 2)]
  -- Bound on `Good` profiles.
  have hGood_bd : |∑ p ∈ Good, (profileNum p - profileW p * L₀)| ≤
      (2 * ε / 3) * (cmFirstMoment d n bk (s : ℂ)).re := by
    have hpt : ∀ p ∈ Good, |profileNum p - profileW p * L₀| ≤ (2 * ε / 3) * profileW p := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpF, hpD⟩
      have hfeas := mem_feasibleProfilesFinset.mp hpF
      have hw_rn := profileComplexWeight_real_nonneg hP_eq hP_nn hπ_pos hrow p.1 p.2
      have hcoord₁ : ∀ a : Fin m, |profileVertexDensity n m p.1 a - π₀ a| < δ := fun a ↦ by
        have hle : (profileVertexDensity n m p.1 a - π₀ a) ^ 2 ≤ sqDist p :=
          (Finset.single_le_sum (f := fun x : Fin m ↦ (profileVertexDensity n m p.1 x - π₀ x) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)).trans
            (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hlt : (profileVertexDensity n m p.1 a - π₀ a) ^ 2 < δ ^ 2 := lt_of_le_of_lt hle hpD
        rwa [sq_lt_sq, abs_of_pos hδ_pos] at hlt
      have hcoord₂ : ∀ a b : Fin m, |profileEdgeDensity n d m p.2 a b - P₀ a b| < δ :=
        fun a b ↦ by
          have hle1 : (profileEdgeDensity n d m p.2 a b - P₀ a b) ^ 2 ≤
              ∑ y : Fin m, (profileEdgeDensity n d m p.2 a y - P₀ a y) ^ 2 :=
            Finset.single_le_sum
              (f := fun y : Fin m ↦ (profileEdgeDensity n d m p.2 a y - P₀ a y) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
          have hle2 : ∑ y : Fin m, (profileEdgeDensity n d m p.2 a y - P₀ a y) ^ 2 ≤
              ∑ x : Fin m, ∑ y : Fin m, (profileEdgeDensity n d m p.2 x y - P₀ x y) ^ 2 :=
            Finset.single_le_sum
              (f := fun x : Fin m ↦ ∑ y : Fin m, (profileEdgeDensity n d m p.2 x y - P₀ x y) ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
          have hle : (profileEdgeDensity n d m p.2 a b - P₀ a b) ^ 2 ≤ sqDist p :=
            (hle1.trans hle2).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
              sq_nonneg _))
          have hlt : (profileEdgeDensity n d m p.2 a b - P₀ a b) ^ 2 < δ ^ 2 :=
            lt_of_le_of_lt hle hpD
          rwa [sq_lt_sq, abs_of_pos hδ_pos] at hlt
      have hdist_lt : dist (profileVertexDensity n m p.1, profileEdgeDensity n d m p.2) (π₀, P₀) <
          δ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨(dist_pi_lt_iff hδ_pos).mpr fun a ↦ by simpa [Real.dist_eq] using hcoord₁ a,
          (dist_pi_lt_iff hδ_pos).mpr fun a ↦
            (dist_pi_lt_iff hδ_pos).mpr fun b ↦ by simpa [Real.dist_eq] using hcoord₂ a b⟩
      have hρ_lb : ∀ a : Fin m, c₀ ≤ profileVertexDensity n m p.1 a := fun a ↦ by
        have hmin : π_min ≤ π₀ a := Finset.inf'_le π₀ (Finset.mem_univ a)
        have hδc : δ ≤ c₀ := min_le_left _ _
        have h1 := (abs_lt.mp (hcoord₁ a)).1
        dsimp only [c₀] at hδc ⊢; linarith
      have htarget_diff : |targetFn (profileVertexDensity n m p.1, profileEdgeDensity n d m p.2) -
          L₀| < ε / 3 := by
        simpa [Real.dist_eq, L₀] using hcont_ball (lt_of_lt_of_le hdist_lt (min_le_right _ _))
      rw [show profileW p = (profileComplexWeight bk (s : ℂ) p.1 p.2).re *
            ((#P_all : ℝ)⁻¹ * ∑ σ ∈ σSet p.1, (#(compatiblePairings d σ p.2) : ℝ)) from
          expectedProfileContrib_re_eq_profile_sum bk s p]
      dsimp only [profileNum]
      rw [mul_assoc (profileComplexWeight bk (s : ℂ) p.1 p.2).re, mul_assoc (#P_all : ℝ)⁻¹,
        ← mul_sub, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg hw_rn.2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (#P_all : ℝ)⁻¹)]
      have hσ_bd : |∑ σ ∈ σSet p.1, ((#(compatiblePairings d σ p.2) : ℝ) * condExp σ p.2 -
            (#(compatiblePairings d σ p.2) : ℝ) * L₀)| ≤
          (2 * ε / 3) * ∑ σ ∈ σSet p.1, (#(compatiblePairings d σ p.2) : ℝ) := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ hσ ↦ ?_)
        have hv : vertexSpinCount σ = p.1 := (Finset.mem_filter.mp hσ).2
        have hcond_σ := hC_cond n σ p.2 hn1 (hv.symm ▸ hfeas) (fun a ↦ by
          simpa [hv, profileVertexDensity] using hρ_lb a)
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm (2 * ε / 3)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have htri := abs_sub_le (condExp σ p.2)
          (targetFn (profileVertexDensity n m p.1, profileEdgeDensity n d m p.2)) L₀
        simp only [targetFn, condExp, ← hv] at htri htarget_diff; linarith
      calc (profileComplexWeight bk (s : ℂ) p.1 p.2).re * ((#P_all : ℝ)⁻¹ * |∑ σ ∈ σSet p.1, _|)
          ≤ (profileComplexWeight bk (s : ℂ) p.1 p.2).re * ((#P_all : ℝ)⁻¹ *
              ((2 * ε / 3) * ∑ σ ∈ σSet p.1, (#(compatiblePairings d σ p.2) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ_bd (by positivity)) hw_rn.2
        _ = (2 * ε / 3) * ((profileComplexWeight bk (s : ℂ) p.1 p.2).re *
              ((#P_all : ℝ)⁻¹ * ∑ σ ∈ σSet p.1, (#(compatiblePairings d σ p.2) : ℝ))) := by ring
    calc |∑ p ∈ Good, (profileNum p - profileW p * L₀)|
        ≤ ∑ p ∈ Good, |profileNum p - profileW p * L₀| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Good, (2 * ε / 3) * profileW p := Finset.sum_le_sum hpt
      _ = (2 * ε / 3) * ∑ p ∈ Good, profileW p := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * ε / 3) * ∑ p ∈ feasibleProfilesFinset n d m, profileW p :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦
              hW_nn p hp) (by positivity)
      _ = (2 * ε / 3) * (cmFirstMoment d n bk (s : ℂ)).re := by rw [hsum_W]
  -- Bound on `Bad` profiles using Proposition 5.3 + polynomial cycle bound.
  have hBad_bd : |∑ p ∈ Bad, (profileNum p - profileW p * L₀)| ≤
      (((n * d * d : ℕ) : ℝ) ^ E_tot + |L₀|) *
        (((n : ℝ) + 1) ^ C_bad * Real.exp (-η * (n : ℝ))) := by
    have hpt_bad : ∀ p ∈ Bad, |profileNum p - profileW p * L₀| ≤
        (((n * d * d : ℕ) : ℝ) ^ E_tot + |L₀|) * profileW p := by
      intro p _
      have hw_rn := profileComplexWeight_real_nonneg hP_eq hP_nn hπ_pos hrow p.1 p.2
      rw [show profileW p = (profileComplexWeight bk (s : ℂ) p.1 p.2).re *
            ((#P_all : ℝ)⁻¹ * ∑ σ ∈ σSet p.1, (#(compatiblePairings d σ p.2) : ℝ)) from
          expectedProfileContrib_re_eq_profile_sum bk s p]
      dsimp only [profileNum]
      have hσ_int : ∀ σ : Fin n → Fin m,
          0 ≤ condExp σ p.2 ∧ condExp σ p.2 ≤ ((n * d * d : ℕ) : ℝ) ^ E_tot := fun σ ↦ by
        dsimp only [condExp]
        rw [cond_configPairingMeasure_profile_eq_uniformOn, Finset.integral_uniformOn_finset,
          smul_eq_mul]
        refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _), ?_⟩
        by_cases h0 : #(compatiblePairings d σ p.2) = 0
        · rw [Finset.card_eq_zero.mp h0, Finset.card_empty, Nat.cast_zero, _root_.inv_zero,
            Finset.sum_empty, mul_zero]
          positivity
        · have hle : ∑ g ∈ compatiblePairings d σ p.2, (shortCycleFallProd d n L j g : ℝ) ≤
              (#(compatiblePairings d σ p.2) : ℝ) * ((n * d * d : ℕ) : ℝ) ^ E_tot := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun g hg ↦ by
              exact_mod_cast shortCycleFallProd_le_pow j
                (SimpleGraph.mem_pairingFinset.mp (Finset.mem_filter.mp hg).1)
          exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
            (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr h0) _)
      let numP : ℝ := (profileComplexWeight bk (s : ℂ) p.1 p.2).re *
        ((#P_all : ℝ)⁻¹ * ∑ σ ∈ σSet p.1, (#(compatiblePairings d σ p.2) : ℝ) * condExp σ p.2)
      let denP : ℝ := (profileComplexWeight bk (s : ℂ) p.1 p.2).re *
        ((#P_all : ℝ)⁻¹ * ∑ σ ∈ σSet p.1, (#(compatiblePairings d σ p.2) : ℝ))
      have hden_nn : 0 ≤ denP :=
        mul_nonneg hw_rn.2 (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          Nat.cast_nonneg _))
      have hnum_nn : 0 ≤ numP :=
        mul_nonneg hw_rn.2 (mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hσ_int σ).1))
      have hnum_le : numP ≤ ((n * d * d : ℕ) : ℝ) ^ E_tot * denP := by
        dsimp only [numP, denP]
        rw [mul_left_comm (((n * d * d : ℕ) : ℝ) ^ E_tot),
          mul_left_comm (((n * d * d : ℕ) : ℝ) ^ E_tot)]
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) #P_all))) hw_rn.2
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [mul_comm (((n * d * d : ℕ) : ℝ) ^ E_tot)]
        exact mul_le_mul_of_nonneg_left (hσ_int σ).2 (Nat.cast_nonneg _)
      calc |numP - denP * L₀|
          ≤ |numP| + |denP * L₀| := abs_sub _ _
        _ ≤ ((n * d * d : ℕ) : ℝ) ^ E_tot * denP + |L₀| * denP := by
              rw [abs_of_nonneg hnum_nn, abs_mul, abs_of_nonneg hden_nn, mul_comm denP |L₀|]
              exact add_le_add hnum_le le_rfl
        _ = (((n * d * d : ℕ) : ℝ) ^ E_tot + |L₀|) * denP := by ring
    have hBad_W_sum : ∑ p ∈ Bad, profileW p ≤ ((n : ℝ) + 1) ^ C_bad * Real.exp (-η * (n : ℝ)) := by
      have hterm_W : ∀ p ∈ Bad,
          profileW p ≤ Real.exp (-η * (n : ℝ) + C₁ * Real.log ((n : ℝ) + 1)) := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpF, hpNot⟩
        have hsq_ge : δ ^ 2 ≤ sqDist p := not_lt.mp hpNot
        have hfeas := mem_feasibleProfilesFinset.mp hpF
        have h1 := prop_profile_moments_part1 (by omega) hn1 hS hP_eq hP_nn hπ_pos hrow hfeas
        by_cases hbot : profileBetheRateEReal d π₀ P₀
            (profileVertexDensity n m p.1) (profileEdgeDensity n d m p.2) = ⊥
        · rw [show profileW p = 0 by simp [profileW, h1.2.2.1 hbot]]; exact (Real.exp_pos _).le
        · have hsupp : ∀ a b : Fin m, P₀ a b = 0 → profileEdgeDensity n d m p.2 a b = 0 := by
            by_contra hnot; exact hbot (by rw [profileBetheRateEReal, ite_eq_right hnot])
          have hmarg := isEdgeMarginal_of_isFeasibleProfile (by omega) hn1 hfeas
          have hrate := profileBetheRate_le_neg_eighth_sq hd hπ_pos hπ_sum hP_nn hrow hmarg hsupp
            (hquad _ hmarg.1 hmarg.2.1)
          exact (h1.2.2.2 hbot).trans (Real.exp_le_exp.mpr (by
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            dsimp only [η, sqDist] at hsq_ge ⊢; nlinarith))
      have hlog_n1 : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        half_le_log_two_local.trans (Real.log_le_log (by norm_num) (by
          have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1; linarith))
      have hd_pow : (d : ℝ) ^ (m * m) ≤ Real.exp (2 * ((m * m : ℕ) : ℝ) * Real.log (d : ℝ) *
          Real.log ((n : ℝ) + 1)) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hprod_nn : 0 ≤ ((m * m : ℕ) : ℝ) * Real.log (d : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
        rw [← Real.exp_log (pow_pos hd_pos (m * m)), Real.log_pow]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hcard_le : (#Bad : ℝ) ≤ (d : ℝ) ^ (m * m) * ((n : ℝ) + 1) ^ (m + m * m) :=
        (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
          (card_feasibleProfilesFinset_le n d m (by omega))
      calc ∑ p ∈ Bad, profileW p
          ≤ (#Bad : ℝ) * Real.exp (-η * (n : ℝ) + C₁ * Real.log ((n : ℝ) + 1)) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm_W
        _ ≤ ((d : ℝ) ^ (m * m) * ((n : ℝ) + 1) ^ (m + m * m)) *
              Real.exp (-η * (n : ℝ) + C₁ * Real.log ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
        _ ≤ (Real.exp (2 * ((m * m : ℕ) : ℝ) * Real.log (d : ℝ) * Real.log ((n : ℝ) + 1)) *
              Real.exp (((m + m * m : ℕ) : ℝ) * Real.log ((n : ℝ) + 1))) *
              Real.exp (-η * (n : ℝ) + C₁ * Real.log ((n : ℝ) + 1)) := by
              rw [show ((n : ℝ) + 1) ^ (m + m * m) =
                Real.exp (((m + m * m : ℕ) : ℝ) * Real.log ((n : ℝ) + 1)) by
                  rw [← Real.exp_log (pow_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) _),
                    Real.log_pow]]; gcongr
        _ = ((n : ℝ) + 1) ^ C_bad * Real.exp (-η * (n : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos (by positivity),
                ← Real.exp_add]
              congr 1; dsimp only [C_bad]; ring
    calc |∑ p ∈ Bad, (profileNum p - profileW p * L₀)|
        ≤ ∑ p ∈ Bad, |profileNum p - profileW p * L₀| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Bad, (((n * d * d : ℕ) : ℝ) ^ E_tot + |L₀|) * profileW p :=
            Finset.sum_le_sum hpt_bad
      _ = (((n * d * d : ℕ) : ℝ) ^ E_tot + |L₀|) * ∑ p ∈ Bad, profileW p :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (((n * d * d : ℕ) : ℝ) ^ E_tot + |L₀|) *
            (((n : ℝ) + 1) ^ C_bad * Real.exp (-η * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hBad_W_sum (by positivity)
  rw [Real.dist_eq,
    show (∫ g, (normPartitionFnPairing bk g (s : ℂ)).re *
        (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n) /
        (cmFirstMoment d n bk (s : ℂ)).re - L₀ =
      ((∫ g, (normPartitionFnPairing bk g (s : ℂ)).re *
          (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n) -
        (cmFirstMoment d n bk (s : ℂ)).re * L₀) / (cmFirstMoment d n bk (s : ℂ)).re by
      field_simp [ha_pos.ne'],
    abs_div, abs_of_pos ha_pos, hnum_sub]
  have h1 : |∑ p ∈ Good, (profileNum p - profileW p * L₀)| /
      (cmFirstMoment d n bk (s : ℂ)).re ≤ 2 * ε / 3 := by
    rw [div_le_iff₀ ha_pos]; exact hGood_bd
  have h2 : |∑ p ∈ Bad, (profileNum p - profileW p * L₀)| /
      (cmFirstMoment d n bk (s : ℂ)).re < ε / 3 :=
    (div_le_div₀ (by positivity) hBad_bd hc_a ha_n).trans_lt hbad_n
  have htri := div_le_div_of_nonneg_right
    (abs_add_le (∑ p ∈ Good, (profileNum p - profileW p * L₀))
      (∑ p ∈ Bad, (profileNum p - profileW p * L₀))) ha_pos.le
  rw [add_div] at htri; linarith

/-- **Weighted Short-Cycle Factorial-Moment Ratios (Lemma 5.5(3), `eq:common-cycle-moments`)**:
for `d ≥ 3`, real nonnegative symmetric `P(s) = P₀` with positive marginal `π₀`, nonpositive
nonconstant eigenvalues of `K_s`, and an eventual positive lower bound on `Re a_n(s)`,
`𝔼[Re(𝒵_G(s)) C_{L,n}] / Re(a_n(s)) → ∏_{ℓ=1}^L (λ_ℓ (1 + Re δ_ℓ(s)))^{j_ℓ}`. -/
theorem weighted_short_cycle_factorial_moments {d m L : ℕ} (hd : 3 ≤ d)
    {bk : BetheKernel (Fin m)} {s : ℝ} {π₀ : Fin m → ℝ} {P₀ : Matrix (Fin m) (Fin m) ℝ}
    (hP_eq : ∀ a b : Fin m, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hP_nn : ∀ a b : Fin m, 0 ≤ P₀ a b) (hπ_pos : ∀ a : Fin m, 0 < π₀ a)
    (hπ_sum : ∑ a : Fin m, π₀ a = 1) (hP_symm : P₀.IsSymm)
    (hrow : ∀ a : Fin m, ∑ b : Fin m, P₀ a b = π₀ a)
    (hnonpos : ∀ κ : ℝ, IsNonconstantEigenvalue bk (s : ℂ) (κ : ℂ) → κ ≤ 0)
    (ha_lb : ∃ c_a > (0 : ℝ), ∀ᶠ n in admissibleFilter d,
      c_a ≤ (cmFirstMoment d n bk (s : ℂ)).re)
    (j : Fin L → ℕ) :
    Tendsto (fun n ↦
      (∫ g, (normPartitionFnPairing bk g (s : ℂ)).re *
        (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n) /
      (cmFirstMoment d n bk (s : ℂ)).re)
      (admissibleFilter d)
      (𝓝 (∏ ℓ : Fin L,
        (cyclePoissonMean d (ℓ.1 + 1) *
          (1 + (cycleFactorDelta bk (ℓ.1 + 1) (s : ℂ)).re)) ^ (j ℓ))) :=
  weighted_short_cycle_factorial_moments_of_quad hd hP_eq hP_nn hπ_pos hπ_sum hrow
    (fun _ _ hρ1 ↦ quadForm_M_le_one_of_nonpos_eigenvalues hP_eq hπ_pos hπ_sum hP_symm hrow
      hnonpos hρ1)
    ha_lb j

/-- Reindex a `BetheKernel Ω` along an equivalence `e : Ω' ≃ Ω`. -/
@[expose] noncomputable def BetheKernel.reindex {Ω Ω' : Type*} (bk : BetheKernel Ω) (e : Ω' ≃ Ω) :
    BetheKernel Ω' where
  P z a b := bk.P z (e a) (e b)
  P_symm z a b := bk.P_symm z (e a) (e b)
  φ := bk.φ

theorem BetheKernel.reindex_π {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (bk : BetheKernel Ω) (e : Ω' ≃ Ω) (z : ℂ) (a : Ω') :
    (bk.reindex e).π z a = bk.π z (e a) :=
  Fintype.sum_equiv e _ _ fun _ ↦ rfl

theorem BetheKernel.reindex_normPartitionFnPairing {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (bk : BetheKernel Ω) (e : Ω' ≃ Ω) {d n : ℕ} (g : RegPairing d n) (z : ℂ) :
    normPartitionFnPairing (bk.reindex e) g z = normPartitionFnPairing bk g z := by
  let eFun : (Fin n → Ω') ≃ (Fin n → Ω) := Equiv.arrowCongr (Equiv.refl (Fin n)) e
  refine Fintype.sum_equiv eFun _ _ fun σ ↦ ?_
  unfold normConfigWeightPairing
  congr 1
  · exact Finset.prod_congr rfl fun v _ ↦ bk.reindex_π e z (σ v)
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    induction p using Sym2.ind with
    | _ x y =>
      simp only [Sym2.lift_mk, BetheKernel.M, bk.reindex_π]; rfl

theorem BetheKernel.reindex_cmFirstMoment {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (bk : BetheKernel Ω) (e : Ω' ≃ Ω) (d n : ℕ) (z : ℂ) :
    cmFirstMoment d n (bk.reindex e) z = cmFirstMoment d n bk z := by
  unfold cmFirstMoment
  refine integral_congr_ae (ae_of_all _ fun g ↦ bk.reindex_normPartitionFnPairing e g z)

theorem BetheKernel.reindex_cycleFactorDelta {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    [DecidableEq Ω] [DecidableEq Ω'] (bk : BetheKernel Ω) (e : Ω' ≃ Ω) (ℓ : ℕ) (z : ℂ) :
    cycleFactorDelta (bk.reindex e) ℓ z = cycleFactorDelta bk ℓ z := by
  unfold cycleFactorDelta; congr 1
  have hK : (bk.reindex e).KMat z = (bk.KMat z).submatrix e e := by
    ext a b
    simp only [BetheKernel.KMat, BetheKernel.K, Matrix.of_apply, Matrix.submatrix_apply,
      bk.reindex_π]; rfl
  have hpow : ∀ k : ℕ, ((bk.KMat z).submatrix e e) ^ k = ((bk.KMat z) ^ k).submatrix e e :=
    fun k ↦ by
      induction k with
      | zero => ext a b; simp [Matrix.one_apply, e.injective.eq_iff]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]; ext a b
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hK, hpow ℓ, Matrix.trace, Matrix.trace]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- **General finite-alphabet (`Ω`) version of Lemma 5.5(3) (`eq:common-cycle-moments`)**:
lifts `weighted_short_cycle_factorial_moments` from `Fin m` to any `[Fintype Ω] [DecidableEq Ω]`
(e.g., `Ω = Bool` for the hardcore model). -/
theorem weighted_short_cycle_factorial_moments_equiv {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {d L : ℕ} (hd : 3 ≤ d) {bk : BetheKernel Ω} {s : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hP_nn : ∀ a b : Ω, 0 ≤ P₀ a b) (hπ_pos : ∀ a : Ω, 0 < π₀ a)
    (hπ_sum : ∑ a : Ω, π₀ a = 1) (hP_symm : P₀.IsSymm)
    (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hnonpos : ∀ κ : ℝ, IsNonconstantEigenvalue bk (s : ℂ) (κ : ℂ) → κ ≤ 0)
    (ha_lb : ∃ c_a > (0 : ℝ), ∀ᶠ n in admissibleFilter d,
      c_a ≤ (cmFirstMoment d n bk (s : ℂ)).re)
    (j : Fin L → ℕ) :
    Tendsto (fun n ↦
      (∫ g, (normPartitionFnPairing bk g (s : ℂ)).re *
        (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n) /
      (cmFirstMoment d n bk (s : ℂ)).re)
      (admissibleFilter d)
      (𝓝 (∏ ℓ : Fin L,
        (cyclePoissonMean d (ℓ.1 + 1) *
          (1 + (cycleFactorDelta bk (ℓ.1 + 1) (s : ℂ)).re)) ^ (j ℓ))) := by
  let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  have hmain := weighted_short_cycle_factorial_moments (bk := bk.reindex e) hd
    (π₀ := fun a ↦ π₀ (e a)) (P₀ := P₀.submatrix e e)
    (fun a b ↦ hP_eq (e a) (e b)) (fun a b ↦ hP_nn (e a) (e b)) (fun a ↦ hπ_pos (e a))
    (by rw [Fintype.sum_equiv e _ _ fun _ ↦ rfl]; exact hπ_sum)
    (by ext a b; exact hP_symm.apply (e a) (e b))
    (fun a ↦ by
      simp only [Matrix.submatrix_apply]
      rw [Fintype.sum_equiv e _ _ fun _ ↦ rfl]; exact hrow (e a))
    (fun κ ⟨v, hv0, hvorth, hveig⟩ ↦ hnonpos κ ⟨fun x ↦ v (e.symm x),
      fun h0 ↦ hv0 (funext fun a ↦ by simpa using congrFun h0 (e a)),
      by
        have h1 : ∑ x : Ω, bk.π (s : ℂ) x * v (e.symm x) =
            ∑ a : Fin (Fintype.card Ω), (bk.reindex e).π (s : ℂ) a * v a :=
          (Fintype.sum_equiv e _ _ fun a ↦ by simp [bk.reindex_π]).symm
        rw [h1]; exact hvorth,
      fun x ↦ by
        have h1 := hveig (e.symm x)
        have hsum : ∑ y : Ω, bk.K (s : ℂ) x y * v (e.symm y) =
            ∑ b : Fin (Fintype.card Ω), (bk.reindex e).K (s : ℂ) (e.symm x) b * v b :=
          (Fintype.sum_equiv e _ _ fun b ↦ by
            rw [BetheKernel.K, BetheKernel.K, bk.reindex_π]
            simp only [BetheKernel.reindex, Equiv.apply_symm_apply, Equiv.symm_apply_apply]).symm
        rw [hsum]; exact h1⟩)
    (by simpa only [bk.reindex_cmFirstMoment e] using ha_lb) j
  simpa only [bk.reindex_normPartitionFnPairing e, bk.reindex_cmFirstMoment e,
    bk.reindex_cycleFactorDelta e] using hmain

/-- Complex-valued wrapper of `weighted_short_cycle_factorial_moments_equiv`. -/
theorem weighted_short_cycle_factorial_moments_complex {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {d L : ℕ} (hd : 3 ≤ d) {bk : BetheKernel Ω} {s : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hP_nn : ∀ a b : Ω, 0 ≤ P₀ a b) (hπ_pos : ∀ a : Ω, 0 < π₀ a)
    (hπ_sum : ∑ a : Ω, π₀ a = 1) (hP_symm : P₀.IsSymm)
    (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hnonpos : ∀ κ : ℝ, IsNonconstantEigenvalue bk (s : ℂ) (κ : ℂ) → κ ≤ 0)
    (ha_lb : ∃ c_a > (0 : ℝ), ∀ᶠ n in admissibleFilter d,
      c_a ≤ (cmFirstMoment d n bk (s : ℂ)).re)
    (j : Fin L → ℕ) :
    Tendsto (fun n ↦
      (∫ g, normPartitionFnPairing bk g (s : ℂ) *
        (shortCycleFallProd d n L j g : ℂ) ∂cmMeasure d n) /
      cmFirstMoment d n bk (s : ℂ))
      (admissibleFilter d)
      (𝓝 (∏ ℓ : Fin L,
        ((cyclePoissonMean d (ℓ.1 + 1) : ℂ) *
          (1 + cycleFactorDelta bk (ℓ.1 + 1) (s : ℂ))) ^ (j ℓ))) := by
  have hreal := weighted_short_cycle_factorial_moments_equiv hd hP_eq hP_nn hπ_pos hπ_sum
    hP_symm hrow hnonpos ha_lb j
  have hP_rn : ∀ a b : Ω, (bk.P (s : ℂ) a b).im = 0 ∧ 0 ≤ (bk.P (s : ℂ) a b).re := fun a b ↦ by
    rw [hP_eq a b, Complex.ofReal_im, Complex.ofReal_re]; exact ⟨rfl, hP_nn a b⟩
  have hπ_re : ∀ a : Ω, 0 < (bk.π (s : ℂ) a).re := fun a ↦ by
    have hπC : bk.π (s : ℂ) a = (π₀ a : ℂ) := by
      simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
    rw [hπC, Complex.ofReal_re]; exact hπ_pos a
  have hZ_real : ∀ n (g : RegPairing d n),
      normPartitionFnPairing bk g (s : ℂ) = ((normPartitionFnPairing bk g (s : ℂ)).re : ℂ) :=
    fun n g ↦ Complex.ext rfl (by
      rw [Complex.ofReal_im, (normPartitionFnPairing_real_nonneg_of_P_nonneg bk g hP_rn hπ_re).1])
  have hA_real : ∀ n, cmFirstMoment d n bk (s : ℂ) = ((cmFirstMoment d n bk (s : ℂ)).re : ℂ) :=
    fun n ↦ by
      unfold cmFirstMoment
      rw [integral_congr_ae (ae_of_all _ fun g ↦ hZ_real n g), integral_cmMeasure_ofReal,
        Complex.ofReal_re]
  have hδ_real : ∀ ℓ : Fin L,
      cycleFactorDelta bk (ℓ.1 + 1) (s : ℂ) =
        ((cycleFactorDelta bk (ℓ.1 + 1) (s : ℂ)).re : ℂ) := fun ℓ ↦ by
    rw [cycleFactorDelta_real_eq_sum_eig_pow hP_eq hπ_pos hπ_sum hP_symm hrow (Nat.succ_pos ℓ.1),
      Complex.ofReal_re]
  have hlim_eq : (((∏ ℓ : Fin L, (cyclePoissonMean d (ℓ.1 + 1) *
        (1 + (cycleFactorDelta bk (ℓ.1 + 1) (s : ℂ)).re)) ^ (j ℓ) : ℝ)) : ℂ) =
      ∏ ℓ : Fin L, ((cyclePoissonMean d (ℓ.1 + 1) : ℂ) *
        (1 + cycleFactorDelta bk (ℓ.1 + 1) (s : ℂ))) ^ (j ℓ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      ← hδ_real ℓ]
  rw [← hlim_eq]
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_div, ← hA_real n]; congr 1
  rw [← integral_cmMeasure_ofReal]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only; rw [Complex.ofReal_mul, ← hZ_real n g, Complex.ofReal_natCast]

end WeightedCycleMoments

/-! ### 3. Truncation Transfer Helpers (`(B2)` for `Y_n = 𝒵_G · 1_{E_n}`) -/

section TruncationTransfer

private lemma tendsto_poly_mul_exp_neg_admissible {d : ℕ} (C γ : ℝ) (hγ : 0 < γ) (T : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n * d * d : ℕ) : ℝ) ^ T * (C * Real.exp (-γ * (n : ℝ))))
      (admissibleFilter d) (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (T : ℝ) * Real.exp (-γ * (n : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (T : ℝ) * Real.exp (-γ * x)) atTop (𝓝 0) := by
      simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (T : ℝ) γ hγ
    exact h0.comp tendsto_natCast_atTop_atTop
  have hscaled := hbase.const_mul (((d * d : ℕ) : ℝ) ^ T * C)
  rw [mul_zero] at hscaled
  refine (hscaled.mono_left inf_le_left).congr fun n ↦ ?_
  rw [Real.rpow_natCast]; push_cast; ring

open scoped Classical in
/-- **Real Truncation Transfer for `(B2)` (Section 5.3, proof of Theorem 5.1)**:
if `normPartitionFnPairing bk g (s : ℂ)` is real nonnegative and satisfies the weighted short-cycle
joint factorial-moment limit, and the truncation events `E n` satisfy exponential missing-mass decay
`𝔼[Re(𝒵_G(s)) 1_{E_n^c}] / Re(a_n(s)) ≤ C_tail * exp(-γ n)`, then the truncated partition function
`Y_n(g) = truncatedRealZ bk (E n) g s` satisfies the exact same `(B2)` limit (directly matching
`TruncatedRealSSCData.hB2`). -/
theorem truncated_short_cycle_factorial_moments_real {Ω : Type*} [Fintype Ω]
    {d : ℕ} {bk : BetheKernel Ω} {s : ℝ}
    (hZ_real : ∀ n (g : RegPairing d n),
      (normPartitionFnPairing bk g (s : ℂ)).im = 0 ∧
      0 ≤ (normPartitionFnPairing bk g (s : ℂ)).re)
    (ha_pos : ∀ᶠ n in admissibleFilter d, 0 < (cmFirstMoment d n bk (s : ℂ)).re)
    (E : ∀ n, Set (RegPairing d n))
    (htail : ∃ C_tail ≥ (0 : ℝ), ∃ γ > (0 : ℝ), ∀ᶠ n in admissibleFilter d,
      (∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re)
          ∂cmMeasure d n) / (cmFirstMoment d n bk (s : ℂ)).re ≤
        C_tail * Real.exp (-γ * (n : ℝ)))
    {L : ℕ} {j : Fin L → ℕ} {lim : ℝ}
    (hweighted : Tendsto (fun n ↦
      (∫ g, (normPartitionFnPairing bk g (s : ℂ)).re *
        (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n) /
      (cmFirstMoment d n bk (s : ℂ)).re) (admissibleFilter d) (𝓝 lim)) :
    Tendsto (fun n ↦
      (∫ g, truncatedRealZ bk (E n) g s *
        ∏ i : Fin L, ((shortCycleCount d n (i.1 + 1) g).descFactorial (j i) : ℝ)
        ∂cmMeasure d n) /
      (∫ g, truncatedRealZ bk (E n) g s ∂cmMeasure d n))
      (admissibleFilter d) (𝓝 lim) := by
  classical
  obtain ⟨C_tail, _, γ, hγ, htail_ev⟩ := htail
  have hprod_cast : ∀ n (g : RegPairing d n),
      (∏ i : Fin L, ((shortCycleCount d n (i.1 + 1) g).descFactorial (j i) : ℝ)) =
        (shortCycleFallProd d n L j g : ℝ) := fun n g ↦ by simp [shortCycleFallProd]
  have hA_eq : ∀ n, (cmFirstMoment d n bk (s : ℂ)).re =
      ∫ g, (normPartitionFnPairing bk g (s : ℂ)).re ∂cmMeasure d n := fun n ↦ by
    unfold cmFirstMoment
    have hre : ∀ g : RegPairing d n,
        normPartitionFnPairing bk g (s : ℂ) = ((normPartitionFnPairing bk g (s : ℂ)).re : ℂ) :=
      fun g ↦ Complex.ext rfl (by rw [Complex.ofReal_im, (hZ_real n g).1])
    rw [integral_congr_ae (ae_of_all _ hre), integral_cmMeasure_ofReal, Complex.ofReal_re]
  have hratio_one : Tendsto (fun n ↦
      (∫ g, truncatedRealZ bk (E n) g s ∂cmMeasure d n) /
      (cmFirstMoment d n bk (s : ℂ)).re) (admissibleFilter d) (𝓝 1) := by
    have hmiss_zero : Tendsto (fun n ↦
        (∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re)
          ∂cmMeasure d n) / (cmFirstMoment d n bk (s : ℂ)).re) (admissibleFilter d) (𝓝 0) := by
      refine squeeze_zero' ?_ htail_ev ?_
      · filter_upwards [ha_pos] with n hn
        exact div_nonneg (integral_nonneg fun g ↦ by
          split_ifs <;> first | exact le_rfl | exact (hZ_real n g).2) hn.le
      · simpa using tendsto_poly_mul_exp_neg_admissible (d := d) C_tail γ hγ 0
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hmiss_zero
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [ha_pos] with n hn
    have hsplit : (∫ g, truncatedRealZ bk (E n) g s ∂cmMeasure d n) +
        (∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re)
          ∂cmMeasure d n) = (cmFirstMoment d n bk (s : ℂ)).re := by
      rw [← integral_cmMeasure_add, hA_eq n]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      dsimp only; unfold truncatedRealZ; split_ifs <;> ring
    have hne := hn.ne'
    field_simp [hne]; linarith
  have hmiss_cyc_zero : Tendsto (fun n ↦
      (∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re) *
        (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n) /
      (cmFirstMoment d n bk (s : ℂ)).re) (admissibleFilter d) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_poly_mul_exp_neg_admissible (d := d) C_tail γ hγ
      (totalEdges j))
    · filter_upwards [ha_pos] with n hn
      exact div_nonneg (integral_nonneg fun g ↦ mul_nonneg (by
        split_ifs <;> first | exact le_rfl | exact (hZ_real n g).2) (Nat.cast_nonneg _)) hn.le
    · filter_upwards [ha_pos, htail_ev] with n hn htn
      have hint_le :
          ∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re) *
              (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n ≤
          ((n * d * d : ℕ) : ℝ) ^ (totalEdges j) *
            ∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re)
              ∂cmMeasure d n := by
        rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
          Finset.integral_uniformOn_finset, smul_eq_mul, smul_eq_mul,
          mul_left_comm (((n * d * d : ℕ) : ℝ) ^ (totalEdges j))]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun g hg ↦ ?_
        rw [mul_comm (((n * d * d : ℕ) : ℝ) ^ (totalEdges j))]
        refine mul_le_mul_of_nonneg_left (by
          exact_mod_cast shortCycleFallProd_le_pow j (SimpleGraph.mem_pairingFinset.mp hg)) ?_
        split_ifs <;> first | exact le_rfl | exact (hZ_real n g).2
      calc (∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re) *
              (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n) /
            (cmFirstMoment d n bk (s : ℂ)).re
          ≤ (((n * d * d : ℕ) : ℝ) ^ (totalEdges j) *
              ∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re)
                ∂cmMeasure d n) / (cmFirstMoment d n bk (s : ℂ)).re :=
            div_le_div_of_nonneg_right hint_le hn.le
        _ = ((n * d * d : ℕ) : ℝ) ^ (totalEdges j) *
              ((∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re)
                ∂cmMeasure d n) / (cmFirstMoment d n bk (s : ℂ)).re) := mul_div_assoc _ _ _
        _ ≤ ((n * d * d : ℕ) : ℝ) ^ (totalEdges j) * (C_tail * Real.exp (-γ * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left htn (by positivity)
  have hnum_tend : Tendsto (fun n ↦
      (∫ g, truncatedRealZ bk (E n) g s *
        (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n) /
      (cmFirstMoment d n bk (s : ℂ)).re) (admissibleFilter d) (𝓝 lim) := by
    have hsub := hweighted.sub hmiss_cyc_zero
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [← sub_div, ← integral_cmMeasure_sub]; congr 1
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only; unfold truncatedRealZ; split_ifs <;> ring
  have hdiv := hnum_tend.div hratio_one one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [ha_pos] with n hn
  simp_rw [hprod_cast]
  change ((∫ g, truncatedRealZ bk (E n) g s * (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n) /
      (cmFirstMoment d n bk (s : ℂ)).re) /
    ((∫ g, truncatedRealZ bk (E n) g s ∂cmMeasure d n) / (cmFirstMoment d n bk (s : ℂ)).re) = _
  rw [div_div_div_cancel_right₀ hn.ne']

open scoped Classical in
/-- **Complex Truncation Transfer for `(B2)` (Section 5.3, proof of Theorem 5.1)**:
complex-valued form of `truncated_short_cycle_factorial_moments_real`, matching
`TruncatedRSSCData.hB2` verbatim. -/
theorem truncated_short_cycle_factorial_moments_complex {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {d : ℕ} {bk : BetheKernel Ω} {s : ℝ}
    (hZ_real : ∀ n (g : RegPairing d n),
      (normPartitionFnPairing bk g (s : ℂ)).im = 0 ∧
      0 ≤ (normPartitionFnPairing bk g (s : ℂ)).re)
    (ha_pos : ∀ᶠ n in admissibleFilter d, 0 < (cmFirstMoment d n bk (s : ℂ)).re)
    (E : ∀ n, Set (RegPairing d n))
    (htail : ∃ C_tail ≥ (0 : ℝ), ∃ γ > (0 : ℝ), ∀ᶠ n in admissibleFilter d,
      (∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re)
          ∂cmMeasure d n) / (cmFirstMoment d n bk (s : ℂ)).re ≤
        C_tail * Real.exp (-γ * (n : ℝ)))
    {L : ℕ} {j : Fin L → ℕ}
    (hδ_im : ∀ i : Fin L, (cycleFactorDelta bk (i.1 + 1) (s : ℂ)).im = 0)
    (hweighted : Tendsto (fun n ↦
      (∫ g, (normPartitionFnPairing bk g (s : ℂ)).re *
        (shortCycleFallProd d n L j g : ℝ) ∂cmMeasure d n) /
      (cmFirstMoment d n bk (s : ℂ)).re) (admissibleFilter d)
      (𝓝 (∏ i : Fin L,
        (cyclePoissonMean d (i.1 + 1) *
          (1 + (cycleFactorDelta bk (i.1 + 1) (s : ℂ)).re)) ^ (j i)))) :
    Tendsto (fun n ↦
      (∫ g, truncatedNormZ bk (E n) g (s : ℂ) *
        (∏ i : Fin L, ((shortCycleCount d n (i.1 + 1) g).descFactorial (j i) : ℝ) : ℂ)
        ∂cmMeasure d n) / truncatedFirstMoment bk (E n) (s : ℂ))
      (admissibleFilter d)
      (𝓝 (∏ i : Fin L,
        ((cyclePoissonMean d (i.1 + 1) : ℂ) *
          (1 + cycleFactorDelta bk (i.1 + 1) (s : ℂ))) ^ (j i))) := by
  have hreal := truncated_short_cycle_factorial_moments_real hZ_real ha_pos E htail hweighted
  have hY_cast : ∀ n (g : RegPairing d n),
      truncatedNormZ bk (E n) g (s : ℂ) = ((truncatedRealZ bk (E n) g s : ℝ) : ℂ) := fun n g ↦ by
    unfold truncatedNormZ truncatedRealZ
    split_ifs
    · exact Complex.ext rfl (by rw [Complex.ofReal_im, (hZ_real n g).1])
    · simp
  have hA_cast : ∀ n, truncatedFirstMoment bk (E n) (s : ℂ) =
      ((∫ g, truncatedRealZ bk (E n) g s ∂cmMeasure d n : ℝ) : ℂ) := fun n ↦ by
    unfold truncatedFirstMoment
    rw [integral_congr_ae (ae_of_all _ fun g ↦ hY_cast n g), integral_cmMeasure_ofReal]
  have hlim_eq : (((∏ i : Fin L, (cyclePoissonMean d (i.1 + 1) *
        (1 + (cycleFactorDelta bk (i.1 + 1) (s : ℂ)).re)) ^ (j i) : ℝ)) : ℂ) =
      ∏ i : Fin L, ((cyclePoissonMean d (i.1 + 1) : ℂ) *
        (1 + cycleFactorDelta bk (i.1 + 1) (s : ℂ))) ^ (j i) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
    congr 2
    exact Complex.ext (by simp) (by simp [hδ_im i])
  rw [← hlim_eq]
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_div, ← hA_cast n]; congr 1
  rw [← integral_cmMeasure_ofReal]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only; rw [Complex.ofReal_mul, ← hY_cast n g, Complex.ofReal_prod]

end TruncationTransfer

end Papers.arxiv_2610_40510
