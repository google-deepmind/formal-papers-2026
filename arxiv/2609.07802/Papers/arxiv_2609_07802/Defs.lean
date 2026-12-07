/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre

/-!
# Definitions for arXiv:2609.07802

Core objects of L. D. Abreu and P. Patil, *Non-asymptotic bounds for the average singular value
of a complex Gaussian matrix* (arXiv:2609.07802v1):

* `singularValues A`: singular values of a square complex matrix, `√(eigenvalues of Aᴴ A)`.
* `alphaC d`: equation (1.1), `𝔼[(1/d) Σ_j σ_j(G_d / √d)]` for a `d × d` matrix `G_d` with
  i.i.d. standard complex Gaussian entries (density `π⁻¹ e^{-|z|²}`), i.e. under
  `ProbabilityTheory.stdComplexGaussianMatrix d d`.
* `Delta d := alphaC d - alphaC (d + 1)`.
* `ell x := log x + γ + 6 log 2` (1.5), `harmonicR d := H_d`.
* `Lambda d` (1.10), `Omega d` (1.11), `Y d := d^{3/2} alphaC d` (1.13).
* `laguerre n := L_n^{(0)}`, `laguerreHalf n := L_n^{(1/2)}` as real functions.
* `qd d` (3.13) and `Bd d` (Lemma 5).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open MeasureTheory ProbabilityTheory Real

/-- Singular values of a square complex matrix `A`: the square roots of the (real, nonnegative)
eigenvalues of the Hermitian matrix `Aᴴ * A`, listed in the order of
`Matrix.IsHermitian.eigenvalues`. -/
def singularValues {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Fin d → ℝ :=
  fun j ↦ Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j)

/-- Equation (1.1): the expected average singular value of `G_d / √d`, where `G_d` has i.i.d.
standard complex Gaussian entries (`𝔼|z|² = 1`). Meaningful for `d ≥ 1`. -/
def alphaC (d : ℕ) : ℝ :=
  ∫ G, (1 / (d : ℝ)) * ∑ j, singularValues (((Real.sqrt d)⁻¹ : ℂ) • G) j
    ∂(stdComplexGaussianMatrix d d)

/-- The decrement `Δ_d := α_ℂ(d) − α_ℂ(d+1)`. -/
def Delta (d : ℕ) : ℝ := alphaC d - alphaC (d + 1)

/-- Equation (1.5): `ℓ_x := log x + γ + 6 log 2`. -/
def ell (x : ℝ) : ℝ := Real.log x + Real.eulerMascheroniConstant + 6 * Real.log 2

/-- The harmonic number `H_d = Σ_{k=1}^d 1/k` as a real number. -/
def harmonicR (d : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / k

/-- Equation (1.10): `Λ_d`. -/
def Lambda (d : ℕ) : ℝ :=
  1 / (16 * π) * ((ell d - 10 / 3) / ((d : ℝ) + 1) ^ 2 + Real.log (1 + 1 / (d : ℝ))
    - 1 / ((d : ℝ) + 1))

/-- Equation (1.11): `Ω_d`. -/
def Omega (d : ℕ) : ℝ :=
  (ell d - 17 / 6) / (16 * π * (d : ℝ) ^ 2) +
    (3 * (d : ℝ) + 1) / (32 * π * (d : ℝ) ^ 3 * (2 * (d : ℝ) + 1) ^ 2)

/-- Equation (1.13): `Y_d := d^{3/2} α_ℂ(d)` (so `Y_0 = 0`). -/
def Y (d : ℕ) : ℝ := (d : ℝ) ^ ((3 : ℝ) / 2) * alphaC d

/-- The Laguerre polynomial `L_n = L_n^{(0)}` as a real function. -/
def laguerre (n : ℕ) (x : ℝ) : ℝ := (Polynomial.genLaguerre ℝ 0 n).eval x

/-- The generalized Laguerre polynomial `L_n^{(α)}` as a real function. -/
def genLaguerreFun (α : ℝ) (n : ℕ) (x : ℝ) : ℝ := (Polynomial.genLaguerre ℝ α n).eval x

/-- Equation (2.3): `u_k := π^{-1/2} ∫_0^∞ x^{1/2} e^{-x} L_k(x)² dx`. -/
def u (k : ℕ) : ℝ :=
  (Real.sqrt π)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ ((1 : ℝ) / 2) * Real.exp (-x) * laguerre k x ^ 2

/-- Equation (3.13): `q_d := (d+2)^{3/2} − 2(d+1)^{3/2} + d^{3/2} − 3/(4√(d+1))`. -/
def qd (d : ℕ) : ℝ :=
  ((d : ℝ) + 2) ^ ((3 : ℝ) / 2) - 2 * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) + (d : ℝ) ^ ((3 : ℝ) / 2)
    - 3 / (4 * Real.sqrt ((d : ℝ) + 1))

/-- Lemma 5: `B_d := (8/(3π)) (d + 1/2) Γ(d + 1/2) / (d^{3/2} Γ(d))`. -/
def Bd (d : ℕ) : ℝ :=
  8 / (3 * π) * (((d : ℝ) + 1 / 2) * Real.Gamma ((d : ℝ) + 1 / 2)) /
    ((d : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma d)

/-- The hypergeometric function `F(z) = ₂F₁(−1/2, −1/2; 1; z)` of Section 3. -/
def F (z : ℂ) : ℂ := ordinaryHypergeometric (-1 / 2 : ℂ) (-1 / 2) 1 z

/-! ### Definitional unfoldings -/

theorem singularValues_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    singularValues A j = Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j) :=
  (rfl)

theorem alphaC_def (d : ℕ) : alphaC d =
    ∫ G, (1 / (d : ℝ)) * ∑ j, singularValues (((Real.sqrt d)⁻¹ : ℂ) • G) j
      ∂(stdComplexGaussianMatrix d d) := (rfl)

theorem Delta_def (d : ℕ) : Delta d = alphaC d - alphaC (d + 1) := (rfl)

theorem ell_def (x : ℝ) :
    ell x = Real.log x + Real.eulerMascheroniConstant + 6 * Real.log 2 := (rfl)

theorem harmonicR_def (d : ℕ) : harmonicR d = ∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / k := (rfl)

theorem Lambda_def (d : ℕ) : Lambda d =
    1 / (16 * π) * ((ell d - 10 / 3) / ((d : ℝ) + 1) ^ 2 + Real.log (1 + 1 / (d : ℝ))
      - 1 / ((d : ℝ) + 1)) := (rfl)

theorem Omega_def (d : ℕ) : Omega d =
    (ell d - 17 / 6) / (16 * π * (d : ℝ) ^ 2) +
      (3 * (d : ℝ) + 1) / (32 * π * (d : ℝ) ^ 3 * (2 * (d : ℝ) + 1) ^ 2) := (rfl)

theorem Y_def (d : ℕ) : Y d = (d : ℝ) ^ ((3 : ℝ) / 2) * alphaC d := (rfl)

theorem laguerre_def (n : ℕ) (x : ℝ) : laguerre n x = (Polynomial.genLaguerre ℝ 0 n).eval x :=
  (rfl)

theorem genLaguerreFun_def (α : ℝ) (n : ℕ) (x : ℝ) :
    genLaguerreFun α n x = (Polynomial.genLaguerre ℝ α n).eval x := (rfl)

theorem u_def (k : ℕ) : u k = (Real.sqrt π)⁻¹ *
    ∫ x in Set.Ioi (0 : ℝ), x ^ ((1 : ℝ) / 2) * Real.exp (-x) * laguerre k x ^ 2 := (rfl)

theorem qd_def (d : ℕ) : qd d =
    ((d : ℝ) + 2) ^ ((3 : ℝ) / 2) - 2 * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) + (d : ℝ) ^ ((3 : ℝ) / 2)
      - 3 / (4 * Real.sqrt ((d : ℝ) + 1)) := (rfl)

theorem Bd_def (d : ℕ) : Bd d =
    8 / (3 * π) * (((d : ℝ) + 1 / 2) * Real.Gamma ((d : ℝ) + 1 / 2)) /
      ((d : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma d) := (rfl)

theorem F_def (z : ℂ) : F z = ordinaryHypergeometric (-1 / 2 : ℂ) (-1 / 2) 1 z := (rfl)

end Papers.arxiv_2609_07802
