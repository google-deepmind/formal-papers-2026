/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedSchurExpansion
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! # Positive definiteness of the signed Schur coefficient in Appendix A -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter Set
open scoped Topology Matrix.Norms.Elementwise
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Scaling the off-diagonal entries of a positive semidefinite matrix by 0 ≤ ρ < 1
gives a positive definite matrix whenever both diagonal entries are positive. -/
theorem schur_hadamard_posDef {T : Two} (hT : T.PosSemidef) (hd : ∀ i, 0 < T i i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) : (T.hadamard !![1,ρ;ρ,1]).PosDef := by
  let D := diagonal fun i ↦ T i i
  have hD : D.PosDef := PosDef.diagonal hd
  have heq : T.hadamard !![1,ρ;ρ,1] = (1-ρ) • D + ρ • T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, smul_eq_mul] <;> ring
  rw [heq]
  exact (hD.smul (sub_pos.mpr hρ')).add_posSemidef (hT.smul hρ)

/-- On a regular Dyson branch the nonzero off-diagonal entry of F ensures both
diagonal entries of F diag(cₓ,cᵧ) F are strictly positive. -/
theorem dyson_schur_coefficient_posDef {t u v cx cy ρ : ℝ}
    (hD : dysonDenom t u v ≠ 0) (hx : 0 < cx) (hy : 0 < cy) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    let F := dysonTraceMatrix t u v
    let T := F * diagonal ![cx,cy] * F
    (T.hadamard !![1,ρ;ρ,1]).PosDef := by
  intro F T
  have htrans : Fᵀ = F := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F,dysonTraceMatrix_entries hD]
  have hsym (i j : Fin 2) : F i j = F j i := congrArg (fun M : Two ↦ M j i) htrans
  have hoff : F 0 1 ≠ 0 := by
    change dysonTraceMatrix t u v 0 1 ≠ 0
    rw [dysonTraceMatrix_entries hD]
    exact div_ne_zero (by norm_num) hD
  have hweights : (diagonal ![cx,cy] : Two).PosDef := by
    apply PosDef.diagonal
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have hT : T.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, htrans] using
      hweights.posSemidef.conjTranspose_mul_mul_same F
  have hdiag (i : Fin 2) : T i i = cx*(F 0 i)^2 + cy*(F 1 i)^2 := by
    dsimp only [T]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [mul_diagonal]
    change F i 0 * cx * F 0 i + F i 1 * cy * F 1 i = _
    rw [hsym i 0, hsym i 1]
    ring
  apply schur_hadamard_posDef hT _ hρ hρ'
  intro i
  rw [hdiag]
  fin_cases i
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hx.le (sq_nonneg _))
      (mul_pos hy (sq_pos_of_ne_zero (show F 1 0 ≠ 0 from hsym 1 0 ▸ hoff)))
  · exact add_pos_of_pos_of_nonneg (mul_pos hx (sq_pos_of_ne_zero hoff))
      (mul_nonneg hy.le (sq_nonneg _))

/-- At fixed positive penalties, the Schur expansion at the first stationary point has
a positive definite linear coefficient for every population correlation in [0,1). -/
theorem exists_first_stationary_posDef_schur_expansion {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    let t := scalarSpectral g k x y
    let q := scalarSpectralSq g k x y
    let u := fun w ↦ scalarXi g x w / t w
    let v := fun w ↦ scalarXi k y w / t w
    ∃ e, IsLeast {w | 0 < w ∧ deriv q w = 0} e ∧
      ∃ B W : ℝ → ℝ, B e = deriv (deriv t) e / 2 ∧ 0 < B e ∧
        AnalyticAt ℝ W 0 ∧ W 0 = e ∧
        let H := fun w ↦ (e-w) * Real.sqrt (B w)
        let c := fun γ l : ℝ ↦ 1 / (t e * Real.sqrt ((1+γ+l)^2-4*γ+4*l*e) * Real.sqrt (B e))
        let F := fun h ↦ dysonTraceMatrix (t e+h^2) (u (W h)) (v (W h))
        let Fe := dysonTraceMatrix (t e) (u e) (v e)
        let T := Fe * diagonal ![c g x,c k y] * Fe
        (∀ᶠ w in 𝓝 e, W (H w) = w) ∧
          (∀ᶠ h in 𝓝 0, H (W h) = h ∧ t (W h) = t e+h^2 ∧ (0 < h ↔ W h < e)) ∧
          0 < c g x ∧ 0 < c k y ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
            let S := fun h ↦ !![g/u (W h), ρ*F h 0 1; ρ*F h 0 1, k/v (W h)]
            let A := T.hadamard !![1,ρ;ρ,1]
            A.PosDef ∧ AnalyticAt ℝ S 0 ∧ HasDerivAt S A 0 ∧ ∃ R : ℝ → Two, AnalyticAt ℝ R 0 ∧
              ∀ᶠ h in 𝓝 0, S h = S 0 + h • A + h^2 • R h := by
  intro t q u v
  obtain ⟨e,he,B,W,hBe,hb,hW,hzero,hleft,hloc,hcx,hcy,hSchur⟩ :=
    exists_first_stationary_schur_expansion hg hk hx hy
  have hpar : dysonParameter (t e) (u e) (v e) = e := (scalar_dyson_solution hg hk hx hy he.1.1).2.2.2.2
  have hD : dysonDenom (t e) (u e) (v e) ≠ 0 := by
    intro hz
    exact he.1.1.ne' (by simpa [dysonParameter,hz] using hpar.symm)
  refine ⟨e,he,B,W,hBe,hb,hW,hzero,hleft,hloc,hcx,hcy,?_⟩
  intro ρ hρ hρ' S A
  exact ⟨dyson_schur_coefficient_posDef hD hcx hcy hρ hρ', hSchur ρ⟩

end Papers.arxiv_2612_50207.SphericalDesign
