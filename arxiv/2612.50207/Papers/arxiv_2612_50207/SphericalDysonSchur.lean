/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalExteriorLimit
import Mathlib.Tactic

/-! # The two bulk Dyson equations and the sign of the signal Schur determinant -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory Filter Set
open scoped Topology
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The two-view coefficient matrix in equation (performance-dyson). -/
def dysonCoefficient (t : ℝ) : Two := !![t, -1; -1, t]

/-- The denominator in the entries of the bulk trace matrix. -/
def dysonDenom (t u v : ℝ) : ℝ := 1 + t*(u+v) + (t^2-1)*u*v

/-- The bulk trace matrix in its form valid also at t=1. -/
noncomputable def dysonTraceMatrix (t u v : ℝ) : Two :=
  dysonCoefficient t * (1 + diagonal ![u,v] * dysonCoefficient t)⁻¹

private theorem denominator_matrix (t u v : ℝ) :
    1 + diagonal ![u,v] * dysonCoefficient t = !![1+u*t,-u; -v,1+v*t] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dysonCoefficient, diagonal_mul]

/-- Equation (performance-Dcal). -/
theorem det_dysonDenominator (t u v : ℝ) :
    (1 + diagonal ![u,v] * dysonCoefficient t).det = dysonDenom t u v := by
  rw [denominator_matrix, det_fin_two]
  simp [dysonDenom]
  ring

/-- At regular parameters this is the inverse expression used in the Dyson equations. -/
theorem dysonTraceMatrix_eq_inverse {t u v : ℝ} (hE : t^2 ≠ 1)
    (hD : dysonDenom t u v ≠ 0) :
    dysonTraceMatrix t u v = ((dysonCoefficient t)⁻¹ + diagonal ![u,v])⁻¹ := by
  let E := dysonCoefficient t
  let U := diagonal ![u,v]
  let A : Two := 1 + U*E
  have hdetE : IsUnit E.det := by
    rw [isUnit_iff_ne_zero]
    simpa [E, dysonCoefficient, det_fin_two, sq, sub_ne_zero] using hE
  have hdetA : IsUnit A.det := isUnit_iff_ne_zero.mpr ((det_dysonDenominator t u v) ▸ hD)
  have hright : (E⁻¹ + U) * (E*A⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.nonsing_inv_mul E hdetE]
    exact Matrix.mul_nonsing_inv A hdetA
  exact (Matrix.inv_eq_right_inv hright).symm

/-- All four entries of F, written over one denominator as in (performance-Fentries). -/
theorem dysonTraceMatrix_entries {t u v : ℝ} (hD : dysonDenom t u v ≠ 0) :
    let D := dysonDenom t u v
    dysonTraceMatrix t u v = !![(t+(t^2-1)*v)/D,-1/D; -1/D,(t+(t^2-1)*u)/D] := by
  intro D
  let N : Two := !![(t+(t^2-1)*v)/D,-1/D; -1/D,(t+(t^2-1)*u)/D]
  let A : Two := 1 + diagonal ![u,v] * dysonCoefficient t
  have hNA : N*A = dysonCoefficient t := by
    dsimp only [A]
    rw [denominator_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, dysonCoefficient, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [show D ≠ 0 from hD] <;> dsimp [D, dysonDenom] <;> ring
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr ((det_dysonDenominator t u v) ▸ hD)
  change dysonCoefficient t * A⁻¹ = N
  rw [← hNA, Matrix.mul_nonsing_inv_cancel_right A N hA]

/-- The value of the continuous expression at t=1 requires only 1+u+v≠0. -/
theorem dysonTraceMatrix_one {u v : ℝ} (h : 1+u+v ≠ 0) :
    dysonTraceMatrix 1 u v = (1+u+v)⁻¹ • dysonCoefficient 1 := by
  have hD : dysonDenom 1 u v = 1+u+v := by unfold dysonDenom; ring
  rw [dysonTraceMatrix_entries (hD ▸ h), hD]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dysonCoefficient, div_eq_mul_inv]

/-- If the two trace parameters are continuous at 1, the ordinary inverse formula has
the displayed punctured limit there, even though the coefficient matrix is singular. -/
theorem dyson_inverse_tendsto_one {u v : ℝ → ℝ} (hu : ContinuousAt u 1) (hv : ContinuousAt v 1)
    (h : 1+u 1+v 1 ≠ 0) :
    Tendsto (fun t ↦ ((dysonCoefficient t)⁻¹ + diagonal ![u t,v t])⁻¹) (𝓝[≠] 1)
      (𝓝 ((1+u 1+v 1)⁻¹ • dysonCoefficient 1)) := by
  let E := dysonCoefficient
  let A := fun t ↦ 1 + diagonal ![u t,v t] * E t
  have hE : Continuous E := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_id | exact continuous_const
  have hA : ContinuousAt A 1 := by
    simp only [A,E,denominator_matrix]
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact continuousAt_const.add (hu.mul continuousAt_id)
    · exact hu.neg
    · exact hv.neg
    · exact continuousAt_const.add (hv.mul continuousAt_id)
  have hD : dysonDenom 1 (u 1) (v 1) ≠ 0 := by simpa [dysonDenom, add_assoc] using h
  have hdet : (A 1).det ≠ 0 := (det_dysonDenominator 1 (u 1) (v 1)) ▸ hD
  have hinv : ContinuousAt (fun t ↦ (A t)⁻¹) 1 := by
    apply (continuousAt_matrix_inv (A 1) ?_).comp hA
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hlim : ContinuousAt (fun t ↦ dysonTraceMatrix t (u t) (v t)) 1 := hE.continuousAt.mul hinv
  rw [← dysonTraceMatrix_one h]
  apply (hlim.tendsto.mono_left nhdsWithin_le_nhds).congr'
  have hregular : ∀ᶠ t in 𝓝 (1 : ℝ), dysonDenom t (u t) (v t) ≠ 0 := by
    have hcont : ContinuousAt (fun t ↦ dysonDenom t (u t) (v t)) 1 := by
      unfold dysonDenom
      fun_prop
    exact hcont.eventually_ne hD
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hregular,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t hne hreg ht
  apply dysonTraceMatrix_eq_inverse _ hreg
  change t ≠ 1 at hne
  change 0 < t at ht
  intro ht2
  exact hne ((sq_eq_sq₀ ht.le zero_le_one).mp (by simpa using ht2))

/-- The two scalar equations for u and v. The matrix F is determined by these
parameters through the observation-space formula above. -/
structure BulkDysonEquations (γx γy x y t u v : ℝ) : Prop where
  first : γx/u = t*x + dysonTraceMatrix t u v 0 0
  second : γy/v = t*y + dysonTraceMatrix t u v 1 1

/-- Branch parameter w=uv/𝒟. -/
noncomputable def dysonParameter (t u v : ℝ) : ℝ := u*v / dysonDenom t u v

/-- Critical squared population correlation at this parameter. -/
noncomputable def criticalSquaredCorrelation (γx γy u v w : ℝ) : ℝ :=
  γx*γy*u*v / w^2

/-- The limiting Schur matrix from the empirical theorem is the matrix in (performance-Schur). -/
theorem BulkDysonEquations.schur_eq {γx γy x y t u v : ℝ} (h : BulkDysonEquations γx γy x y t u v)
    (ρ : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hD : dysonDenom t u v ≠ 0) :
    let w := dysonParameter t u v
    let b := -ρ*w/(u*v)
    schurFromTraces x y t ρ (dysonTraceMatrix t u v) = !![γx/u,b; b,γy/v] := by
  intro w b
  have hoff : ρ * (-1 / dysonDenom t u v) = b := by
    dsimp only [b,w,dysonParameter]
    field_simp
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [schurFromTraces, signalPenalty] using h.first.symm
  · simpa [schurFromTraces, signalPenalty, dysonTraceMatrix_entries hD] using hoff
  · simpa [schurFromTraces, signalPenalty, dysonTraceMatrix_entries hD] using hoff
  · simpa [schurFromTraces, signalPenalty] using h.second.symm

/-- The determinant factors into a positive scale and the relative distance to the
critical squared correlation, as in (performance-Schur-det). -/
theorem BulkDysonEquations.schur_det {γx γy x y t u v : ℝ} (h : BulkDysonEquations γx γy x y t u v)
    (ρ : ℝ) (hg : 0 < γx) (hk : 0 < γy) (hu : 0 < u) (hv : 0 < v)
    (hD : dysonDenom t u v ≠ 0) :
    let w := dysonParameter t u v
    (schurFromTraces x y t ρ (dysonTraceMatrix t u v)).det =
      γx*γy/(u*v) * (1-ρ^2 / criticalSquaredCorrelation γx γy u v w) := by
  intro w
  have hw : w ≠ 0 := div_ne_zero (mul_ne_zero hu.ne' hv.ne') hD
  rw [h.schur_eq ρ hu.ne' hv.ne' hD, det_fin_two]
  change γx/u * (γy/v) - (-ρ*w/(u*v))*(-ρ*w/(u*v)) = _
  unfold criticalSquaredCorrelation
  field_simp

/-- Strict and equality cases of the determinant test at the fixed threshold t. -/
theorem BulkDysonEquations.schur_det_sign {γx γy x y t u v : ℝ}
    (h : BulkDysonEquations γx γy x y t u v) (ρ : ℝ)
    (hg : 0 < γx) (hk : 0 < γy) (hu : 0 < u) (hv : 0 < v) (hD : dysonDenom t u v ≠ 0) :
    let d := (schurFromTraces x y t ρ (dysonTraceMatrix t u v)).det
    let rc := criticalSquaredCorrelation γx γy u v (dysonParameter t u v)
    (d < 0 ↔ rc < ρ^2) ∧ (d = 0 ↔ ρ^2 = rc) ∧ (0 < d ↔ ρ^2 < rc) := by
  intro d rc
  have hw : dysonParameter t u v ≠ 0 := div_ne_zero (mul_ne_zero hu.ne' hv.ne') hD
  have hrc : 0 < rc := div_pos (by positivity) (sq_pos_of_ne_zero hw)
  have hp : 0 < γx*γy/(u*v) := by positivity
  dsimp only [d]
  rw [h.schur_det ρ hg hk hu hv hD]
  change (_ * (1-ρ^2/rc) < 0 ↔ _) ∧ (_ * (1-ρ^2/rc) = 0 ↔ _) ∧ (0 < _ * (1-ρ^2/rc) ↔ _)
  have hneg (b : ℝ) : γx*γy/(u*v)*b < 0 ↔ b < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (b := b) (c := 0) hp)
  constructor
  · rw [hneg, sub_neg, one_lt_div hrc]
  constructor
  · rw [mul_eq_zero, or_iff_right hp.ne', sub_eq_zero]
    exact eq_comm.trans (div_eq_one_iff_eq hrc.ne')
  · rw [mul_pos_iff_of_pos_left hp, sub_pos, div_lt_one hrc]

/-- At t=1 the extended Schur determinant is strictly positive for positive ridge
penalties and all admissible population correlations, including |ρ|=1. -/
theorem schur_det_pos_at_one {x y u v ρ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hρ : |ρ| ≤ 1) :
    0 < (schurFromTraces x y 1 ρ (dysonTraceMatrix 1 u v)).det := by
  let a := (1+u+v)⁻¹
  have ha : 0 < a := inv_pos.mpr (by positivity)
  have hd (s : ℝ) : (schurFromTraces x y 1 ρ (s • dysonCoefficient 1)).det =
      x*y + (x+y)*s + (1-ρ^2)*s^2 := by
    rw [det_fin_two]
    simp [schurFromTraces, signalPenalty, dysonCoefficient]
    ring
  rw [dysonTraceMatrix_one (by positivity : 1+u+v ≠ 0), hd]
  have hsq : ρ^2 ≤ 1 := (sq_le_one_iff_abs_le_one ρ).mpr hρ
  exact add_pos_of_pos_of_nonneg (add_pos (mul_pos hx hy) (mul_pos (add_pos hx hy) ha))
    (mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg a))

/-- The sample conclusion follows directly from the signal threshold and the two
bulk inputs, jointly for known means and sample centering. -/
theorem PairedBulkRestoration.root_count_of_dyson {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (p n+1) ⊕ Fin (q n+1)) ℝ}
    {ρ x y t δ D γx γy u v : ℝ} (B : PairedBulkRestoration P T ρ) (hρ : |ρ| ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) ∧
      (Fintype.card (Fin (p n) ⊕ Fin (q n)) : ℝ) ≤ D*(n-1 : ℕ))
    (h : ∀ c, HasExteriorBulkLimits P (B.noise c) x y t δ (dysonTraceMatrix t u v))
    (heq : BulkDysonEquations γx γy x y t u v) (hg : 0 < γx) (hk : 0 < γy)
    (hu : 0 < u) (hv : 0 < v) (hreg : dysonDenom t u v ≠ 0)
    (hsig : criticalSquaredCorrelation γx γy u v (dysonParameter t u v) < ρ^2) :
    Tendsto (fun n ↦ (P n).real {ω | ∀ c : Bool, OneRootAbove (T c n ω) x y t (by simp; omega)})
      atTop (𝓝 1) :=
  B.root_count hρ hx hy hδ hD hd h ((heq.schur_det_sign ρ hg hk hu hv hreg).1.mpr hsig)

end Papers.arxiv_2612_50207.SphericalDesign
