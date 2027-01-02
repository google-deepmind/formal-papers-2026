/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DysonDerivative
import Mathlib.Tactic

/-! # Cancellation of the two-view covariance correction at the bulk edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The inverse correction is the identity minus the product of the marginal
traces and the effective trace matrix. -/
private theorem edge_inverse_sub {t u v : ℝ} (hD : dysonDenom t u v ≠ 0) :
    dysonK t u v = 1-diagonal ![u,v]*dysonTraceMatrix t u v := by
  let A := 1+diagonal ![u,v]*dysonCoefficient t
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr ((det_dysonDenominator t u v) ▸ hD)
  have h := mul_nonsing_inv A ha
  change (1+diagonal ![u,v]*dysonCoefficient t)*A⁻¹ = 1 at h
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc] at h
  exact eq_sub_of_add_eq h

private theorem edge_kernel_scaled {g u a b α β : ℝ} (hu : u ≠ 0)
    (hk : (g/u^2-a^2)*α=b^2*β) :
    u^2*(a^2*α+b^2*β)=g*α := by
  field_simp [hu] at hk
  linarith only [show g*α - u^2*(a^2*α+b^2*β) = 0 by linear_combination hk]

private theorem edge_covariance_entries {g k x y t u v α β : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hD : dysonDenom t u v ≠ 0)
    (hbulk : BulkDysonEquations g k x y t u v)
    (hkerX : (g/u^2-(dysonTraceMatrix t u v 0 0)^2)*α = (dysonTraceMatrix t u v 0 1)^2*β)
    (hkerY : (k/v^2-(dysonTraceMatrix t u v 1 1)^2)*β = (dysonTraceMatrix t u v 0 1)^2*α) :
    let F := dysonTraceMatrix t u v
    let K := dysonK t u v
    let W := K*diagonal ![α,β]*Kᵀ
    t*W 0 0-W 1 0 = -(t*x*α) ∧ t*W 1 1-W 0 1 = -(t*y*β) ∧
    W 0 0 = (1+g-2*u*F 0 0)*α ∧ W 1 1 = (1+k-2*v*F 1 1)*β ∧ W 1 0 = W 0 1 := by
  intro F K W
  have sym : F 1 0 = F 0 1 := by unfold F; rw [dysonTraceMatrix_entries hD]; rfl
  have kx := edge_kernel_scaled hu hkerX
  have ky := edge_kernel_scaled hv hkerY
  change u^2*((F 0 0)^2*α+(F 0 1)^2*β)=g*α at kx
  change v^2*((F 1 1)^2*β+(F 0 1)^2*α)=k*β at ky
  have bx := (div_eq_iff hu).mp hbulk.first
  have by' := (div_eq_iff hv).mp hbulk.second
  change g = (t*x+F 0 0)*u at bx
  change k = (t*y+F 1 1)*v at by'
  have hK : K=1-diagonal ![u,v]*F := edge_inverse_sub hD
  have mulE : dysonCoefficient t*W=F*diagonal ![α,β]*Kᵀ := by
    change _=(dysonCoefficient t*K)*diagonal ![α,β]*Kᵀ
    simp only [W,Matrix.mul_assoc]
  have ex := congrArg (fun C : Two ↦ C 0 0) mulE
  have ey := congrArg (fun C : Two ↦ C 1 1) mulE
  change (dysonCoefficient t*W) 0 0 = (F*diagonal ![α,β]*Kᵀ) 0 0 at ex
  change (dysonCoefficient t*W) 1 1 = (F*diagonal ![α,β]*Kᵀ) 1 1 at ey
  simp [hK,Matrix.mul_apply,Fin.sum_univ_two,diagonal_apply,dysonCoefficient] at ex ey
  rw [sym] at ey
  have gx : t*W 0 0-W 1 0 = -(t*x*α) := by
    apply mul_left_cancel₀ hu
    linear_combination u*ex - α*bx - kx
  have gy : t*W 1 1-W 0 1 = -(t*y*β) := by
    apply mul_left_cancel₀ hv
    linear_combination v*ey - β*by' - ky
  refine ⟨gx,gy,?_,?_,?_⟩
  · dsimp only [W]
    rw [hK]
    simp [Matrix.mul_apply,Fin.sum_univ_two,diagonal_apply]
    linear_combination kx
  · dsimp only [W]
    rw [hK]
    simp [Matrix.mul_apply,Fin.sum_univ_two,diagonal_apply,sym]
    linear_combination ky
  · have h : Wᵀ = W := by simp [W,Matrix.mul_assoc]
    exact congrArg (fun C : Two ↦ C 0 1) h

/-- The kernel equations make the marginal block energies equal. Their sum is fixed
by the trace normalization, which gives the full corrected covariance. -/
theorem edgeCovariance_cancellation {g k x y t u v α β : ℝ}
    (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hD : dysonDenom t u v ≠ 0)
    (hbulk : BulkDysonEquations g k x y t u v)
    (hkerX : (g/u^2-(dysonTraceMatrix t u v 0 0)^2)*α = (dysonTraceMatrix t u v 0 1)^2*β)
    (hkerY : (k/v^2-(dysonTraceMatrix t u v 1 1)^2)*β = (dysonTraceMatrix t u v 0 1)^2*α)
    (hnorm : (dysonK t u v*diagonal ![α,β]*(dysonK t u v)ᵀ).trace + x*α+y*β = 1) :
    let A := 1 + diagonal ![u,v]*dysonCoefficient t
    A * !![1/2-x*α,t/2; t/2,1/2-y*β] * Aᵀ = diagonal ![α,β] := by
  intro A
  let K := dysonK t u v
  let W := K*diagonal ![α,β]*Kᵀ
  obtain ⟨hx,hy,_,_,hsym⟩ := edge_covariance_entries hu hv hD hbulk hkerX hkerY
  change t*W 0 0-W 1 0 = -(t*x*α) at hx
  change t*W 1 1-W 0 1 = -(t*y*β) at hy
  change W 1 0 = W 0 1 at hsym
  change W.trace+x*α+y*β = 1 at hnorm
  rw [Matrix.trace_fin_two] at hnorm
  have equal : W 0 0+x*α = W 1 1+y*β := by
    apply mul_left_cancel₀ ht
    linear_combination hx - hy + hsym
  have wx : W 0 0=1/2-x*α := by linarith only [equal,hnorm]
  have wy : W 1 1=1/2-y*β := by linarith only [equal,hnorm]
  have wxy : W 0 1=t/2 := by rw [hsym,wx] at hx; linarith only [show W 0 1-t/2=0 by linear_combination -hx]
  have id : W = !![1/2-x*α,t/2; t/2,1/2-y*β] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact wx
    · exact wxy
    · exact hsym.trans wxy
    · exact wy
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr ((det_dysonDenominator t u v) ▸ hD)
  have hAK : A*K=1 := mul_nonsing_inv A ha
  rw [← id]
  change A*(K*diagonal ![α,β]*Kᵀ)*Aᵀ=_
  calc _ = (A*K)*diagonal ![α,β]*(A*K)ᵀ := by simp only [transpose_mul,Matrix.mul_assoc]
       _ = _ := by rw [hAK,transpose_one,one_mul,mul_one]

/-- The same cancellation follows from the two scalar marginal normalizations
in the edge variance formulas. -/
theorem edgeCovariance_cancellation_of_marginals {g k x y t u v α β : ℝ}
    (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hD : dysonDenom t u v ≠ 0)
    (hbulk : BulkDysonEquations g k x y t u v)
    (hkerX : (g/u^2-(dysonTraceMatrix t u v 0 0)^2)*α = (dysonTraceMatrix t u v 0 1)^2*β)
    (hkerY : (k/v^2-(dysonTraceMatrix t u v 1 1)^2)*β = (dysonTraceMatrix t u v 0 1)^2*α)
    (hnormX : 1/2=(1+g+x-2*u*dysonTraceMatrix t u v 0 0)*α)
    (hnormY : 1/2=(1+k+y-2*v*dysonTraceMatrix t u v 1 1)*β) :
    let A := 1 + diagonal ![u,v]*dysonCoefficient t
    A * !![1/2-x*α,t/2; t/2,1/2-y*β] * Aᵀ = diagonal ![α,β] := by
  apply edgeCovariance_cancellation ht hu hv hD hbulk hkerX hkerY
  obtain ⟨_,_,hx,hy,_⟩ := edge_covariance_entries hu hv hD hbulk hkerX hkerY
  rw [Matrix.trace_fin_two,hx,hy]
  linear_combination -hnormX-hnormY

end Papers.arxiv_2612_50207.SphericalDesign
