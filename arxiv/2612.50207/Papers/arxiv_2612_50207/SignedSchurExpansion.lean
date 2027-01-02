/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedTraceMatrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! # The signal Schur complement in the signed coordinate of Appendix A -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The Schur matrix is the sum of the diagonal penalty and a Hadamard product. -/
theorem schurFromTraces_eq_hadamard (x y t ρ : ℝ) (F : Two) :
    schurFromTraces x y t ρ F =
      t • diagonal ![x,y] + F.hadamard !![1,ρ;ρ,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schurFromTraces, signalPenalty, smul_eq_mul, mul_comm]

/-- Along any analytic matrix path F, the spectral parameter e+h² contributes no linear
term. The quadratic remainder is a single analytic function with values in 2×2 matrices. -/
theorem schurFromTraces_signed_expansion {F : ℝ → Two} {T : Two}
    (ha : AnalyticAt ℝ F 0) (hd : HasDerivAt F T 0) (x y e ρ : ℝ) :
    let S := fun h : ℝ ↦ schurFromTraces x y (e+h^2) ρ (F h)
    let A := T.hadamard !![1,ρ;ρ,1]
    AnalyticAt ℝ S 0 ∧ HasDerivAt S A 0 ∧ ∃ R : ℝ → Two, AnalyticAt ℝ R 0 ∧
      ∀ᶠ h in 𝓝 0, S h = S 0 + h • A + h^2 • R h := by
  intro S A
  let C : Two := !![1,ρ;ρ,1]
  let P : Two := diagonal ![x,y]
  let L : Two →L[ℝ] Two := LinearMap.toContinuousLinearMap
    ({ toFun := fun M ↦ M.hadamard C
       map_add' := fun M N ↦ Matrix.add_hadamard C M N
       map_smul' := fun a M ↦ Matrix.smul_hadamard M C a } : Two →ₗ[ℝ] Two)
  have heq : S = fun h : ℝ ↦ (e+h^2) • P + L (F h) :=
    funext fun h ↦ schurFromTraces_eq_hadamard x y (e+h^2) ρ (F h)
  have ap : AnalyticAt ℝ (fun h : ℝ ↦ e+h^2) 0 := by apply ContDiffAt.analyticAt; fun_prop
  have dp : HasDerivAt (fun h : ℝ ↦ e+h^2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add e)
  have aS : AnalyticAt ℝ S 0 := by
    rw [heq]
    exact (ap.fun_smul (analyticAt_const (v := P))).fun_add ((L.analyticAt _).fun_comp ha)
  have dS : HasDerivAt S A 0 := by
    rw [heq]
    change HasDerivAt _ (L T) 0
    have dL : HasDerivAt (fun h ↦ L (F h)) (L T) 0 := L.hasFDerivAt.comp_hasDerivAt 0 hd
    have dsum := (dp.smul_const P).fun_add dL
    rw [zero_smul, zero_add] at dsum
    exact dsum
  obtain ⟨R,hR,hTaylor⟩ := aS.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨aS,dS,R,hR,?_⟩
  filter_upwards [hTaylor] with h hh
  rw [← dS.deriv]
  simp [Finset.sum_range_succ, iteratedDeriv_one] at hh
  exact hh

/-- On the positive scalar Dyson branch the Schur matrix agrees with the display in
Appendix A, whose diagonal entries are γₓ/u and γᵧ/v. -/
theorem scalar_schurFromTraces_formula {g k x y w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) (ρ : ℝ) :
    let t := scalarSpectral g k x y w
    let u := scalarXi g x w / t
    let v := scalarXi k y w / t
    let F := dysonTraceMatrix t u v
    schurFromTraces x y t ρ F = !![g/u, ρ*F 0 1; ρ*F 0 1, k/v] := by
  intro t u v F
  obtain ⟨_,hu,hv,hbulk,hpar⟩ := scalar_dyson_solution hg hk hx hy hw
  change BulkDysonEquations g k x y t u v at hbulk
  change 0 < u at hu
  change 0 < v at hv
  change dysonParameter t u v = w at hpar
  have hD : dysonDenom t u v ≠ 0 := by
    intro hz
    exact hw.ne' (by simpa [dysonParameter,hz] using hpar.symm)
  have hs := hbulk.schur_eq ρ hu.ne' hv.ne' hD
  have hoff : ρ*F 0 1 = -ρ*dysonParameter t u v/(u*v) := by
    simpa [schurFromTraces,signalPenalty,F] using congrArg (fun M : Two ↦ M 0 1) hs
  rw [hoff]
  exact hs

/-- The fixed-penalty version of the signed Schur expansion in Appendix A. The same first
stationary point and signed inverse work for every ρ. The Hadamard coefficient retains the
diagonal of T=Fₑ diag(cₓ,cᵧ) Fₑ and scales each off-diagonal entry by ρ. -/
theorem exists_first_stationary_schur_expansion {g k x y : ℝ}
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
          0 < c g x ∧ 0 < c k y ∧ ∀ ρ : ℝ,
            let S := fun h ↦ !![g/u (W h), ρ*F h 0 1; ρ*F h 0 1, k/v (W h)]
            let A := T.hadamard !![1,ρ;ρ,1]
            AnalyticAt ℝ S 0 ∧ HasDerivAt S A 0 ∧ ∃ R : ℝ → Two, AnalyticAt ℝ R 0 ∧
              ∀ᶠ h in 𝓝 0, S h = S 0 + h • A + h^2 • R h := by
  intro t q u v
  obtain ⟨e,he,B,W,hBe,hb,hW,hzero,hleft,hloc,hcx,hcy,_,_,_,ha,hd⟩ :=
    exists_first_stationary_trace_matrix_derivative hg hk hx hy
  refine ⟨e,he,B,W,hBe,hb,hW,hzero,hleft,hloc,hcx,hcy,?_⟩
  intro ρ S A
  let F := fun h : ℝ ↦ dysonTraceMatrix (t e+h^2) (u (W h)) (v (W h))
  let P := fun h : ℝ ↦ schurFromTraces x y (t e+h^2) ρ (F h)
  obtain ⟨aP,dP,R,aR,hTaylor⟩ := schurFromTraces_signed_expansion ha hd x y (t e) ρ
  have hw : ∀ᶠ h in 𝓝 0, 0 < W h := hW.continuousAt.eventually
    (lt_mem_nhds (show 0 < W 0 from hzero ▸ he.1.1))
  have hEq : P =ᶠ[𝓝 0] S := by
    filter_upwards [hw,hloc] with h hpos hcoord
    have hmat := scalar_schurFromTraces_formula hg hk hx hy hpos ρ
    let M := dysonTraceMatrix (t (W h)) (u (W h)) (v (W h))
    change schurFromTraces x y (t (W h)) ρ M =
      !![g/u (W h), ρ*M 0 1; ρ*M 0 1, k/v (W h)] at hmat
    dsimp only [M] at hmat
    rw [show t (W h) = t e + h^2 from hcoord.2.1] at hmat
    exact hmat
  refine ⟨aP.congr hEq,dP.congr_of_eventuallyEq hEq.symm,R,aR,?_⟩
  filter_upwards [hEq,hTaylor] with h hh ht
  change P h = P 0 + h • A + h^2 • R h at ht
  rw [hh,hEq.self_of_nhds] at ht
  exact ht

end Papers.arxiv_2612_50207.SphericalDesign
