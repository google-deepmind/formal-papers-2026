/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedTraceExpansion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # The bulk trace matrix in the signed coordinate of Appendix A -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The bulk trace matrix is analytic along analytic paths with nonzero Dyson denominator. -/
theorem dysonTraceMatrix_analyticAt {t u v : ℝ → ℝ} {s : ℝ}
    (ht : AnalyticAt ℝ t s) (hu : AnalyticAt ℝ u s) (hv : AnalyticAt ℝ v s)
    (hD : dysonDenom (t s) (u s) (v s) ≠ 0) :
    AnalyticAt ℝ (fun a ↦ dysonTraceMatrix (t a) (u a) (v a)) s := by
  let D := fun a ↦ dysonDenom (t a) (u a) (v a)
  have ht' : ContDiffAt ℝ ω t s := ht.contDiffAt
  have hu' : ContDiffAt ℝ ω u s := hu.contDiffAt
  have hv' : ContDiffAt ℝ ω v s := hv.contDiffAt
  have hd : ContDiffAt ℝ ω D s := by dsimp [D,dysonDenom]; fun_prop
  have hnum {m : ℝ → ℝ} (hm : ContDiffAt ℝ ω m s) :
      AnalyticAt ℝ (fun a ↦ (t a + ((t a)^2-1)*m a)/D a) s := by
    apply ContDiffAt.analyticAt
    fun_prop (disch := exact hD)
  have hoff : AnalyticAt ℝ (fun a ↦ (-1 : ℝ)/D a) s := analyticAt_const.fun_div hd.analyticAt hD
  let M := fun a ↦ !![(t a + ((t a)^2-1)*v a)/D a, -1/D a;
                       -1/D a, (t a + ((t a)^2-1)*u a)/D a]
  have hM : AnalyticAt ℝ M s := by
    refine AnalyticAt.pi (f := fun i a ↦ M a i) fun i ↦ ?_
    refine AnalyticAt.pi (f := fun j a ↦ M a i j) fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact hnum hv'
    · exact hoff
    · exact hoff
    · exact hnum hu'
  apply hM.congr
  filter_upwards [hd.analyticAt.continuousAt.eventually_ne (show D s ≠ 0 from hD)] with a ha
  exact (dysonTraceMatrix_entries ha).symm

/-- With zero spectral derivative and marginal derivatives −cₓ, −cᵧ, the matrix derivative
is F diag(cₓ,cᵧ) F. Only the Dyson denominator needs to be nonzero. -/
theorem dysonTraceMatrix_signed_derivative {t u v : ℝ → ℝ} {s cx cy : ℝ}
    (ht : HasDerivAt t 0 s) (hu : HasDerivAt u (-cx) s) (hv : HasDerivAt v (-cy) s)
    (hD : dysonDenom (t s) (u s) (v s) ≠ 0) :
    let F := dysonTraceMatrix (t s) (u s) (v s)
    HasDerivAt (fun a ↦ dysonTraceMatrix (t a) (u a) (v a)) (F * diagonal ![cx,cy] * F) s := by
  intro F
  have hn : diagonal ![-cx,-cy] = -(diagonal ![cx,cy] : Two) := by
    rw [diagonal_neg]
    congr 1
    funext i
    fin_cases i <;> rfl
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa only [hn, mul_zero, zero_sub, mul_neg, neg_mul, Matrix.neg_apply, neg_neg] using
    dysonTraceMatrix_path_derivative ht hu hv hD i j

/-- At fixed positive penalties F is analytic in the signed coordinate of the first stationary
point. Its derivative uses the same two coefficients as the scalar trace expansions. -/
theorem exists_first_stationary_trace_matrix_derivative {g k x y : ℝ}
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
        (∀ᶠ w in 𝓝 e, W (H w) = w) ∧
          (∀ᶠ h in 𝓝 0, H (W h) = h ∧ t (W h) = t e+h^2 ∧ (0 < h ↔ W h < e)) ∧
          0 < c g x ∧ 0 < c k y ∧
          HasDerivAt (fun h ↦ u (W h)) (-c g x) 0 ∧ HasDerivAt (fun h ↦ v (W h)) (-c k y) 0 ∧
          F 0 = Fe ∧ AnalyticAt ℝ F 0 ∧ HasDerivAt F (Fe * diagonal ![c g x,c k y] * Fe) 0 := by
  intro t q u v
  obtain ⟨e,he,B,W,hBe,hb,hW,hzero,_,hleft,hcx,hcy,_,du,dv,Rx,Ry,hRx,hRy,hloc⟩ :=
    exists_first_stationary_trace_expansions hg hk hx hy
  have traceA {f R : ℝ → ℝ} {a c : ℝ} (hR : AnalyticAt ℝ R 0)
      (hf : f =ᶠ[𝓝 0] (fun h ↦ a-c*h+h^2*R h)) : AnalyticAt ℝ f 0 := by
    apply AnalyticAt.congr _ hf.symm
    apply ContDiffAt.analyticAt
    have hR' : ContDiffAt ℝ ω R 0 := hR.contDiffAt
    fun_prop
  have au : AnalyticAt ℝ (fun h ↦ u (W h)) 0 := traceA hRx (hloc.mono fun _ h ↦ h.2.2.2.1)
  have av : AnalyticAt ℝ (fun h ↦ v (W h)) 0 := traceA hRy (hloc.mono fun _ h ↦ h.2.2.2.2)
  have hp : dysonParameter (t e) (u e) (v e) = e := (scalar_dyson_solution hg hk hx hy he.1.1).2.2.2.2
  have hD : dysonDenom (t e) (u e) (v e) ≠ 0 := by
    intro hz
    exact he.1.1.ne' (by simpa [dysonParameter,hz] using hp.symm)
  let p := fun h : ℝ ↦ t e + h^2
  have pzero : p 0 = t e := by simp [p]
  have ap : AnalyticAt ℝ p 0 := by dsimp [p]; apply ContDiffAt.analyticAt; fun_prop
  have dp : HasDerivAt p 0 0 := by
    simpa [p] using (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add (t e))
  have hreg : dysonDenom (p 0) (u (W 0)) (v (W 0)) ≠ 0 := by simpa only [pzero,hzero] using hD
  refine ⟨e,he,B,W,hBe,hb,hW,hzero,hleft,hloc.mono (fun _ h ↦ ⟨h.1,h.2.1,h.2.2.1⟩),
    hcx,hcy,du,dv,?_,dysonTraceMatrix_analyticAt ap au av hreg,?_⟩
  · simp [hzero]
  · simpa only [pzero,hzero] using dysonTraceMatrix_signed_derivative dp du dv hreg

end Papers.arxiv_2612_50207.SphericalDesign
