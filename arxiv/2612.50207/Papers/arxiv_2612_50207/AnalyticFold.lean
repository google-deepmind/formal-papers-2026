/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.StationaryCurvature
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Local quadratic factorization at the stationary point in Appendix A -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set
open scoped Topology ContDiff

/-- The spectral parameter t=√q is real analytic on the positive scalar branch. -/
theorem scalarSpectral_analyticAt {g k x y w : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) : AnalyticAt ℝ (scalarSpectral g k x y) w := by
  have hz {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) :
      ContDiffAt ℝ ω (SphericalPath.z γ l) w := by
    have hdisc := (scalar_root_spec hγ hl hw.le).1
    unfold SphericalPath.z
    fun_prop (disch := positivity)
  have hx' := hz hg hx
  have hy' := hz hk hy
  have hq : ContDiffAt ℝ ω (scalarSpectralSq g k x y) w := by
    unfold scalarSpectralSq
    fun_prop (disch := positivity)
  exact (hq.sqrt (Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy hw).1).ne').analyticAt

/-- At an analytic nondegenerate minimum, the quadratic factor is analytic and
positive on a neighborhood and takes the value f″(e)/2 at the minimum. -/
theorem exists_analytic_quadratic_factor {f : ℝ → ℝ} {e : ℝ} (hf : AnalyticAt ℝ f e)
    (hstat : deriv f e = 0) (hcurv : 0 < deriv (deriv f) e) :
    ∃ B : ℝ → ℝ, B e = deriv (deriv f) e / 2 ∧
      ∀ᶠ w in 𝓝 e, AnalyticAt ℝ B w ∧ 0 < B w ∧ f w - f e = (w-e)^2 * B w := by
  have hshift : AnalyticAt ℝ (fun h : ℝ ↦ f (e+h)) 0 :=
    hf.fun_comp_of_eq (by fun_prop) (add_zero e)
  obtain ⟨R,hR,hTaylor⟩ := hshift.exists_eventuallyEq_sum_add_pow_mul 3
  let B := fun w : ℝ ↦ deriv (deriv f) e / 2 + (w-e)*R (w-e)
  have hBe : B e = deriv (deriv f) e / 2 := by simp [B]
  have hRshift : AnalyticAt ℝ (fun w : ℝ ↦ R (w-e)) e :=
    hR.fun_comp_of_eq (by fun_prop) (sub_self e)
  have hB : AnalyticAt ℝ B e :=
    analyticAt_const.fun_add ((show AnalyticAt ℝ (fun w : ℝ ↦ w-e) e by fun_prop).fun_mul hRshift)
  have hpos : 0 < B e := hBe ▸ half_pos hcurv
  have hsub : Tendsto (fun w : ℝ ↦ w-e) (𝓝 e) (𝓝 0) := by
    have hcont : ContinuousAt (fun w : ℝ ↦ w-e) e := by fun_prop
    simpa only [sub_self] using hcont.tendsto
  refine ⟨B,hBe,?_⟩
  filter_upwards [hB.eventually_analyticAt,hB.continuousAt.eventually (lt_mem_nhds hpos),
    hsub.eventually hTaylor] with w hA hP hT
  refine ⟨hA,hP,?_⟩
  simp only [iteratedDeriv_comp_const_add, add_zero, Finset.sum_range_succ,
    Finset.sum_range_zero, iteratedDeriv_succ, iteratedDeriv_zero, hstat,
    smul_eq_mul, add_sub_cancel] at hT
  dsimp only [B]
  norm_num [Nat.factorial] at hT
  linarith only [hT]

/-- The first loss of stability is a quadratic minimum of t. The equality,
positivity, and analyticity hold on a common two-sided neighborhood of e. -/
theorem exists_first_stationary_analytic_factorization {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    let q := scalarSpectralSq g k x y
    let t := scalarSpectral g k x y
    ∃ e, IsLeast {w | 0 < w ∧ deriv q w = 0} e ∧
      IsLeast {w | 0 < w ∧ ¬(branchStability g k x y w).PosDef} e ∧
      ∃ B : ℝ → ℝ, B e = deriv (deriv t) e / 2 ∧
        ∀ᶠ w in 𝓝 e, AnalyticAt ℝ B w ∧ 0 < B w ∧ t w - t e = (w-e)^2 * B w := by
  intro q t
  obtain ⟨e,he,hJ,_,_⟩ := exists_first_stationary_nondegenerate_min hg hk hx hy
  have hstat : deriv t e = 0 := by
    rw [(scalarSpectral_hasDerivAt hg hk hx hy he.1.1).deriv,he.1.2,zero_div]
  exact ⟨e,he,hJ,exists_analytic_quadratic_factor (scalarSpectral_analyticAt hg hk hx hy he.1.1)
    hstat (scalarSpectral_stationary_curvature hg hk hx hy he.1.1 he.1.2).2⟩

end Papers.arxiv_2612_50207.SphericalDesign
