/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.AnalyticFold
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The local inverse of the signed square-root coordinate in Appendix A -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set
open scoped Topology

/-- A positive analytic quadratic factor gives an analytic inverse on both sides of zero.
The sign of the coordinate puts the points to the left of e on the positive side. -/
theorem exists_analytic_inverse_of_quadratic_factor {t B : ℝ → ℝ} {e : ℝ}
    (hB : AnalyticAt ℝ B e) (hpos : 0 < B e)
    (hfactor : ∀ᶠ w in 𝓝 e, t w - t e = (w-e)^2 * B w) :
    let H := fun w ↦ (e-w) * Real.sqrt (B w)
    ∃ W : ℝ → ℝ, AnalyticAt ℝ W 0 ∧ W 0 = e ∧ deriv W 0 = -1 / Real.sqrt (B e) ∧
      (∀ᶠ w in 𝓝 e, W (H w) = w) ∧ (∀ᶠ h in 𝓝 0,
        H (W h) = h ∧ t (W h) = t e + h^2 ∧ (0 < h ↔ W h < e)) := by
  intro H
  have hs : AnalyticAt ℝ (fun w ↦ Real.sqrt (B w)) e :=
    (hB.contDiffAt.sqrt hpos.ne').analyticAt
  have ha : AnalyticAt ℝ H e :=
    (show AnalyticAt ℝ (fun w : ℝ ↦ e-w) e by fun_prop).fun_mul hs
  have hz : H e = 0 := by simp [H]
  have hd : deriv H e = -Real.sqrt (B e) := by
    simpa [H] using (((hasDerivAt_id e).const_sub e).fun_mul hs.differentiableAt.hasDerivAt).deriv
  have hne : deriv H e ≠ 0 := hd ▸ neg_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  let W := ha.hasStrictDerivAt.localInverse H (deriv H e) e hne
  have hW : AnalyticAt ℝ W 0 := by
    simpa only [hz] using ha.analyticAt_localInverse hne
  have hleft : ∀ᶠ w in 𝓝 e, W (H w) = w := ha.hasStrictDerivAt.eventually_left_inverse hne
  have hright : ∀ᶠ h in 𝓝 0, H (W h) = h := by
    simpa only [hz] using ha.hasStrictDerivAt.eventually_right_inverse hne
  have hzero : W 0 = e := by simpa only [hz] using hleft.self_of_nhds
  have hderiv : deriv W 0 = -1 / Real.sqrt (B e) := by
    have h := (ha.hasStrictDerivAt.to_localInverse hne).hasDerivAt.deriv
    change deriv W (H e) = (deriv H e)⁻¹ at h
    rw [hz, hd, inv_neg] at h
    simpa only [neg_div, one_div] using h
  have hlim : Tendsto W (𝓝 0) (𝓝 e) := by simpa only [hzero] using hW.continuousAt.tendsto
  have hnear : ∀ᶠ w in 𝓝 e, 0 < B w := hB.continuousAt.eventually (lt_mem_nhds hpos)
  refine ⟨W,hW,hzero,hderiv,hleft,?_⟩
  filter_upwards [hright,hlim.eventually hfactor,hlim.eventually hnear] with h hinv hfac hb
  have hsquare : h^2 = (W h-e)^2 * B (W h) := calc
    h^2 = (H (W h))^2 := congrArg (fun a : ℝ ↦ a^2) hinv.symm
    _ = (W h-e)^2 * B (W h) := by
      dsimp only [H]
      rw [mul_pow, Real.sq_sqrt hb.le]
      ring
  refine ⟨hinv,by linarith only [hfac,hsquare],?_⟩
  calc 0 < h ↔ 0 < (e-W h) * Real.sqrt (B (W h)) := (congrArg (fun a : ℝ ↦ 0 < a) hinv.symm).to_iff
       _ ↔ W h < e := (mul_pos_iff_of_pos_right (Real.sqrt_pos.mpr hb)).trans sub_pos

/-- The signed coordinate at the first positive stationary point has a two-sided analytic
inverse. For positive h near zero it selects the side w<wₑ of the scalar branch. -/
theorem exists_first_stationary_analytic_inverse {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    let q := scalarSpectralSq g k x y
    let t := scalarSpectral g k x y
    ∃ e, IsLeast {w | 0 < w ∧ deriv q w = 0} e ∧
      IsLeast {w | 0 < w ∧ ¬(branchStability g k x y w).PosDef} e ∧
      ∃ B : ℝ → ℝ, B e = deriv (deriv t) e / 2 ∧
        (∀ᶠ w in 𝓝 e, AnalyticAt ℝ B w ∧ 0 < B w ∧ t w - t e = (w-e)^2 * B w) ∧
        let H := fun w ↦ (e-w) * Real.sqrt (B w)
        ∃ W : ℝ → ℝ, AnalyticAt ℝ W 0 ∧ W 0 = e ∧ deriv W 0 = -1 / Real.sqrt (B e) ∧
          (∀ᶠ w in 𝓝 e, W (H w) = w) ∧ (∀ᶠ h in 𝓝 0,
            H (W h) = h ∧ t (W h) = t e + h^2 ∧ (0 < h ↔ W h < e)) := by
  intro q t
  obtain ⟨e,he,hJ,B,hBe,hlocal⟩ := exists_first_stationary_analytic_factorization hg hk hx hy
  have h := hlocal.self_of_nhds
  exact ⟨e,he,hJ,B,hBe,hlocal,exists_analytic_inverse_of_quadratic_factor h.1 h.2.1
    (hlocal.mono fun _ hw ↦ hw.2.2)⟩

end Papers.arxiv_2612_50207.SphericalDesign
