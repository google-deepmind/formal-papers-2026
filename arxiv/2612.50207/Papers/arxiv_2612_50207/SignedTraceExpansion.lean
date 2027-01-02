/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedEdgeCoordinate
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Expansions of the two scalar traces in the signed coordinate of Appendix A -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set
open scoped Topology ContDiff

/-- The trace ξ/t of either view has a negative derivative in the signed coordinate.
Taylor's theorem gives the remaining terms as h² times a real analytic function. -/
theorem scalar_trace_signed_expansion {γ l e b : ℝ} {t W : ℝ → ℝ}
    (hγ : 0 < γ) (hl : 0 < l) (he : 0 ≤ e) (hb : 0 < b)
    (ht : AnalyticAt ℝ t e) (htpos : 0 < t e) (ht' : deriv t e = 0)
    (hW : AnalyticAt ℝ W 0) (hzero : W 0 = e) (hW' : deriv W 0 = -1 / Real.sqrt b) :
    let m := fun w ↦ scalarXi γ l w / t w
    let c := 1 / (t e * Real.sqrt ((1+γ+l)^2-4*γ+4*l*e) * Real.sqrt b)
    0 < c ∧ HasDerivAt (fun h ↦ m (W h)) (-c) 0 ∧
      ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ᶠ h in 𝓝 0, m (W h) = m e - c*h + h^2*R h := by
  intro m c
  have hd := (scalar_root_spec hγ hl he).1
  have hD := Real.sqrt_pos.mpr hd
  have hS := Real.sqrt_pos.mpr hb
  have hxi : ContDiffAt ℝ ω (scalarXi γ l) e := by
    unfold scalarXi SphericalPath.z
    fun_prop (disch := positivity)
  have hm : AnalyticAt ℝ m e := hxi.analyticAt.fun_div ht htpos.ne'
  have ha : AnalyticAt ℝ (fun h ↦ m (W h)) 0 := hm.fun_comp_of_eq hW hzero
  have dm := (scalarXi_hasDerivAt hγ hl he).fun_div ht.differentiableAt.hasDerivAt htpos.ne'
  have d : HasDerivAt (fun h ↦ m (W h)) (-c) 0 := by
    apply (dm.comp_of_eq 0 hW.differentiableAt.hasDerivAt hzero.symm).congr_deriv
    rw [ht', hW']
    dsimp only [c]
    field [htpos.ne', hD.ne', hS.ne']
  obtain ⟨R,hR,hTaylor⟩ := ha.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨one_div_pos.mpr (mul_pos (mul_pos htpos hD) hS),d,R,hR,?_⟩
  filter_upwards [hTaylor] with h hh
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_succ,
    iteratedDeriv_zero, d.deriv, hzero, smul_eq_mul] at hh
  norm_num [Nat.factorial] at hh
  linarith only [hh]

/-- At fixed positive penalties the same local inverse gives both trace expansions.
The coefficient ratio is Dₓ/Dᵧ, where D is the positive square root of the discriminant. -/
theorem exists_first_stationary_trace_expansions {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    let t := scalarSpectral g k x y
    let q := scalarSpectralSq g k x y
    let u := fun w ↦ scalarXi g x w / t w
    let v := fun w ↦ scalarXi k y w / t w
    ∃ e, IsLeast {w | 0 < w ∧ deriv q w = 0} e ∧
      ∃ B W : ℝ → ℝ, B e = deriv (deriv t) e / 2 ∧ 0 < B e ∧
        AnalyticAt ℝ W 0 ∧ W 0 = e ∧ deriv W 0 = -1 / Real.sqrt (B e) ∧
        let H := fun w ↦ (e-w) * Real.sqrt (B w)
        let D := fun γ l : ℝ ↦ Real.sqrt ((1+γ+l)^2-4*γ+4*l*e)
        let c := fun γ l ↦ 1 / (t e * D γ l * Real.sqrt (B e))
        (∀ᶠ w in 𝓝 e, W (H w) = w) ∧ 0 < c g x ∧ 0 < c k y ∧
        c k y = D g x / D k y * c g x ∧
        HasDerivAt (fun h ↦ u (W h)) (-c g x) 0 ∧ HasDerivAt (fun h ↦ v (W h)) (-c k y) 0 ∧
        ∃ Rₓ Rᵧ : ℝ → ℝ, AnalyticAt ℝ Rₓ 0 ∧ AnalyticAt ℝ Rᵧ 0 ∧
          ∀ᶠ h in 𝓝 0, H (W h) = h ∧ t (W h) = t e + h^2 ∧ (0 < h ↔ W h < e) ∧
            u (W h) = u e - c g x*h + h^2*Rₓ h ∧ v (W h) = v e - c k y*h + h^2*Rᵧ h := by
  intro t q u v
  obtain ⟨e,he,_,B,hBe,hlocal,W,hW,hzero,hW',hleft,hright⟩ :=
    exists_first_stationary_analytic_inverse hg hk hx hy
  have hb := hlocal.self_of_nhds.2.1
  have ht := scalarSpectral_analyticAt hg hk hx hy he.1.1
  have hp : 0 < t e := (scalar_dyson_solution hg hk hx hy he.1.1).1
  have dt : deriv t e = 0 := by
    rw [(scalarSpectral_hasDerivAt hg hk hx hy he.1.1).deriv, he.1.2, zero_div]
  obtain ⟨hcx,du,Rₓ,hRx,hux⟩ :=
    scalar_trace_signed_expansion hg hx he.1.1.le hb ht hp dt hW hzero hW'
  obtain ⟨hcy,dv,Rᵧ,hRy,hvy⟩ :=
    scalar_trace_signed_expansion hk hy he.1.1.le hb ht hp dt hW hzero hW'
  refine ⟨e,he,B,W,hBe,hb,hW,hzero,hW',hleft,hcx,hcy,?_,du,dv,Rₓ,Rᵧ,hRx,hRy,?_⟩
  · have hDx := Real.sqrt_pos.mpr (scalar_root_spec hg hx he.1.1.le).1
    have hDy := Real.sqrt_pos.mpr (scalar_root_spec hk hy he.1.1.le).1
    have hS := Real.sqrt_pos.mpr hb
    have ratio (a dx dy s : ℝ) (ha : a ≠ 0) (hx' : dx ≠ 0) (hy' : dy ≠ 0) (hs : s ≠ 0) :
        1/(a*dy*s) = dx/dy * (1/(a*dx*s)) := by field
    exact ratio _ _ _ _ hp.ne' hDx.ne' hDy.ne' hS.ne'
  · filter_upwards [hright,hux,hvy] with h hi hu hv
    exact ⟨hi.1,hi.2.1,hi.2.2,hu,hv⟩

end Papers.arxiv_2612_50207.SphericalDesign
