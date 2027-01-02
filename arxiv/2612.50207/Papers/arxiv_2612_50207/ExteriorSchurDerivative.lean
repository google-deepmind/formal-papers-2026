/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurCoefficientPosDef
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Exterior derivative of the Schur complement at fixed penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter Set
open scoped Topology MatrixOrder
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

open scoped Matrix.Norms.L2Operator in
/-- The right-hand exterior derivative has a bounded operator-norm remainder after
subtracting its leading term, and a positive lower bound in the Löwner order. -/
def ExteriorSchurEstimate (S : ℝ → Two) (A : Two) (R : ℝ → Two) : Prop :=
  let E := fun x : ℝ ↦ R (Real.sqrt x) + (Real.sqrt x/2) • deriv R (Real.sqrt x)
  let P := fun x : ℝ ↦ S (Real.sqrt x)
  Tendsto E (𝓝[>] 0) (𝓝 (R 0)) ∧ ∃ c > 0, ∃ K : ℝ, ∀ᶠ x in 𝓝[>] 0,
    HasDerivAt P ((1/(2*Real.sqrt x)) • A + E x) x ∧ ‖E x‖ ≤ K ∧
      (c/Real.sqrt x) • (1 : Two) ≤ deriv P x

open scoped Matrix.Norms.L2Operator in
private theorem eventually_opNorm_le {E : ℝ → Two} {M : Two}
    (h : Tendsto E (𝓝[>] 0) (𝓝 M)) : ∃ K : ℝ, ∀ᶠ x in 𝓝[>] 0, ‖E x‖ ≤ K := by
  exact ⟨‖M‖+1,(h.norm.eventually_lt_const (by linarith : ‖M‖ < ‖M‖+1)).mono fun _ hx ↦ hx.le⟩

-- The two principal minors suffice for this real symmetric matrix.
private theorem two_psd {M : Two} (hs : M 1 0 = M 0 1) (ha : 0 < M 0 0) (hd : 0 < M.det) :
    M.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hs]
  intro z
  simp [mulVec,dotProduct,Fin.sum_univ_two,hs]
  rw [det_fin_two,hs] at hd
  apply nonneg_of_mul_nonneg_right (a := M 0 0) _ ha
  nlinarith only [sq_nonneg (M 0 0*z 0+M 0 1*z 1), mul_nonneg hd.le (sq_nonneg (z 1))]

-- Positive principal minors persist both under a small shift by bI and along the path.
private theorem signed_lower_bound {M : ℝ → Two} {A : Two} (hA : A.PosDef)
    (hm : Tendsto M (𝓝 0) (𝓝 A)) (hs : ∀ᶠ h in 𝓝 0, M h 1 0 = M h 0 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ h in 𝓝 0, b • (1 : Two) ≤ M h := by
  have minors {f : ℝ → Two} {l : Filter ℝ} {N : Two} (hf : Tendsto f l (𝓝 N))
      (ha : 0 < N 0 0) (hd : 0 < N.det) :
      ∀ᶠ z in l, 0 < f z 0 0 ∧ 0 < (f z).det :=
    (((continuous_id.matrix_elem (0 : Fin 2) (0 : Fin 2)).continuousAt.tendsto.comp hf
      ).eventually_const_lt ha).and
      ((continuous_id.matrix_det.continuousAt.tendsto.comp hf).eventually_const_lt hd)
  have shift : Tendsto (fun b : ℝ ↦ A-b • (1 : Two)) (𝓝[>] 0) (𝓝 A) := by
    have hc : Continuous (fun b : ℝ ↦ A-b • (1 : Two)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have pos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,h1,h2⟩ := (pos.and (minors shift hA.diag_pos hA.det_pos)).exists
  refine ⟨b,hb,?_⟩
  have hshift := hm.sub (tendsto_const_nhds (x := b • (1 : Two)))
  filter_upwards [minors hshift h1 h2, hs] with z hz hsym
  apply Matrix.le_iff.mpr
  exact two_psd (by simp [hsym]) hz.1 hz.2

open scoped Matrix.Norms.Elementwise in
/-- The signed Taylor expansion yields the exterior estimate, for any analytic symmetric
two-by-two path with positive definite derivative at zero. -/
theorem exteriorSchurEstimate_of_expansion {S R : ℝ → Two} {A : Two}
    (hA : A.PosDef) (ha : AnalyticAt ℝ S 0) (dA : HasDerivAt S A 0)
    (hsym : ∀ h, S h 1 0 = S h 0 1) (hr : AnalyticAt ℝ R 0)
    (ht : ∀ᶠ h in 𝓝 0, S h = S 0 + h • A + h^2 • R h) : ExteriorSchurEstimate S A R := by
  let E := fun x : ℝ ↦ R (Real.sqrt x) + (Real.sqrt x/2) • deriv R (Real.sqrt x)
  have root : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have remLim : Tendsto E (𝓝[>] 0) (𝓝 (R 0)) := by
    have h := (hr.continuousAt.tendsto.comp root).add
      ((root.div_const 2).smul (hr.deriv.continuousAt.tendsto.comp root))
    change Tendsto E (𝓝[>] 0) (𝓝 (R 0 + ((0 : ℝ)/2) • deriv R 0)) at h
    rw [zero_div, zero_smul, add_zero] at h
    exact h
  have dsym : ∀ᶠ h in 𝓝 0, deriv S h 1 0 = deriv S h 0 1 := by
    filter_upwards [ha.eventually_analyticAt] with h hh
    have d := hh.differentiableAt.hasDerivAt
    have d₁ := hasDerivAt_pi.mp (hasDerivAt_pi.mp d 1) 0
    have d₂ := hasDerivAt_pi.mp (hasDerivAt_pi.mp d 0) 1
    rw [show (fun z ↦ S z 1 0) = (fun z ↦ S z 0 1) from funext hsym] at d₁
    exact d₁.unique d₂
  have dlim : Tendsto (deriv S) (𝓝 0) (𝓝 A) := dA.deriv ▸ ha.deriv.continuousAt.tendsto
  obtain ⟨b,hb,hlower⟩ := signed_lower_bound hA dlim dsym
  obtain ⟨K,hK⟩ := eventually_opNorm_le remLim
  refine ⟨remLim,b/2,half_pos hb,K,?_⟩
  have localEq : S =ᶠ[𝓝 0] (fun h ↦ S 0 + h • A + h^2 • R h) := ht
  filter_upwards [self_mem_nhdsWithin, root.eventually localEq.eventuallyEq_nhds,
    root.eventually hr.eventually_analyticAt, root.eventually hlower, hK] with x hx he hrx hlow hk
  change 0 < x at hx
  let h := Real.sqrt x
  have hp : 0 < h := Real.sqrt_pos.mpr hx
  change AnalyticAt ℝ R h at hrx
  change S =ᶠ[𝓝 h] (fun a ↦ S 0 + a • A + a^2 • R a) at he
  have dsq : HasDerivAt (fun a : ℝ ↦ a^2) (2*h) h := by simpa using (hasDerivAt_id h).fun_pow 2
  have d : HasDerivAt S (A + (h^2 • deriv R h + (2*h) • R h)) h := by
    apply HasDerivAt.congr_of_eventuallyEq _ he
    have hd := (((hasDerivAt_id h).smul_const A).const_add (S 0)).fun_add
      (dsq.fun_smul hrx.differentiableAt.hasDerivAt)
    rw [one_smul] at hd
    exact hd
  have chain := d.scomp x (Real.hasDerivAt_sqrt hx.ne')
  have dP : HasDerivAt (fun z ↦ S (Real.sqrt z)) ((1/(2*h)) • A + E x) x := by
    apply chain.congr_deriv
    have h1 : 1/(2*h)*h^2 = h/2 := by field [hp.ne']
    have h2 : 1/(2*h)*(2*h) = 1 := by field [hp.ne']
    change (1/(2*h)) • (A + (h^2 • deriv R h + (2*h) • R h)) = _
    simp only [smul_add,smul_smul,h1,h2,one_smul]
    change _ = _ + (R h + (h/2) • deriv R h)
    abel
  refine ⟨dP,hk,?_⟩
  rw [show deriv (fun z ↦ S (Real.sqrt z)) x = (1/(2*h)) • deriv S h from
    ((d.differentiableAt.hasDerivAt).scomp x (Real.hasDerivAt_sqrt hx.ne')).deriv]
  have hlo := smul_le_smul_of_nonneg_left hlow (show 0 ≤ 1/(2*h) by positivity)
  rw [smul_smul] at hlo
  have coeff : 1/(2*h)*b = (b/2)/h := by ring
  rw [coeff] at hlo
  exact hlo

open scoped Matrix.Norms.Elementwise in
/-- At fixed positive aspect ratios and penalties the same signed inverse works for every
0 ≤ ρ < 1 in the exterior derivative estimate of Appendix A. -/
theorem exists_first_stationary_exterior_schur_estimate {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    let t := scalarSpectral g k x y
    let q := scalarSpectralSq g k x y
    let u := fun w ↦ scalarXi g x w / t w
    let v := fun w ↦ scalarXi k y w / t w
    ∃ e, IsLeast {w | 0 < w ∧ deriv q w = 0} e ∧
      ∃ B W : ℝ → ℝ, B e = deriv (deriv t) e / 2 ∧ 0 < B e ∧
        AnalyticAt ℝ W 0 ∧ W 0 = e ∧
        let H := fun w ↦ (e-w)*Real.sqrt (B w)
        let c := fun γ l : ℝ ↦ 1/(t e * Real.sqrt ((1+γ+l)^2-4*γ+4*l*e) * Real.sqrt (B e))
        let F := fun h ↦ dysonTraceMatrix (t e+h^2) (u (W h)) (v (W h))
        let Fe := dysonTraceMatrix (t e) (u e) (v e)
        let T := Fe * diagonal ![c g x,c k y] * Fe
        (∀ᶠ w in 𝓝 e, W (H w) = w) ∧
        (∀ᶠ h in 𝓝 0, H (W h) = h ∧ t (W h) = t e+h^2 ∧ (0 < h ↔ W h < e)) ∧
        ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
          let S := fun h ↦ !![g/u (W h), ρ*F h 0 1; ρ*F h 0 1, k/v (W h)]
          let A := T.hadamard !![1,ρ;ρ,1]
          A.PosDef ∧ ∃ R : ℝ → Two, AnalyticAt ℝ R 0 ∧
            (∀ᶠ h in 𝓝 0, S h = S 0 + h • A + h^2 • R h) ∧ ExteriorSchurEstimate S A R := by
  intro t q u v
  obtain ⟨e,he,B,W,hBe,hb,hW,h0,hl,hr,_,_,hs⟩ :=
    exists_first_stationary_posDef_schur_expansion hg hk hx hy
  refine ⟨e,he,B,W,hBe,hb,hW,h0,hl,hr,?_⟩
  intro ρ hρ hρ' S A
  obtain ⟨hA,aS,dS,R,aR,hTaylor⟩ := hs ρ hρ hρ'
  exact ⟨hA,R,aR,hTaylor,exteriorSchurEstimate_of_expansion hA aS dS (fun _ ↦ rfl) aR hTaylor⟩

end Papers.arxiv_2612_50207.SphericalDesign
