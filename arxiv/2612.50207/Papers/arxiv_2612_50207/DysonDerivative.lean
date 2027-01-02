/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DysonStability
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Differentiating the bulk Dyson equations along the scalar branch -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The inverse K=(I+UEₜ)⁻¹, which is regular also at t=1 when its determinant is nonzero. -/
noncomputable def dysonK (t u v : ℝ) : Two :=
  (1 + diagonal ![u,v] * dysonCoefficient t)⁻¹

/-- The coefficient of the spectral derivative in each differentiated Dyson equation. -/
noncomputable def dysonZeta (x y t u v : ℝ) (i : Fin 2) : ℝ :=
  ![x,y] i + ((dysonK t u v)ᵀ * dysonK t u v) i i

private theorem k_entries (t u v : ℝ) :
    dysonK t u v = (dysonDenom t u v)⁻¹ • !![1+v*t,u; v,1+u*t] := by
  unfold dysonK
  rw [inv_def,det_dysonDenominator,Ring.inverse_eq_inv,adjugate_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dysonCoefficient,diagonal_mul]

private theorem weighted_entry (F : Two) (a b : ℝ) (i j : Fin 2) :
    (F * diagonal ![a,b] * F) i j = F i 0*a*F 0 j + F i 1*b*F 1 j := by
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  simp only [mul_diagonal]
  rfl

/-- Entrywise total derivative of the trace matrix along any regular differentiable path.
The two terms are KᵀK t′ and −F diag(u′,v′) F. -/
theorem dysonTraceMatrix_path_derivative {t u v : ℝ → ℝ} {s dt du dv : ℝ}
    (ht : HasDerivAt t dt s) (hu : HasDerivAt u du s) (hv : HasDerivAt v dv s)
    (hD : dysonDenom (t s) (u s) (v s) ≠ 0) (i j : Fin 2) :
    let K := dysonK (t s) (u s) (v s)
    let F := dysonTraceMatrix (t s) (u s) (v s)
    HasDerivAt (fun a ↦ dysonTraceMatrix (t a) (u a) (v a) i j)
      ((Kᵀ*K) i j * dt - (F * diagonal ![du,dv] * F) i j) s := by
  let D := fun a ↦ dysonDenom (t a) (u a) (v a)
  have hT := (ht.fun_pow 2).sub_const 1
  have hd := ((ht.fun_mul (hu.fun_add hv)).const_add 1).fun_add ((hT.fun_mul hu).fun_mul hv)
  change HasDerivAt D _ s at hd
  have he : ∀ᶠ a in 𝓝 s, D a ≠ 0 := hd.continuousAt.eventually_ne hD
  have hnum₁ := ht.fun_add (hT.fun_mul hv)
  have hnum₂ := ht.fun_add (hT.fun_mul hu)
  have hoff := hasDerivAt_const s (-1 : ℝ)
  dsimp only
  rw [weighted_entry,k_entries,dysonTraceMatrix_entries hD]
  fin_cases i <;> fin_cases j
  on_goal 4 => apply ((hnum₂.fun_div hd hD).congr_of_eventuallyEq ?_).congr_deriv
  on_goal 3 => apply ((hoff.fun_div hd hD).congr_of_eventuallyEq ?_).congr_deriv
  on_goal 2 => apply ((hoff.fun_div hd hD).congr_of_eventuallyEq ?_).congr_deriv
  on_goal 1 => apply ((hnum₁.fun_div hd hD).congr_of_eventuallyEq ?_).congr_deriv
  all_goals try
    filter_upwards [he] with a ha
    rw [dysonTraceMatrix_entries ha]
    rfl
  all_goals
    simp [Matrix.mul_apply,Fin.sum_univ_two,D]
    field_simp
    try unfold dysonDenom
    ring

/-- Equation (performance-eta) at fixed u,v, including regular t=1. -/
theorem dysonTraceMatrix_spectral_derivative {t u v : ℝ} (hD : dysonDenom t u v ≠ 0) :
    HasDerivAt (fun a ↦ dysonTraceMatrix a u v) ((dysonK t u v)ᵀ*dysonK t u v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa [weighted_entry] using dysonTraceMatrix_path_derivative (hasDerivAt_id t)
    (hasDerivAt_const t u) (hasDerivAt_const t v) hD i j

/-- Each ζⱼ is strictly positive for positive penalties, since the Gram diagonal
is a sum of squares. -/
theorem dysonZeta_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t u v : ℝ) (i : Fin 2) :
    0 < dysonZeta x y t u v i := by
  unfold dysonZeta
  apply add_pos_of_pos_of_nonneg
  · fin_cases i <;> assumption
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (dysonK t u v j i)

/-- Equation (performance-stability-derivative) for a differentiable local solution. -/
theorem bulkDyson_path_derivative {g k x y : ℝ} {t u v : ℝ → ℝ} {s dt du dv : ℝ}
    (ht : HasDerivAt t dt s) (hu : HasDerivAt u du s) (hv : HasDerivAt v dv s)
    (hu₀ : u s ≠ 0) (hv₀ : v s ≠ 0) (hD : dysonDenom (t s) (u s) (v s) ≠ 0)
    (h : ∀ᶠ a in 𝓝 s, BulkDysonEquations g k x y (t a) (u a) (v a)) :
    dysonStability g k (t s) (u s) (v s) *ᵥ ![du,dv] =
      fun i ↦ -dysonZeta x y (t s) (u s) (v s) i * dt := by
  let F := dysonTraceMatrix (t s) (u s) (v s)
  have hsym : F 1 0 = F 0 1 := by
    dsimp only [F]
    rw [dysonTraceMatrix_entries hD]
    rfl
  have dx := ((ht.mul_const x).fun_add (dysonTraceMatrix_path_derivative ht hu hv hD 0 0))
  have dy := ((ht.mul_const y).fun_add (dysonTraceMatrix_path_derivative ht hu hv hD 1 1))
  have ex := ((hasDerivAt_const s g).fun_div hu hu₀).unique
    (dx.congr_of_eventuallyEq (h.mono fun _ hₐ ↦ hₐ.first))
  have ey := ((hasDerivAt_const s k).fun_div hv hv₀).unique
    (dy.congr_of_eventuallyEq (h.mono fun _ hₐ ↦ hₐ.second))
  dsimp only [F] at hsym
  simp only [weighted_entry,zero_mul,zero_sub,hsym] at ex ey
  ext i
  fin_cases i <;> simp [dysonStability,dysonZeta,mulVec,dotProduct,Fin.sum_univ_two,hsym]
  · linear_combination -ex
  · linear_combination -ey

/-- Positive spectral parameter on the scalar branch of Appendix A. -/
noncomputable def scalarSpectral (g k x y w : ℝ) :=
  Real.sqrt (scalarSpectralSq g k x y w)

/-- Derivative of t=√q on the positive scalar branch; q is differentiable there. -/
theorem scalarSpectral_hasDerivAt {g k x y w : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    HasDerivAt (scalarSpectral g k x y)
      (deriv (scalarSpectralSq g k x y) w / (2*scalarSpectral g k x y w)) w := by
  have hz {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) :
      DifferentiableAt ℝ (SphericalPath.z γ l) w := by
    have hdisc := (scalar_root_spec hγ hl hw.le).1
    unfold SphericalPath.z
    fun_prop (disch := positivity)
  have hx' := hz hg hx
  have hy' := hz hk hy
  have hq : DifferentiableAt ℝ (scalarSpectralSq g k x y) w := by
    unfold scalarSpectralSq
    fun_prop (disch := positivity)
  exact hq.hasDerivAt.sqrt (Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy hw).1).ne'

/-- At a stationary point on the positive scalar branch the trace derivatives are
strictly positive and span the kernel of J. In particular det J=0. -/
theorem scalar_stationary_stability {g k x y w : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (hstat : deriv (scalarSpectralSq g k x y) w = 0) :
    let t := scalarSpectral g k x y
    let u := fun a ↦ scalarXi g x a / t a
    let v := fun a ↦ scalarXi k y a / t a
    let J := dysonStability g k (t w) (u w) (v w)
    let b := ![deriv u w,deriv v w]
    0 < deriv u w ∧ 0 < deriv v w ∧ J *ᵥ b = 0 ∧ J.det = 0 ∧
      ∀ z, J *ᵥ z = 0 ↔ ∃ c : ℝ, z = c • b := by
  intro t u v J b
  have ht' := scalarSpectral_hasDerivAt hg hk hx hy hw
  rw [hstat,zero_div] at ht'
  change HasDerivAt t 0 w at ht'
  obtain ⟨ht,hu,hv,_,hp⟩ := scalar_dyson_solution hg hk hx hy hw
  change 0 < t w at ht
  have hD : dysonDenom (t w) (u w) (v w) ≠ 0 := by
    intro hz
    exact hw.ne' (by rw [← hp]; change u w*v w/dysonDenom (t w) (u w) (v w) = 0; simp [hz])
  have trace_derivative {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) :
      HasDerivAt (fun a ↦ scalarXi γ l a / t a)
        ((1/Real.sqrt ((1+γ+l)^2-4*γ+4*l*w))/t w) w := by
    have hd := (scalarXi_hasDerivAt hγ hl hw.le).fun_div ht' ht.ne'
    apply hd.congr_deriv
    simp only [mul_zero,sub_zero]
    exact (show ∀ (c a : ℝ), a ≠ 0 → c*a/a^2 = c/a by intros; field_simp) _ _ ht.ne'
  have dx := trace_derivative hg hx
  have dy := trace_derivative hk hy
  have pos {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) :
      0 < (1/Real.sqrt ((1+γ+l)^2-4*γ+4*l*w))/t w :=
    div_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (scalar_root_spec hγ hl hw.le).1)) ht
  have he : ∀ᶠ a in 𝓝 w, BulkDysonEquations g k x y (t a) (u a) (v a) := by
    filter_upwards [lt_mem_nhds hw] with a ha
    exact (scalar_dyson_solution hg hk hx hy ha).2.2.2.1
  have heq := bulkDyson_path_derivative ht' dx dy hu.ne' hv.ne' hD he
  change HasDerivAt u _ w at dx
  change HasDerivAt v _ w at dy
  have hker : J *ᵥ b = 0 := by
    dsimp only [b]
    rw [dx.deriv,dy.deriv]
    exact heq.trans (funext fun _ ↦ mul_zero _)
  have hb : 0 < b 0 := by change 0 < deriv u w; rw [dx.deriv]; exact pos hg hx
  refine ⟨hb,dy.deriv.symm ▸ pos hk hy,hker,?_,?_⟩
  · by_contra hn
    exact hb.ne' (congrFun (eq_zero_of_mulVec_eq_zero hn hker) 0)
  have hrow : J 0 1 ≠ 0 := by
    simp [J,dysonStability,dysonTraceMatrix_entries hD,hD]
  intro z
  constructor
  · intro hz
    have h₁ := congrFun hker 0
    have h₂ := congrFun hz 0
    change (J *ᵥ b) 0 = 0 at h₁
    have row (a : Fin 2 → ℝ) : (J *ᵥ a) 0 = J 0 0*a 0 + J 0 1*a 1 := by
      simp [mulVec,dotProduct,Fin.sum_univ_two]
    change (J *ᵥ z) 0 = 0 at h₂
    rw [row] at h₁ h₂
    refine ⟨z 0/b 0,?_⟩
    ext i
    fin_cases i
    · change z 0 = z 0/b 0*b 0
      rw [div_mul_cancel₀ _ hb.ne']
    · change z 1 = z 0/b 0*b 1
      have hcross : J 0 1 * (z 1*b 0-z 0*b 1) = 0 := by
        linear_combination b 0*h₂ - z 0*h₁
      calc z 1 = (z 0*b 1)/b 0 := (eq_div_iff hb.ne').mpr
             (sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left hrow))
        _ = _ := by ring
  · rintro ⟨c,rfl⟩
    rw [mulVec_smul,hker,smul_zero]

end Papers.arxiv_2612_50207.SphericalDesign
