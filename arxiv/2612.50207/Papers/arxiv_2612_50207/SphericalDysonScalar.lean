/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalDysonSchur
public import Papers.arxiv_2612_50207.SphericalSchurDeterminant
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Scalar coordinates for the two bulk Dyson equations in Appendix A -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open SphericalPath

/-- The scaled marginal trace ξ=(γ−z)/λ for the smaller quadratic root. -/
noncomputable def scalarXi (γ l w : ℝ) : ℝ := (γ - z γ l w)/l

/-- The squared spectral parameter q(w) in the scalar equations. -/
noncomputable def scalarSpectralSq (g k x y w : ℝ) : ℝ :=
  (w + z g x w)*(w + z k y w)/(w*(1+w))

/-- The smaller root obeys the marginal equation and lies strictly below both 1 and γ.
The discriminant is positive even at w=0. -/
theorem scalar_root_spec {γ l w : ℝ} (hg : 0 < γ) (hl : 0 < l) (hw : 0 ≤ w) :
    0 < (1+γ+l)^2 - 4*γ + 4*l*w ∧ z γ l w < min 1 γ ∧
    l*(w+z γ l w) = (γ-z γ l w)*(1-z γ l w) := by
  let a := 1+γ+l
  let d := a^2 - 4*γ + 4*l*w
  have h₁ : (a-2)^2 < d := by
    dsimp [a,d]
    nlinarith [mul_nonneg hl.le hw]
  have hγ : (a-2*γ)^2 < d := by
    dsimp [a,d]
    nlinarith [mul_pos hl hg, mul_nonneg hl.le hw]
  have hd := (sq_nonneg _).trans_lt h₁
  change 0 < d ∧ (a-Real.sqrt d)/2 < min 1 γ ∧
    l*(w+(a-Real.sqrt d)/2) = (γ-(a-Real.sqrt d)/2)*(1-(a-Real.sqrt d)/2)
  refine ⟨hd,lt_min (by linarith only [Real.lt_sqrt_of_sq_lt h₁])
    (by linarith only [Real.lt_sqrt_of_sq_lt hγ]),?_⟩
  have hsq := Real.sq_sqrt hd.le
  dsimp only [d,a] at hsq ⊢
  nlinarith only [hsq]

/-- Both formulas for ξ in (performance-xi), including its positivity. -/
theorem scalarXi_spec {γ l w : ℝ} (hg : 0 < γ) (hl : 0 < l) (hw : 0 ≤ w) :
    0 < scalarXi γ l w ∧ scalarXi γ l w = (w+z γ l w)/(1-z γ l w) ∧
    (scalarXi γ l w - w)/(1+scalarXi γ l w) = z γ l w := by
  obtain ⟨_,hz,heq⟩ := scalar_root_spec hg hl hw
  obtain ⟨h₁,hγ⟩ := lt_min_iff.mp hz
  have hpos : 0 < scalarXi γ l w := div_pos (sub_pos.mpr hγ) hl
  have hprod : scalarXi γ l w * (1-z γ l w) = w+z γ l w := by
    unfold scalarXi
    field_simp
    linarith only [heq]
  refine ⟨hpos,(eq_div_iff (sub_pos.mpr h₁).ne').mpr hprod,?_⟩
  apply (div_eq_iff (by positivity : 1+scalarXi γ l w ≠ 0)).mpr
  linarith only [hprod]

/-- The derivative in (performance-xi) is positive and equals the inverse square root
of the quadratic discriminant. The derivative at zero is also a two-sided derivative. -/
theorem scalarXi_hasDerivAt {γ l w : ℝ} (hg : 0 < γ) (hl : 0 < l) (hw : 0 ≤ w) :
    HasDerivAt (scalarXi γ l) (1 / Real.sqrt ((1+γ+l)^2-4*γ+4*l*w)) w := by
  let d := fun s : ℝ ↦ (1+γ+l)^2-4*γ+4*l*s
  have hd : 0 < d w := (scalar_root_spec hg hl hw).1
  have hlin : HasDerivAt d (4*l) w := by
    simpa [d] using (((hasDerivAt_id w).const_mul (4*l)).const_add ((1+γ+l)^2-4*γ))
  have hroot := (hlin.sqrt hd.ne').const_sub (1+γ+l)
  have h := (((hroot.div_const 2).const_sub γ).div_const l)
  change HasDerivAt (scalarXi γ l) (-(-(4*l/(2*Real.sqrt (d w)))/2)/l) w at h
  have he (s : ℝ) (hs : s ≠ 0) : -(-(4*l/(2*s))/2)/l = 1/s := by
    first | (field_simp; done) | (field_simp; ring)
  rw [he _ (Real.sqrt_pos.mpr hd).ne'] at h
  exact h

theorem marginal_iff {γ l w a : ℝ} (hg : 0 < γ) (hl : 0 < l)
    (hw : 0 ≤ w) (ha : 0 < a) :
    γ = l*a + (a-w)/(1+a) ↔ a = scalarXi γ l w := by
  let f := fun b : ℝ ↦ l*b + (b-w)/(1+b)
  have hf : StrictMonoOn f (Set.Ioi 0) := by
    intro b hb c hc hbc
    change 0 < b at hb
    change 0 < c at hc
    apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hbc hl)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hbc.le) (show 0 ≤ 1+w by linarith)]
  obtain ⟨hpos,_,hz⟩ := scalarXi_spec hg hl hw
  have hfix : γ = f (scalarXi γ l w) := by
    dsimp only [f]
    rw [hz]
    unfold scalarXi
    field_simp
    ring
  exact ⟨fun heq ↦ hf.injOn ha hpos (heq.symm.trans hfix),
    fun heq ↦ heq ▸ hfix⟩

theorem scaled_diagonal {t u v : ℝ} (h₁ : 1+t*u ≠ 0)
    (hD : dysonDenom t u v ≠ 0) :
    u*((t+(t^2-1)*v)/dysonDenom t u v) = (t*u-dysonParameter t u v)/(1+t*u) := by
  apply (eq_div_iff h₁).mpr
  unfold dysonParameter
  field_simp
  unfold dysonDenom
  ring

theorem dyson_iff_marginals {g k x y t u v w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hD : dysonDenom t u v ≠ 0) (hp : dysonParameter t u v = w) :
    BulkDysonEquations g k x y t u v ↔
    t*u = scalarXi g x w ∧ t*v = scalarXi k y w := by
  have hswap : dysonDenom t v u = dysonDenom t u v := by unfold dysonDenom; ring
  have hparam : dysonParameter t v u = w := by
    rwa [dysonParameter,hswap,mul_comm v u,← dysonParameter]
  have huF : u * dysonTraceMatrix t u v 0 0 = (t*u-w)/(1+t*u) := by
    rw [dysonTraceMatrix_entries hD,← hp]
    exact scaled_diagonal (by positivity) hD
  have hvF : v * dysonTraceMatrix t u v 1 1 = (t*v-w)/(1+t*v) := by
    rw [dysonTraceMatrix_entries hD,← hparam,← hswap]
    exact scaled_diagonal (by positivity) (hswap ▸ hD)
  rw [← marginal_iff hg hx hw.le (mul_pos ht hu),← marginal_iff hk hy hw.le (mul_pos ht hv),
    ← huF,← hvF]
  constructor
  · intro h
    constructor
    · linear_combination (div_eq_iff hu.ne').mp h.first
    · linear_combination (div_eq_iff hv.ne').mp h.second
  · rintro ⟨h₁,h₂⟩
    constructor
    · apply (div_eq_iff hu.ne').mpr
      linear_combination h₁
    · apply (div_eq_iff hv.ne').mpr
      linear_combination h₂

theorem w_add_root {g l w a : ℝ} (hg : 0 < g) (hl : 0 < l) (hw : 0 ≤ w)
    (ha : a = scalarXi g l w) : w+z g l w = a*(1+w)/(1+a) := by
  subst a
  obtain ⟨hpos,_,hz⟩ := scalarXi_spec hg hl hw
  have hne : 1+scalarXi g l w ≠ 0 := by positivity
  apply (eq_div_iff hne).mpr
  linear_combination - (div_eq_iff hne).mp hz

theorem spectral_iff_parameter {g k x y t u v w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ha : t*u = scalarXi g x w) (hb : t*v = scalarXi k y w) :
    t^2 = scalarSpectralSq g k x y w ↔ u*v = w*dysonDenom t u v := by
  unfold scalarSpectralSq
  rw [w_add_root hg hx hw.le ha,w_add_root hk hy hw.le hb]
  have hq : t^2 = (t*u*(1+w)/(1+t*u))*(t*v*(1+w)/(1+t*v))/(w*(1+w)) ↔
      t^2*(w*(1+t*u)*(1+t*v)) = t*u*(t*v)*(1+w) := by
    rw [show (t*u*(1+w)/(1+t*u))*(t*v*(1+w)/(1+t*v))/(w*(1+w)) =
        t*u*(t*v)*(1+w)/(w*(1+t*u)*(1+t*v)) by field_simp]
    exact eq_div_iff (by positivity)
  rw [hq]
  unfold dysonDenom
  constructor
  · intro h
    have hz : t^2 * (u*v - w*(1+t*(u+v)+(t^2-1)*u*v)) = 0 := by
      linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ht.ne'))
  · intro h
    linear_combination -(t^2)*h

/-- The two Dyson equations with w=uv/𝒟 are equivalent to the explicit scalar
equations at positive t,u,v,w. The converse also establishes regularity of 𝒟. -/
theorem bulkDyson_iff_scalar {g k x y t u v w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (BulkDysonEquations g k x y t u v ∧ dysonParameter t u v = w) ↔
    (t^2 = scalarSpectralSq g k x y w ∧ t*u = scalarXi g x w ∧ t*v = scalarXi k y w) := by
  constructor
  · rintro ⟨h,hp⟩
    have hD : dysonDenom t u v ≠ 0 := by
      intro he
      simp [dysonParameter,he] at hp
      linarith
    obtain ⟨ha,hb⟩ := (dyson_iff_marginals hg hk hx hy ht hu hv hw hD hp).mp h
    exact ⟨(spectral_iff_parameter hg hk hx hy ht hu hv hw ha hb).mpr
      ((div_eq_iff hD).mp hp),ha,hb⟩
  · rintro ⟨hq,ha,hb⟩
    have he := (spectral_iff_parameter hg hk hx hy ht hu hv hw ha hb).mp hq
    have hD : dysonDenom t u v ≠ 0 := by
      intro hzero
      rw [hzero,mul_zero] at he
      exact (mul_ne_zero hu.ne' hv.ne') he
    have hp : dysonParameter t u v = w := (div_eq_iff hD).mpr he
    exact ⟨(dyson_iff_marginals hg hk hx hy ht hu hv hw hD hp).mpr ⟨ha,hb⟩,hp⟩

/-- Starting at any positive scalar parameter gives an actual positive solution
of the deterministic equations, with the original value of w recovered. -/
theorem scalar_dyson_solution {g k x y w : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    let t := Real.sqrt (scalarSpectralSq g k x y w)
    let u := scalarXi g x w / t
    let v := scalarXi k y w / t
    0 < t ∧ 0 < u ∧ 0 < v ∧ BulkDysonEquations g k x y t u v ∧ dysonParameter t u v = w := by
  intro t u v
  have hpos {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) : 0 < w+z γ l w := by
    rw [w_add_root hγ hl hw.le rfl]
    have h := (scalarXi_spec hγ hl hw.le).1
    positivity
  have hq : 0 < scalarSpectralSq g k x y w :=
    div_pos (mul_pos (hpos hg hx) (hpos hk hy)) (by positivity)
  have ht : 0 < t := Real.sqrt_pos.mpr hq
  have hu : 0 < u := div_pos (scalarXi_spec hg hx hw.le).1 ht
  have hv : 0 < v := div_pos (scalarXi_spec hk hy hw.le).1 ht
  exact ⟨ht,hu,hv,(bulkDyson_iff_scalar hg hk hx hy ht hu hv hw).mpr
    ⟨Real.sq_sqrt hq.le,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne'⟩⟩

/-- The trace formula for the critical squared correlation agrees with the scalar
formula (performance-functions) at every positive solution. -/
theorem BulkDysonEquations.critical_eq_scalar {g k x y t u v w : ℝ}
    (h : BulkDysonEquations g k x y t u v) (hp : dysonParameter t u v = w)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    criticalSquaredCorrelation g k u v w =
      g*k*(1+w)/(w*(1-z g x w)*(1-z k y w)) := by
  obtain ⟨hq,ha,hb⟩ := (bulkDyson_iff_scalar hg hk hx hy ht hu hv hw).mp ⟨h,hp⟩
  have h₁ := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw.le).2.1).1
  have h₂ := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hk hy hw.le).2.1).1
  have hu' : u = (w+z g x w)/(1-z g x w)/t := (eq_div_iff ht.ne').mpr (by
    rw [mul_comm,ha,(scalarXi_spec hg hx hw.le).2.1])
  have hv' : v = (w+z k y w)/(1-z k y w)/t := (eq_div_iff ht.ne').mpr (by
    rw [mul_comm,hb,(scalarXi_spec hk hy hw.le).2.1])
  have he := (eq_div_iff (show w*(1+w) ≠ 0 by positivity)).mp hq
  have he' : (1+w)/(w*(1-z g x w)*(1-z k y w)) = u*v/w^2 := by
    rw [hu',hv']
    field_simp [hw.ne',h₁.ne',h₂.ne',ht.ne']
    linarith only [he]
  unfold criticalSquaredCorrelation
  calc g*k*u*v/w^2 = g*k*(u*v/w^2) := by ring
    _ = _ := by rw [← he']; ring

/-- The actual scales used by the spherical path certificate solve the Dyson equations
and give exactly the critical correlation used in its 290 interval checks. -/
theorem sphericalPath_dyson {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    let t := spectralValue a w
    let u := (schurScales a w).1
    let v := (schurScales a w).2
    0 < t ∧ 0 < u ∧ 0 < v ∧
    BulkDysonEquations (1/5) (3/5) (SphericalPath.penalty a).1 (SphericalPath.penalty a).2 t u v ∧
    dysonParameter t u v = w ∧
    criticalSquaredCorrelation (1/5) (3/5) u v w = criticalAt a w := by
  intro t u v
  have hx : 0 < (SphericalPath.penalty a).1 := by change 0 < a/5; positivity
  have hy : 0 < (SphericalPath.penalty a).2 := by change 0 < 3*a/5; positivity
  have hg : (0:ℝ) < 1/5 := by norm_num
  have hk : (0:ℝ) < 3/5 := by norm_num
  have hs := scalar_dyson_solution hg hk hx hy hw
  dsimp only at hs
  rw [(scalarXi_spec hg hx hw.le).2.1,(scalarXi_spec hk hy hw.le).2.1] at hs
  obtain ⟨ht,hu,hv,heq,hp⟩ : 0 < t ∧ 0 < u ∧ 0 < v ∧
      BulkDysonEquations (1/5) (3/5) (SphericalPath.penalty a).1 (SphericalPath.penalty a).2 t u v ∧
      dysonParameter t u v = w := hs
  refine ⟨ht,hu,hv,heq,hp,?_⟩
  rw [heq.critical_eq_scalar hp hg hk hx hy ht hu hv hw]
  unfold criticalAt
  norm_num

/-- At the certified witness the limiting Schur matrix built directly from the
Dyson traces has negative determinant for every penalty on the full spherical path. -/
theorem sphericalPath_witness_schur_det_neg {a : ℝ} (ha : a ∈ Set.Icc (1/10 : ℝ) 3) :
    let w := witness a
    let t := spectralValue a w
    let u := (schurScales a w).1
    let v := (schurScales a w).2
    (schurFromTraces (SphericalPath.penalty a).1 (SphericalPath.penalty a).2 t (4/5)
      (dysonTraceMatrix t u v)).det < 0 := by
  intro w t u v
  have ha' : 0 < a := by linarith only [ha.1]
  have hw : 0 < w := witness_regular.2 a ha
  obtain ⟨_,hu,hv,heq,hp,hcrit⟩ := sphericalPath_dyson ha' hw
  have hD : dysonDenom t u v ≠ 0 := by
    intro hzero
    exact hw.ne' (by rw [← hp]; change u*v/dysonDenom t u v = 0; simp [hzero])
  apply (heq.schur_det_sign (4/5) (by norm_num) (by norm_num) hu hv hD).1.mpr
  rw [hp,hcrit]
  exact (path_witness_condition ha).2

end Papers.arxiv_2612_50207.SphericalDesign
