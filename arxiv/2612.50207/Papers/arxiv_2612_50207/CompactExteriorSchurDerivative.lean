/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompactSchurExpansion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Uniform exterior derivative of the Schur matrix on compact penalty sets -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Set Filter
open scoped Topology ContDiff MatrixOrder
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
private abbrev P := ℝ × ℝ
private abbrev Z := (ℝ × ℝ) × ℝ

/-- The deterministic Schur matrix in the spectral variable t on the exterior
branch, where the signed coordinate is h=√(t−e). -/
noncomputable def exteriorSchurMatrix (g k ρ : ℝ) (p : ℝ × ℝ) (t : ℝ) : Two :=
  signedSchurMatrix g k ρ (p,Real.sqrt (t-(candidateEdgeValues g k p).1))

open scoped Matrix.Norms.Elementwise in
/-- In the coordinate h the bounded part of the exterior derivative is
R+(h/2)∂ₕR. The derivative here acts only on the last coordinate. -/
noncomputable def exteriorDerivativeRemainder
    (R : (ℝ × ℝ) × ℝ → Two) (a : (ℝ × ℝ) × ℝ) : Two :=
  R a + (a.2/2) • (fderiv ℝ R a ((0 : ℝ × ℝ),1))

open scoped Matrix.Norms.Elementwise in
private theorem remainder_continuousAt {R : Z → Two} {a : Z} (ha : AnalyticAt ℝ R a) :
    ContinuousAt (exteriorDerivativeRemainder R) a := by
  have hc := (ha.contDiffAt (n := ω)).continuousAt_fderiv (by simp)
  exact ha.continuousAt.add ((continuousAt_snd.div_const 2).smul
    (hc.clm_apply (continuousAt_const (y := ((0 : P),(1 : ℝ))))))

open scoped Matrix.Norms.Elementwise in
private theorem sqrt_expansion_derivative {S R : ℝ → Two} {B A D : Two} {x : ℝ}
    (hx : 0 < x) (hd : HasDerivAt R D (Real.sqrt x))
    (heq : ∀ᶠ h in 𝓝 (Real.sqrt x), S h = B + h • A + h^2 • R h) :
    HasDerivAt (fun y ↦ S (Real.sqrt y))
      ((1/(2*Real.sqrt x)) • A + (R (Real.sqrt x) + (Real.sqrt x/2) • D)) x := by
  let h := Real.sqrt x
  have hh : 0 < h := Real.sqrt_pos.mpr hx
  have hs := Real.hasDerivAt_sqrt hx.ne'
  have eq' : (fun y ↦ S (Real.sqrt y)) =ᶠ[𝓝 x]
      fun y ↦ B + Real.sqrt y • A + y • R (Real.sqrt y) := by
    filter_upwards [hs.continuousAt.tendsto.eventually heq,lt_mem_nhds hx] with y hy hp
    rwa [Real.sq_sqrt hp.le] at hy
  have dh := ((hs.smul_const A).const_add B).fun_add
    ((hasDerivAt_id x).fun_smul (hd.scomp x hs))
  apply (dh.congr_of_eventuallyEq eq').congr_deriv
  have hsq : h^2 = x := Real.sq_sqrt hx.le
  have hc : x*(1/(2*h)) = h/2 := by rw [← hsq]; field [hh.ne']
  change (1/(2*h)) • A + (x • ((1/(2*h)) • D) + (1:ℝ) • R h) = _
  rw [one_smul,smul_smul,hc]
  abel

-- Derivatives preserve the equality of the two off-diagonal entries locally.
open scoped Matrix.Norms.Elementwise in
private theorem hermitian_deriv {F : ℝ → Two} {M : Two} {z : ℝ}
    (hd : HasDerivAt F M z) (he : ∀ᶠ y in 𝓝 z, F y 1 0 = F y 0 1) : M.IsHermitian := by
  have h₁ := hasDerivAt_pi.mp (hasDerivAt_pi.mp hd 1) 0
  have h₂ := hasDerivAt_pi.mp (hasDerivAt_pi.mp hd 0) 1
  have eq' : (fun y ↦ F y 1 0) =ᶠ[𝓝 z] (fun y ↦ F y 0 1) := he
  have hoff := (h₁.congr_of_eventuallyEq eq'.symm).unique h₂
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hoff]

open scoped Matrix.Norms.Elementwise in
private theorem exterior_derivative_at {g k ρ : ℝ} {RF R : Z → Two} {p : P} {H x : ℝ}
    (hx : 0 < x) (hH : Real.sqrt x < H)
    (hm : ∀ h ∈ Icc (-H) H, SignedMatrixExpansionAt g k ρ RF R (p,h)) :
    let A := boundarySchurCoefficient g k ρ p
    let E := exteriorDerivativeRemainder R (p,Real.sqrt x)
    let t := (candidateEdgeValues g k p).1 + x
    let M := (1/(2*Real.sqrt x)) • A + E
    HasDerivAt (exteriorSchurMatrix g k ρ p) M t ∧ M.IsHermitian := by
  intro A E t M
  let h := Real.sqrt x
  let e := (candidateEdgeValues g k p).1
  have hh : 0 < h := Real.sqrt_pos.mpr hx
  have hmem : h ∈ Ioo (-H) H := ⟨by linarith only [hh,hH],hH⟩
  have loc : ∀ᶠ r in 𝓝 h, SignedMatrixExpansionAt g k ρ RF R (p,r) := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with r hr
    exact hm r ⟨hr.1.le,hr.2.le⟩
  have dR := loc.self_of_nhds.analytic_schur_remainder.differentiableAt.hasFDerivAt
  have j : HasDerivAt (fun r : ℝ ↦ (p,r)) ((0 : P),1) h :=
    (hasDerivAt_const h p).prodMk (hasDerivAt_id h)
  have ds := sqrt_expansion_derivative (S := fun r ↦ signedSchurMatrix g k ρ (p,r))
    (R := fun r ↦ R (p,r)) (A := A)
    (B := schurFromTraces p.1 p.2 e ρ (boundaryTraceMatrix g k p)) hx
    (dR.comp_hasDerivAt h j) (loc.mono fun _ h' ↦ h'.schur_eq)
  have dt : HasDerivAt (fun z : ℝ ↦ z-e) 1 t := (hasDerivAt_id t).sub_const e
  have hte : t-e = x := add_sub_cancel_left e x
  have dm : HasDerivAt (exteriorSchurMatrix g k ρ p) M t := by
    have chain := ds.scomp_of_eq t dt hte.symm
    rw [one_smul] at chain
    exact chain
  refine ⟨dm,hermitian_deriv dm ?_⟩
  have shift : Tendsto (fun z : ℝ ↦ z-e) (𝓝 t) (𝓝 x) := by
    rw [← hte]
    exact dt.continuousAt.tendsto
  have lim : Tendsto (fun z : ℝ ↦ Real.sqrt (z-e)) (𝓝 t) (𝓝 h) :=
    (Real.continuous_sqrt.tendsto x).comp shift
  filter_upwards [lim.eventually loc] with z hz
  change signedSchurMatrix g k ρ (p,Real.sqrt (z-e)) 1 0 =
    signedSchurMatrix g k ρ (p,Real.sqrt (z-e)) 0 1
  rw [hz.schur_entries]
  rfl

open scoped Matrix.Norms.L2Operator in
private theorem lower_of_spectrum {A : Two} (ha : A.IsHermitian) {b : ℝ}
    (hl : ∀ r ∈ spectrum ℝ A, b ≤ r) : b • (1 : Two) ≤ A := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (algebraMap_le_iff_le_spectrum (R := ℝ) (a := A)
    (Matrix.isHermitian_iff_isSelfAdjoint.mp ha)).mpr hl

open scoped Matrix.Norms.L2Operator in
private theorem lower_of_bounded_error {A E : Two} {b h M : ℝ}
    (ha : A.IsHermitian) (hb : ∀ i, b ≤ ha.eigenvalues i)
    (hs : ((1/(2*h)) • A + E).IsHermitian) (hn : ‖E‖ ≤ M)
    (hh : 0 < h) (hsmall : 4*h*M ≤ b) :
    ((b/4)/h) • (1 : Two) ≤ (1/(2*h)) • A + E := by
  have aI : b • (1 : Two) ≤ A := by
    apply lower_of_spectrum ha
    intro r hr
    obtain ⟨i,rfl⟩ := ha.spectrum_real_eq_range_eigenvalues ▸ hr
    exact hb i
  have eH : E.IsHermitian := by
    simpa only [add_sub_cancel_left] using hs.sub (ha.smul (isSelfAdjoint_iff.mpr
      (show star (1/(2*h)) = 1/(2*h) by simp)))
  have eI : (-M) • (1 : Two) ≤ E := by
    apply lower_of_spectrum eH
    intro r hr
    have hnorm : ‖r‖ ≤ M := (spectrum.norm_le_norm_of_mem hr).trans hn
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hnorm)).1
  have hsum := add_le_add (smul_le_smul_of_nonneg_left aI (show 0 ≤ 1/(2*h) by positivity)) eI
  rw [smul_smul,← add_smul] at hsum
  have coeff : (b/4)/h ≤ 1/(2*h)*b + -M := by
    field_simp [hh.ne']
    nlinarith only [hsmall]
  exact (smul_le_smul_of_nonneg_right coeff (show 0 ≤ (1 : Two) by exact zero_le_one)).trans hsum

open scoped Matrix.Norms.L2Operator in
/-- Uniform exterior derivative at the deterministic candidate edge. One interval,
one operator-norm bound, and one positive Löwner constant work for all p in K.
R is the quadratic remainder of the signed Schur expansion on this same strip. -/
theorem compact_exterior_schur_derivative {g k ρ : ℝ} {K : Set (ℝ × ℝ)}
    (hg : 0 < g) (hk : 0 < k) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hK : IsCompact K)
    (hp : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ (R : (ℝ × ℝ) × ℝ → Two) (h₀ c M : ℝ), 0 < h₀ ∧ 0 < c ∧ 0 ≤ M ∧
      (∀ p ∈ K, ∀ h ∈ Icc (-h₀) h₀,
        signedSchurMatrix g k ρ (p,h) = signedSchurMatrix g k ρ (p,0) +
          h • boundarySchurCoefficient g k ρ p + h^2 • R (p,h)) ∧
      ContinuousOn (exteriorDerivativeRemainder R) (K ×ˢ Icc 0 h₀) ∧
      (∀ a ∈ K ×ˢ Icc 0 h₀, ‖exteriorDerivativeRemainder R a‖ ≤ M) ∧
      ∀ p ∈ K, ∀ x ∈ Ioo 0 (h₀^2),
        let t := (candidateEdgeValues g k p).1+x
        let d := deriv (exteriorSchurMatrix g k ρ p) t
        let L := (1/(2*Real.sqrt x)) • boundarySchurCoefficient g k ρ p
        HasDerivAt (exteriorSchurMatrix g k ρ p)
          (L + exteriorDerivativeRemainder R (p,Real.sqrt x)) t ∧
          ‖d-L‖ ≤ M ∧ (c/Real.sqrt x) • (1 : Two) ≤ d := by
  obtain ⟨U,H,b,_,_,F,R,_,hku,_,hH,hb,hl,hm,_⟩ :=
    compact_signed_schur_expansions hg hk hρ hρ' hK hp
  let E := exteriorDerivativeRemainder R
  have chart {p : P} (hpk : p ∈ K) {h : ℝ} (hh : h ∈ Icc (-H) H) :
      SignedMatrixExpansionAt g k ρ F R (p,h) := (hm (p,h) ⟨hku hpk,hh⟩).2
  have hc : ContinuousOn E (K ×ˢ Icc (0 : ℝ) H) := by
    rintro ⟨p,h⟩ ⟨hpk,hlo,hhi⟩
    exact (remainder_continuousAt (chart hpk ⟨(neg_nonpos.mpr hH.le).trans hlo,hhi⟩
      ).analytic_schur_remainder).continuousWithinAt
  obtain ⟨m,hm'⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := H))).bddAbove_image hc.norm
  let M := max 1 m
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let h₀ := min H (b/(4*M))
  have h₀p : 0 < h₀ := lt_min hH (div_pos hb (by positivity))
  have h₀H : h₀ ≤ H := min_le_left _ _
  have sub : K ×ˢ Icc (0 : ℝ) h₀ ⊆ K ×ˢ Icc (0 : ℝ) H :=
    fun _ ha ↦ ⟨ha.1,ha.2.1,ha.2.2.trans h₀H⟩
  have hbound {a : Z} (ha : a ∈ K ×ˢ Icc (0 : ℝ) h₀) : ‖E a‖ ≤ M :=
    (hm' (mem_image_of_mem _ (sub ha))).trans (le_max_right _ _)
  refine ⟨R,h₀,b/4,M,h₀p,by positivity,hM.le,?_,hc.mono sub,fun _ ha ↦ hbound ha,?_⟩
  · intro p hpk h hh
    have h0 := (chart hpk (h := 0) ⟨neg_nonpos.mpr hH.le,hH.le⟩).schur_eq
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),add_zero] at h0
    rw [h0]
    exact (chart hpk ⟨(neg_le_neg h₀H).trans hh.1,hh.2.trans h₀H⟩).schur_eq
  · intro p hpk x hx t d L
    let h := Real.sqrt x
    have hh : 0 < h := Real.sqrt_pos.mpr hx.1
    have hlt : h < h₀ := by
      simpa only [Real.sqrt_sq h₀p.le] using Real.sqrt_lt_sqrt hx.1.le hx.2
    obtain ⟨hd,hsym⟩ := exterior_derivative_at hx.1 (hlt.trans_le h₀H) (fun _ hy ↦ chart hpk hy)
    have he : d = L + E (p,h) := hd.deriv
    have hnorm : ‖E (p,h)‖ ≤ M := hbound ⟨hpk,hh.le,hlt.le⟩
    obtain ⟨ha,hev⟩ := hl p hpk
    have hs : 4*h*M ≤ b := by
      have hh' := (le_div_iff₀ (by positivity : 0 < 4*M)).mp (hlt.le.trans (min_le_right _ _))
      linarith only [hh']
    refine ⟨hd,?_,?_⟩
    · simpa only [he,add_sub_cancel_left] using hnorm
    · rw [he]
      exact lower_of_bounded_error ha.isHermitian hev hsym hnorm hh hs

end Papers.arxiv_2612_50207.SphericalDesign
