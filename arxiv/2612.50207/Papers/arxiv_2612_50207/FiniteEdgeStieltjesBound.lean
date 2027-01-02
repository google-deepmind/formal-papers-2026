/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteEdgePhysicalSolution
public import Papers.arxiv_2612_50207.FiniteEdgeComplexExpansion
public import Papers.arxiv_2612_50207.FiniteEdgeUpperBranch
public import Papers.arxiv_2612_50207.FiniteEdgeLocalizationRadius
import Mathlib.Tactic

/-! # The deterministic Stieltjes transform near a regular left edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207

/-- The normalized deterministic Stieltjes transform for finite signed covariance weights.
In the upper half-plane, the inverse edge map is evaluated in the coordinate
`γ * m`. Only positive aspect ratios and upper half-plane arguments are used. -/
noncomputable def finiteSignedStieltjes {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) (v : ℂ) : ℂ :=
  if h : 0 < γ ∧ 0 < v.im then (finiteEdgeMap_exists_upper h.1 r h.2).choose / γ else 0

/-- Any upper half-plane solution gives the same normalized transform. -/
theorem finiteSignedStieltjes_eq_of_solution {n : ℕ} {γ : ℝ} (r : Fin n → ℝ)
    {z v : ℂ} (hγ : 0 < γ) (hv : 0 < v.im) (hz : 0 < z.im)
    (heq : finiteEdgeMapComplex γ r z = v) : finiteSignedStieltjes γ r v = z / γ := by
  rw [finiteSignedStieltjes, dite_eq_left ⟨hγ,hv⟩]
  have h := (finiteEdgeMap_exists_upper hγ r hv).choose_spec
  rw [finiteEdgeMap_upperBranch_unique γ r h.1 hz hv h.2 heq]

/-- In the feature-normalized coordinate, the transform solves the usual finite
signed covariance equation in the upper half-plane. -/
theorem finiteSignedStieltjes_spec {n : ℕ} {γ : ℝ} (r : Fin n → ℝ) {v : ℂ}
    (hγ : 0 < γ) (hv : 0 < v.im) :
    let m := finiteSignedStieltjes γ r v
    0 < m.im ∧ -1/m + (n:ℂ)⁻¹ * ∑ j, (r j:ℂ)/(1+((γ:ℂ)*m)*r j) = v := by
  intro m
  obtain ⟨z,hz,heq⟩ := finiteEdgeMap_exists_upper hγ r hv
  have hm : m = z/γ := finiteSignedStieltjes_eq_of_solution r hγ hv hz heq
  have hγ' : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  rw [hm]
  constructor
  · rw [Complex.div_ofReal]
    exact div_pos hz hγ
  · have hscale : (γ:ℂ)*(z/γ) = z := by field_simp
    rw [hscale]
    simpa only [div_div_eq_mul_div, neg_one_mul] using heq

/-- A regular left edge gives a dimension-independent square-root bound for the physical
solution. The spectral argument may also move horizontally, as occurs after sample centering. -/
theorem finiteStieltjes_regularEdge_sqrt {g b U K D : ℝ} (hg : 0 < g) (hb : 0 < b)
    (hU : 0 < U) (hK : 0 ≤ K) (hD : 0 < D) :
    ∃ C > (0:ℝ), ∃ R₀ > (0:ℝ), ∀ {n : ℕ} {γ u R : ℝ} (r : Fin n → ℝ) (v : ℂ),
      g ≤ γ → b ≤ u → u ≤ U → (∀ j, |r j| ≤ K ∧ b ≤ 1+u*r j) →
      finiteEdgeEquation r u = γ → b ≤ -deriv (deriv (finiteEdgeMap γ r)) u →
      0 < v.im → 0 < R → R ≤ R₀ → ‖v-(finiteEdgeMap γ r u : ℂ)‖ ≤ D*R →
      (finiteSignedStieltjes γ r v).im ≤ C*Real.sqrt R := by
  let δ := b/(16*(1+K))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨η,hη,hloc⟩ := finiteEdge_localization_radius hg hU hK hδ
  refine ⟨Real.sqrt (4*D/b)/g, by positivity, η/D, div_pos hη hD, ?_⟩
  intro n γ u R r v hγ hbu huU hr heq hcur hv hR hR₀ hW
  obtain ⟨z,hz,hval⟩ := finiteEdgeMap_exists_upper (hg.trans_le hγ) r hv
  have hu := hb.trans_le hbu
  have hden (j) := hb.trans_le (hr j).2
  let d := z - (u:ℂ)
  have hsmall : ‖d‖ < δ := by
    apply hloc hγ hu.le huU (norm_nonneg _) (hW.trans ?_)
    · exact finiteEdgeMap_upperBranch_localization_bound γ r hu hK (fun j ↦ (hr j).1)
        (fun j ↦ (hden j).ne') heq hz hv hval
    · linarith [(le_div_iff₀ hD).mp hR₀]
  have hd : ‖d‖ * (16*(1+K)) ≤ b := (le_div_iff₀ (by positivity)).mp hsmall.le
  have hd₁ : ‖d‖ ≤ u/16 := by nlinarith [mul_nonneg (norm_nonneg d) hK]
  have hd₂ (j) : ‖d‖ * |r j/(1+u*r j)| ≤ 1/16 := by
    rw [abs_div, abs_of_pos (hden j), ← mul_div_assoc, div_le_iff₀ (hden j)]
    nlinarith [mul_le_mul_of_nonneg_left (hr j).1 (norm_nonneg d), (hr j).2, norm_nonneg d]
  let κ := deriv (deriv (finiteEdgeMap γ r)) u
  have hf := finiteEdgeMapComplex_quadratic_bound γ r hu hden heq d hd₁ hd₂
  have hadd : (u:ℂ)+d = z := by dsimp [d]; abel
  have hzval : finiteEdgeMapComplex γ r z = v := hval
  rw [hadd,hzval] at hf
  let A := ((κ/2 : ℝ):ℂ)*d^2
  have htriangle := norm_sub_norm_le A (v-(finiteEdgeMap γ r u : ℂ))
  rw [norm_sub_rev A] at htriangle
  have hA : ‖A‖ = |κ|/2*‖d‖^2 := by simp [A,norm_pow]
  change ‖v-(_ : ℂ)-A‖ ≤ |κ|/4*‖d‖^2 at hf
  change b ≤ -κ at hcur
  have hκ : b ≤ |κ| := hcur.trans (neg_le_abs _)
  rw [hA] at htriangle
  have hquad : b*‖d‖^2 ≤ 4*(D*R) := by
    nlinarith only [hW, htriangle, hf, mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖d‖)]
  have hnorm : ‖d‖ ≤ Real.sqrt (4*D/b)*Real.sqrt R := by
    rw [← Real.sqrt_mul (by positivity)]
    apply (Real.le_sqrt (norm_nonneg d) (by positivity)).mpr
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    linarith
  have him : z.im ≤ ‖d‖ := by simpa [d] using Complex.im_le_norm d
  rw [finiteSignedStieltjes_eq_of_solution r (hg.trans_le hγ) hv hz hzval, Complex.div_ofReal]
  change z.im / γ ≤ _
  calc
    z.im / γ ≤ (Real.sqrt (4*D/b)*Real.sqrt R)/g :=
      div_le_div₀ (by positivity) (him.trans hnorm) hg hγ
    _ = _ := by ring

end Papers.arxiv_2612_50207
