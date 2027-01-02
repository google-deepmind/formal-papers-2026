/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PositiveEdgeVariance
public import Papers.arxiv_2612_50207.ScoreVarianceSlope
import Mathlib.Tactic

/-! # Positivity of both limiting fitted-score variances -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set SphericalPath

/-- The signal equation and the restriction on the population correlation give a strictly
positive numerator in the informative variance formula. Here `k` indexes the other view. -/
private theorem informative_numerator_pos {g k x y w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (hr : g*k*(1+w) ≤ w*(1-z g x w)*(1-z k y w)) :
    let Z := z k y w
    let D := Real.sqrt ((1+k+y)^2-4*k+4*y*w)
    let E := w*(1-Z)^2/((w+Z)*D)
    let T := w*(1+w)*y/(D*(1-Z))
    E < 1 → 0 < 1+w+T - scalarXi g x w*(1-E) := by
  intro Z D E T hE
  let X := z g x w
  let ξ := scalarXi g x w
  obtain ⟨hΔ,hZ,hroot⟩ := scalar_root_spec hk hy hw.le
  have hD : 0 < D := Real.sqrt_pos.mpr hΔ
  have hZ₁ : 0 < 1-Z := sub_pos.mpr (lt_min_iff.mp hZ).1
  have hZk : 0 < k-Z := sub_pos.mpr (lt_min_iff.mp hZ).2
  have hX := lt_min_iff.mp (scalar_root_spec hg hx hw.le).2.1
  have hXd : 0 < 1-X := sub_pos.mpr hX.1
  obtain ⟨hξ,hξeq,hXid⟩ := scalarXi_spec hg hx hw.le
  obtain ⟨hη,hηeq,_⟩ := scalarXi_spec hk hy hw.le
  have hplus : 0 < w+Z := (div_pos_iff_of_pos_right hZ₁).mp (hηeq ▸ hη)
  let U := w+w*(1-Z)/k
  have hξU : ξ < U := by
    have hξ₁ : 0 < 1+ξ := by change 0 < 1+scalarXi g x w; linarith only [hξ]
    have h₁ : ξ-w = X*(1+ξ) := (div_eq_iff hξ₁.ne').mp hXid
    have hbound : (ξ-w)*k < w*(1-Z) := calc
      _ = (X*(1+ξ))*k := by rw [h₁]
      _ < (g*(1+ξ))*k := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right hX.2 hξ₁) hk
      _ = g*k*(1+w)/(1-X) := by
        dsimp only [ξ]
        rw [hξeq]
        change (g*(1+((w+X)/(1-X))))*k = _
        field_simp [hXd.ne']
        ring
      _ ≤ w*(1-Z) := (div_le_iff₀ hXd).mpr (by convert hr using 1; ring)
    have hdiv := (lt_div_iff₀ hk).mpr hbound
    dsimp only [U]
    linarith only [hdiv]
  have hDZ : D = 1+k+y-2*Z := by dsimp [D,Z,z]; ring
  change y*(w+Z) = (k-Z)*(1-Z) at hroot
  have hp : (w+Z)*D = w*(1-Z)^2 + (1+w)*(k-Z^2) := by
    rw [hDZ]
    linear_combination hroot
  have hwD := mul_pos hplus hD
  have hEk : 0 < k-Z^2 := by
    have hlt := (div_lt_one hwD).mp hE
    rw [hp] at hlt
    exact pos_of_mul_pos_right (by linarith only [hlt] : 0 < (1+w)*(k-Z^2))
      (by positivity : 0 ≤ 1+w)
  have hT : T*((w+Z)*D) = w*(1+w)*(k-Z) := by
    calc
      _ = w*(1+w)*(y*(w+Z))/(1-Z) := by dsimp only [T]; field_simp [hD.ne',hZ₁.ne']
      _ = _ := by rw [hroot]; field_simp
  have hEp : E*((w+Z)*D) = w*(1-Z)^2 := div_mul_cancel₀ _ hwD.ne'
  have hid : (1+w+T-U*(1-E))*(k*((w+Z)*D)) =
      (1+w)*(k*(k-Z^2)+w*(k-Z)*(k-Z+Z^2)) := by
    calc
      _ = (k-w*(1-Z))*((w+Z)*D) + k*(T*((w+Z)*D)) + k*U*(E*((w+Z)*D)) := by
        dsimp only [U]
        field_simp [hk.ne']
        ring
      _ = _ := by rw [hT,hEp,hp]; dsimp only [U]; field_simp [hk.ne']; ring
  have hR := mul_pos (show 0 < 1+w by positivity) (add_pos (mul_pos hk hEk)
    (mul_pos (mul_pos hw hZk) (add_pos_of_pos_of_nonneg hZk (sq_nonneg Z))))
  have hU : 0 < 1+w+T-U*(1-E) := pos_of_mul_pos_left (hid.symm ▸ hR) (mul_pos hk hwD).le
  exact hU.trans (sub_lt_sub_left (mul_lt_mul_of_pos_right hξU (sub_pos.mpr hE)) _)

/-- Both explicit limiting variances in Proposition A.2 are positive everywhere in the
positive penalty quadrant for a population correlation of absolute value below one. -/
theorem explicitScoreVariance_pos (j : Bool) {g k ρ : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hρ : |ρ| < 1) :
    0 < explicitScoreVariance j g k ρ p := by
  by_cases hsup : scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p) < ρ^2
  · let w := performanceCoordinate g k ρ p
    obtain ⟨hw,hr⟩ := performanceCoordinate_outlier_spec hg hk hx hy hsup
    have hA := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw.1.le).2.1).1
    have hB := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hk hy hw.1.le).2.1).1
    have hlegal : g*k*(1+w) ≤ w*(1-z g p.1 w)*(1-z k p.2 w) := by
      apply (div_le_one (mul_pos (mul_pos hw.1 hA) hB)).mp
      change scalarCriticalSquaredCorrelation g k p.1 p.2 w ≤ 1
      exact hr.trans_le ((sq_le_one_iff_abs_le_one _).mpr hρ.le)
    obtain ⟨hE,hden,hid⟩ := scoreVarianceSlope_spec j hg hk hx hy hw
    rw [explicitScoreVariance_discriminant j hg hk hx hy, ite_eq_left hsup]
    apply div_pos
    · cases j
      · exact (div_pos (informative_numerator_pos hg hk hx hy hw.1 hlegal hE) hden).trans_eq hid.symm
      · have hrev : k*g*(1+w) ≤ w*(1-z k p.2 w)*(1-z g p.1 w) := by
          convert hlegal using 1 <;> ring
        exact (div_pos (informative_numerator_pos hk hg hy hx hw.1 hrev hE) hden).trans_eq hid.symm
    · apply mul_pos zero_lt_two
      apply Real.sqrt_pos.mpr
      cases j
      · exact (scalar_root_spec hg hx hw.1.le).1
      · exact (scalar_root_spec hk hy hw.1.le).1
  · exact explicitScoreVariance_pos_of_le_critical j hg hk hx hy (le_of_not_gt hsup)

end Papers.arxiv_2612_50207.SphericalDesign
