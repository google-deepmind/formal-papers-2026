/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EffectiveTraceContinuation
public import Papers.arxiv_2612_50207.SphericalBranch
public import Papers.arxiv_2612_50207.SphericalPathCertificate
import Mathlib.Tactic

/-! # The exterior signal Schur complement at and below the threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Set SphericalPath

/-- The critical squared correlation r_c(w) in equation (performance-functions). -/
noncomputable def scalarCriticalSquaredCorrelation (g k x y w : ℝ) : ℝ :=
  g*k*(1+w)/(w*(1-z g x w)*(1-z k y w))

/-- At fixed positive aspect ratios and penalties the threshold is strictly decreasing
in the positive scalar coordinate. -/
theorem scalarCriticalSquaredCorrelation_strictAntiOn {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    StrictAntiOn (scalarCriticalSquaredCorrelation g k x y) (Ioi 0) := by
  intro u hu v hv huv
  change 0 < u at hu
  change 0 < v at hv
  let d (w : ℝ) := (1-z g x w)*(1-z k y w)
  have h₁ {a l w : ℝ} (ha : 0 < a) (hl : 0 < l) (hw : 0 < w) : 0 < 1-z a l w :=
    sub_pos.mpr (lt_min_iff.mp (scalar_root_spec ha hl hw.le).2.1).1
  have hd (w) (hw : 0 < w) : 0 < d w := mul_pos (h₁ hg hx hw) (h₁ hk hy hw)
  have hm : d u ≤ d v := mul_le_mul
    (sub_le_sub_left (z_antitone hx.le huv.le) _) (sub_le_sub_left (z_antitone hy.le huv.le) _)
    (h₁ hk hy hu).le (h₁ hg hx hv).le
  have factor (w) (hw : 0 < w) : scalarCriticalSquaredCorrelation g k x y w =
      g*k*(1+1/w)/d w := by
    dsimp [scalarCriticalSquaredCorrelation,d]
    field_simp [hw.ne', (h₁ hg hx hw).ne', (h₁ hk hy hw).ne']
    ring
  rw [factor u hu, factor v hv]
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_left (by positivity) (hd u hu) hm)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (add_lt_add_right (one_div_lt_one_div_of_lt hu huv) 1) (mul_pos hg hk)) (hd v hv)

/-- At every strictly exterior shift the limiting signal Schur complement is positive
definite, including when the signal is exactly at the critical squared correlation. -/
theorem exteriorSchur_posDef_of_le_critical {g k x y ρ t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y)))
    (ht : (candidateEdgeValues g k (x,y)).1 < t) :
    let z := exteriorTracePair g k x y t
    let b := -ρ * exteriorScalarInverse g k (x,y) t / (z.1*z.2)
    (!![g/z.1,b; b,k/z.2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  intro z b
  let w := exteriorScalarInverse g k (x,y) t
  obtain ⟨hw,_⟩ := exteriorScalarInverse_spec hg hk hx hy ht
  obtain ⟨hu,hv,hD,hwD,hreg⟩ := exteriorTracePair_dyson_spec hg hk hx hy ht
  have ht₀ : 0 < t := (candidateEdgeValues_spec hg hk hx hy).1.1.trans ht
  have hcrit : ρ^2 < criticalSquaredCorrelation g k z.1 z.2 w := by
    rw [hD.critical_eq_scalar hwD hg hk hx hy ht₀ hu hv hw.1]
    exact hsub.trans_lt (scalarCriticalSquaredCorrelation_strictAntiOn hg hk hx hy
      hw.1 (hw.1.trans hw.2) hw.2)
  have hdet := (hD.schur_det_sign ρ hg hk hu hv hreg).2.2.mpr (hwD ▸ hcrit)
  rw [hD.schur_eq ρ hu.ne' hv.ne' hreg] at hdet
  apply symmetric_two_posDef _ _ _ (div_pos hg hu)
  simpa [Matrix.det_fin_two, hwD, sq, b, z] using hdet

end Papers.arxiv_2612_50207.SphericalDesign
