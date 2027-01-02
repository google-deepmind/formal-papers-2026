/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExteriorScalarInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Identification of the nonnegative Dyson traces above one -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Filter

/-- On and to the right of the stationary point, the squared spectral parameter
is at most one. This follows from monotonicity and its limit at infinity. -/
theorem scalarSpectralSq_le_one_after_stationary {g k : ℝ} {p : ℝ × ℝ} {w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (hw : stationaryPoint g k p ≤ w) :
    scalarSpectralSq g k p.1 p.2 w ≤ 1 := by
  obtain ⟨e, he, _, hright⟩ := exists_stationary_deriv_sign hg hk hx hy
  rw [show stationaryPoint g k p = e from he.csInf_eq] at hw
  have hmono : StrictMonoOn (scalarSpectralSq g k p.1 p.2) (Ici e) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici e)
    · intro a ha
      exact (scalarSpectralSq_analyticAt hg hk hx hy
        (he.1.1.trans_le ha)).continuousAt.continuousWithinAt
    · intro a ha
      exact hright a (by simpa only [interior_Ici, mem_Ioi] using ha)
  apply ge_of_tendsto (scalarSpectralSq_tendsto_one g k p.1 p.2)
  filter_upwards [eventually_ge_atTop w] with a ha
  exact hmono.monotoneOn hw (hw.trans ha) ha

/-- At a fixed level above one, the two undivided Dyson equations have exactly
one nonnegative trace pair. Its coordinates are given by the exterior inverse. -/
theorem bulkDyson_above_one_iff {g k : ℝ} {p : ℝ × ℝ} {t u v : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (ht : 1 < t) :
    (0 ≤ u ∧ 0 ≤ v ∧ g = t*p.1*u + dysonTraceMatrix t u v 0 0 * u ∧
      k = t*p.2*v + dysonTraceMatrix t u v 1 1 * v) ↔
    (u = scalarXi g p.1 (exteriorScalarInverse g k p t) / t ∧
      v = scalarXi k p.2 (exteriorScalarInverse g k p t) / t) := by
  let W := exteriorScalarInverse g k p t
  have ht₀ := zero_lt_one.trans ht
  have hE : (candidateEdgeValues g k p).1 < t :=
    (scalarSpectral_stationary_lt_one hg hk hx hy).trans ht
  have hW := exteriorScalarInverse_spec hg hk hx hy hE
  constructor
  · rintro ⟨hu, hv, hxEq, hyEq⟩
    have hup : 0 < u := lt_of_le_of_ne hu (fun he ↦ hg.ne' (by simpa [← he] using hxEq))
    have hvp : 0 < v := lt_of_le_of_ne hv (fun he ↦ hk.ne' (by simpa [← he] using hyEq))
    have heqs : BulkDysonEquations g k p.1 p.2 t u v := by
      constructor
      · apply (div_eq_iff hup.ne').2
        rwa [add_mul]
      · apply (div_eq_iff hvp.ne').2
        rwa [add_mul]
    let w := dysonParameter t u v
    have hsq : 1 < t^2 := by nlinarith only [ht, sq_nonneg (t-1)]
    have hD : 0 < dysonDenom t u v := by
      unfold dysonDenom
      have : 0 < t^2 - 1 := sub_pos.mpr hsq
      positivity
    have hwp : 0 < w := div_pos (mul_pos hup hvp) hD
    obtain ⟨hq, hu', hv'⟩ :=
      (bulkDyson_iff_scalar hg hk hx hy ht₀ hup hvp hwp).mp ⟨heqs, rfl⟩
    have hwlt : w < stationaryPoint g k p := by
      by_contra! hge
      exact hsq.not_ge (hq.trans_le (scalarSpectralSq_le_one_after_stationary hg hk hx hy hge))
    have hlevel : scalarSpectral g k p.1 p.2 w = t := by
      change Real.sqrt (scalarSpectralSq g k p.1 p.2 w) = t
      rw [← hq, Real.sqrt_sq ht₀.le]
    have hwW : w = W := (existsUnique_exterior_scalar hg hk hx hy hE).unique
      ⟨⟨hwp, hwlt⟩, hlevel⟩ hW
    rw [hwW] at hu' hv'
    exact ⟨(eq_div_iff ht₀.ne').2 (by simpa only [mul_comm t] using hu'),
      (eq_div_iff ht₀.ne').2 (by simpa only [mul_comm t] using hv')⟩
  · rintro ⟨rfl, rfl⟩
    have hs := scalar_dyson_solution hg hk hx hy hW.1.1
    have hlevel : Real.sqrt (scalarSpectralSq g k p.1 p.2 W) = t := hW.2
    dsimp only at hs
    rw [hlevel] at hs
    obtain ⟨_, hup, hvp, hd, _⟩ := hs
    refine ⟨hup.le, hvp.le, ?_, ?_⟩
    · simpa only [add_mul] using (div_eq_iff hup.ne').1 hd.1
    · simpa only [add_mul] using (div_eq_iff hvp.ne').1 hd.2

end Papers.arxiv_2612_50207.SphericalDesign
