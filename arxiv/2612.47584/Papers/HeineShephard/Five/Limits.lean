/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.Dominating

/-!
# Limits of the comparison witnesses

Every Hausdorff limit along unbounded levels realizes the limiting
coefficient vector. This includes the fixed-form assertion in §5.2.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials Filter Metric
open scoped Pointwise Topology

variable {n d : ℕ}

private theorem distance_outer {K P : Body d} {r : ℝ} (hr : 0 ≤ r) (ha : K ≤ P)
    (hb : P ≤ K + r • coordinateCube d) : dist P K ≤ r := by
  change hausdorffDist (P : Set (Space d)) (K : Set (Space d)) ≤ r
  apply hausdorffDist_le_of_mem_dist hr
  · intro y hy
    obtain ⟨x, hx, _, ⟨z, hz, rfl⟩, rfl⟩ := hb hy
    refine ⟨x, hx, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    refine mul_le_of_le_one_right hr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hz.1 i, hz.2 i⟩
  · intro x hx
    exact ⟨x, ha hx, by rwa [dist_self]⟩

theorem Witness.realizes_limit {K : Fin n → Body d} {c : Coefficients n d}
    {L : ℕ → Fin n → Body d} {b : ℕ → Coefficients n d} {s : ℕ → ℕ}
    (hs : ∀ l, 0 < s l) (ht : Tendsto s atTop atTop)
    (h : ∀ l, Witness (gridFan d (hs l)) (L l) (b l))
    (hK : Tendsto L atTop (𝓝 K)) (hc : Tendsto b atTop (𝓝 c)) : Realizes K c := by
  let w (l i) := widthSum (L l i)
  choose B hlo hhi hm hv using fun l => (h l).round (w l) (fun _ => le_rfl)
    zero_le_one (by rw [one_mul, widthSum_sum])
  let P (l i) := w l i • (B l i).body
  have he : Tendsto (fun l => (s l : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hp : Tendsto P atTop (𝓝 K) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hl := tendsto_pi_nhds.mp hK i
    have hw := ((continuous_widthSum d).continuousAt.tendsto.comp hl).mul he
    rw [mul_zero] at hw
    have hd := hw.add (tendsto_iff_dist_tendsto_zero.mp hl)
    rw [add_zero] at hd
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun _ => dist_nonneg) fun l => (dist_triangle _ (L l i) _).trans (add_le_add_left ?_ _)
    rw [← div_eq_mul_inv]
    exact distance_outer (div_nonneg (widthSum_nonneg _) (Nat.cast_nonneg _))
      (hlo l i) (hhi l i)
  have hg := (continuous_coefficientMap n d).continuousAt.tendsto.comp hp
  have hle : c ≤ coefficientMap K := le_of_tendsto_of_tendsto' hc hg hm
  have hγ := ((he.const_mul (1 * 4 * (d : ℝ)^2)).const_add 1).pow d
  rw [mul_zero, add_zero, one_pow] at hγ
  have hu : ∑ i, coefficientMap K i ≤ 1 := by
    refine le_of_tendsto_of_tendsto'
      ((continuous_coefficientSum n d).continuousAt.tendsto.comp hg) hγ fun l => ?_
    change (∑ i, coefficientMap (P l) i) ≤ _
    rw [(coefficientMap_realizes _).sum_coefficients]
    simpa only [div_eq_mul_inv] using hv l
  have hs' : ∑ i, c i = 1 := tendsto_nhds_unique
    ((continuous_coefficientSum n d).continuousAt.tendsto.comp hc)
    (tendsto_const_nhds.congr fun l => (h l).simplex.2.symm)
  have heq : ∑ i, c i = ∑ i, coefficientMap K i :=
    le_antisymm (Finset.sum_le_sum fun i _ => hle i) (hu.trans_eq hs'.symm)
  exact realizes_iff_eq_coefficientMap.mpr (funext fun i =>
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp heq i (Finset.mem_univ _))

end Papers.HeineShephard.Comparison

end
