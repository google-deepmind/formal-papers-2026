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

public import Papers.HeineShephard.Five.Compression

/-!
# Continuity of the support sum

For each fixed comparison polytope the face volumes stay constant while
the input bodies and the support vectors vary.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials
open Set MeasureTheory Module
open scoped Pointwise Topology

variable {n d : ℕ} {Q : Fan d}

open BodySupport Filter

theorem support_le_norm_mul (Y : Body d) (u : Normal d) {r : ℝ}
    (hr : ∀ p ∈ Y, ‖p‖ ≤ r) : support Y u ≤ ‖u‖ * r := by
  refine support_le Y u fun p hp => ?_
  exact (le_abs_self _).trans ((u.le_opNorm p).trans
    (mul_le_mul_of_nonneg_left (hr _ hp) (norm_nonneg u)))

private theorem normal_lipschitz (Y : Body d) : Continuous (support Y) := by
  obtain ⟨r, hr⟩ := Y.isCompact.isBounded.exists_norm_le
  obtain ⟨p, hp⟩ := Y.nonempty
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr _ hp)
  have he (u v : Normal d) : support Y u - support Y v ≤ r * dist u v := by
    obtain ⟨z, hz, hez⟩ := exists_support Y u
    rw [← hez, dist_eq_norm, mul_comm]
    exact (sub_le_sub_left (le_support Y v hz) _).trans
      ((le_support Y (u - v) hz).trans (support_le_norm_mul Y (u - v) hr))
  apply LipschitzWith.continuous (K := ⟨r, hr0⟩)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨he u v, by rw [dist_comm]; exact he v u⟩

/-- Continuity in the Hausdorff and dual norm topologies, simultaneously. -/
theorem continuous_pair_support :
    Continuous (fun z : Body d × Normal d => support z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨Y, u⟩
  have h₁ := ((normal_lipschitz Y).comp continuous_snd :
    Continuous (fun z : Body d × Normal d => support Y z.2)).tendsto (Y, u)
  have h₂ : Tendsto (fun z : Body d × Normal d => ‖z.2‖ * dist z.1 Y) (𝓝 (Y, u)) (𝓝 0) := by
    have h : Continuous (fun z : Body d × Normal d => ‖z.2‖ * dist z.1 Y) := by fun_prop
    simpa only [dist_self, mul_zero] using h.tendsto (Y, u)
  have hlo := h₁.sub h₂
  have hhi := h₁.add h₂
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro z
    dsimp only
    rw [sub_le_iff_le_add, dist_comm]
    exact support_le_add_norm_mul_dist Y z.1 z.2
  · intro z
    exact support_le_add_norm_mul_dist z.1 Y z.2

theorem continuous_comparisonSum (Q : Fan d) (x : Fin n → ℝ) (P : Body d) :
    Continuous (fun z : (Fin n → Body d) × Atoms Q n => comparisonSum Q z.1 z.2 x P) := by
  unfold comparisonSum
  refine continuous_finsetSum _ fun F _ => continuous_finsetSum _ fun α _ => ?_
  apply continuous_const.mul
  refine continuous_finsetSum _ fun i _ => ?_
  have h : Continuous (fun z : (Fin n → Body d) × Atoms Q n => z.2 F α i) := by fun_prop
  exact (continuous_pair_support.comp
      (((continuous_weightedSum x).comp continuous_fst).prodMk h)).sub
    (continuous_pair_support.comp (continuous_const.prodMk h))

/-- A limit of comparison witnesses is a witness for the limiting data. -/
theorem hasComparison_of_tendsto
    {K : Fin n → Body d} {c : Coefficients n d} {A : Atoms Q n}
    {L : ℕ → Fin n → Body d} {b : ℕ → Coefficients n d} {B : ℕ → Atoms Q n}
    (hK : Tendsto L atTop (𝓝 K)) (hc : Tendsto b atTop (𝓝 c)) (hA : Tendsto B atTop (𝓝 A))
    (hcone : ∀ l, InCones Q (B l))
    (he : ∀ l, ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∀ P : Body d, Q.IsTest P →
      evaluate (b l) x - bodyVolume P = comparisonSum Q (L l) (B l) x P) :
    HasComparison Q K c := by
  refine ⟨A, fun F α i => ?_, fun x hx P hP => ?_⟩
  · have hF := tendsto_pi_nhds.mp hA F
    have hu := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF α) i
    exact F.closed.mem_of_tendsto hu (Eventually.of_forall fun l => hcone l F α i)
  · have hl := ((continuous_evaluate x).continuousAt.tendsto.comp hc).sub
      (tendsto_const_nhds (x := bodyVolume P))
    have hr := (continuous_comparisonSum Q x P).continuousAt.tendsto.comp (hK.prodMk_nhds hA)
    exact tendsto_nhds_unique_of_eventuallyEq hl hr
      (Eventually.of_forall fun l => he l x hx P hP)

end Papers.HeineShephard.Comparison

end
