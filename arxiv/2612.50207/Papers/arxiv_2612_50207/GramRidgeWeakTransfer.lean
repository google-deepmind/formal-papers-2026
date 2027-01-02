/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatSpectralWeakTests
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Weak limits of the ridge transform of a nonnegative Gram spectrum -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

theorem ridge_fraction_mem {z y : ℝ} (hz : 0 ≤ z) (hy : 0 < y) :
    z / (z + y) ∈ Icc 0 1 :=
  ⟨div_nonneg hz (add_pos_of_nonneg_of_pos hz hy).le,
   (div_le_one (add_pos_of_nonneg_of_pos hz hy)).mpr (le_add_of_nonneg_right hy.le)⟩

theorem ridge_fraction_dist {z b c : ℝ} (hz : 0 ≤ z) (hb : 0 < b) (hc : 0 < c) :
    dist (z / (z+b)) (z / (z+c)) ≤ dist b c / c := by
  have hzb := add_pos_of_nonneg_of_pos hz hb
  have hzc := add_pos_of_nonneg_of_pos hz hc
  have he : z/(z+b) - z/(z+c) = (z/(z+b)/(z+c))*(c-b) := by
    field_simp [hzb.ne', hzc.ne']
    ring
  have hle : z/(z+b)/(z+c) ≤ 1/c :=
    (div_le_div_of_nonneg_right (ridge_fraction_mem hz hb).2 hzc.le).trans
      (div_le_div_of_nonneg_left zero_le_one hc (le_add_of_nonneg_left hz))
  rw [Real.dist_eq, he, abs_mul, abs_of_nonneg (div_nonneg (div_nonneg hz hzb.le) hzc.le),
    abs_sub_comm c b, Real.dist_eq]
  simpa only [div_eq_inv_mul, mul_one] using mul_le_mul_of_nonneg_right hle (abs_nonneg (b-c))

theorem dist_mean_le {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) {e : ℝ}
    (he : ∀ j, dist (a j) (b j) ≤ e) :
    dist ((n : ℝ)⁻¹ * ∑ j, a j) ((n : ℝ)⁻¹ * ∑ j, b j) ≤ e := by
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.dist_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr h)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ j, |a j-b j| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr h).le
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, e :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ he j) (inv_pos.mpr h).le
    _ = e := by simp [h.ne']

/-- The empirical ridge spectrum tends weakly to the image of the Gram limit under the
limiting ridge transform. No control of the largest Gram eigenvalue is required. -/
theorem hasWeakHatLimit_ridgeTransform {α : Type*} (l : Filter α) (N : α → ℕ)
    (s : ∀ a, Fin (N a) → ℝ) (y : α → ℝ) (ν : Measure ℝ)
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hy : Tendsto y l (𝓝 y₀)) (hn : ∀ᶠ a in l, 0 < N a)
    (hs : ∀ᶠ a in l, ∀ j, 0 ≤ s a j) (hsν : ∀ᵐ z ∂ν, 0 ≤ z)
    (hw : HasWeakHatLimit l N s ν) :
    HasWeakHatLimit l N (fun a j ↦ s a j / (s a j + y a))
      (ν.map (fun z ↦ z / (z + y₀))) := by
  intro f
  let T : C(ℝ, ℝ) := ⟨fun z ↦ max z 0 / (max z 0 + y₀),
    (continuous_id.max continuous_const).div ((continuous_id.max continuous_const).add
      continuous_const) fun z ↦ (add_pos_of_nonneg_of_pos (le_max_right z 0) hy₀).ne'⟩
  let F := f.compContinuous T
  have he {z : ℝ} (hz : 0 ≤ z) : F z = f (z/(z+y₀)) := by simp [F,T,max_eq_left hz]
  have hm : Measurable (fun z : ℝ ↦ z / (z+y₀)) := by fun_prop
  have hint : ∫ z, F z ∂ν = ∫ z, f z ∂(ν.map (fun z ↦ z/(z+y₀))) := by
    rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    exact integral_congr_ae (hsν.mono fun _ hz ↦ he hz)
  rw [← hint]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have heps := half_pos hε
  obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (f.continuous.continuousOn : ContinuousOn f (Icc 0 1))) (ε/2) heps
  have hnear := Metric.tendsto_nhds.mp hy (δ*y₀) (mul_pos hδ hy₀)
  have hfixed := Metric.tendsto_nhds.mp (hw F) (ε/2) heps
  filter_upwards [hn,hs,hy.eventually_const_lt hy₀,hnear,hfixed] with a ha hsa hya hdy hfixed
  have hclose (j : Fin (N a)) : dist (f (s a j/(s a j+y a))) (F (s a j)) ≤ ε/2 := by
    rw [he (hsa j)]
    apply le_of_lt
    apply hf _ (ridge_fraction_mem (hsa j) hya) _ (ridge_fraction_mem (hsa j) hy₀)
    exact (ridge_fraction_dist (hsa j) hya hy₀).trans_lt ((div_lt_iff₀ hy₀).mpr hdy)
  have hsum := add_lt_add_of_le_of_lt (dist_mean_le ha _ _ hclose) hfixed
  exact (dist_triangle _ _ _).trans_lt (hsum.trans_eq (add_halves ε))

end Papers.arxiv_2612_50207
