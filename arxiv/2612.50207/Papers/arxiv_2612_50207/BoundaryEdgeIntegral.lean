/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Boundary integrability from the local mass estimate in Lemma C.3 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Set Filter MeasureTheory Function
open scoped Topology

/-- The interval mass estimate excludes an atom at the edge. -/
theorem boundaryEdge_mass_singleton_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    {e R₀ K : ℝ} (hR : 0 < R₀)
    (hm : ∀ u : ℝ, 0 < u → u ≤ R₀ → μ.real (Icc (e-u) e) ≤ K*(u*Real.sqrt u)) :
    μ {e} = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ (measureReal_nonneg)
  have ht : Tendsto (fun u : ℝ ↦ K*(u*Real.sqrt u)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ ↦ K*(u*Real.sqrt u)) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const hR]
    with u hu huR
  have hs : ({e} : Set ℝ) ⊆ Icc (e-u) e :=
    singleton_subset_iff.mpr ⟨sub_le_self _ (le_of_lt hu), le_rfl⟩
  exact (measureReal_mono hs).trans (hm u hu huR.le)

/-- Quartering the distance to the edge bounds the inverse integral by a geometric series. -/
theorem boundaryEdge_integrableOn_and_integral_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {e R₀ K : ℝ}
    (hm : ∀ u : ℝ, 0 < u → u ≤ R₀ → μ.real (Icc (e-u) e) ≤ K*(u*Real.sqrt u))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R₀) :
    IntegrableOn (fun x : ℝ ↦ (e-x)⁻¹) (Icc (e-r) e) μ ∧
      (∫ x in Icc (e-r) e, (e-x)⁻¹ ∂μ) ≤ 8*K*Real.sqrt r := by
  let d (n : ℕ) := r*(1/4 : ℝ)^n
  let A (n : ℕ) := Ico (e-d n) (e-d (n+1))
  let f (x : ℝ) := (e-x)⁻¹
  have hd n : 0 < d n := mul_pos hr (pow_pos (by norm_num) n)
  have hle n : d n ≤ r := mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hnext n : d (n+1) = d n/4 := by dsimp [d]; rw [pow_succ]; ring
  have hanti : Antitone d := antitone_nat_of_succ_le fun n ↦ by rw [hnext]; linarith [hd n]
  have hsub n : A n ⊆ Icc (e-d n) e := fun x hx ↦ ⟨hx.1, by
    have h := hx.2; linarith [hd (n+1)]⟩
  have hmeas n : MeasurableSet (A n) := measurableSet_Ico
  have hbound n (x : ℝ) (hx : x ∈ A n) : 0 ≤ f x ∧ f x ≤ (d (n+1))⁻¹ := by
    have h : d (n+1) < e-x := by have h := hx.2; linarith
    exact ⟨inv_nonneg.mpr ((hd _).trans h).le, inv_anti₀ (hd _) h.le⟩
  have hi n : IntegrableOn f (A n) μ := by
    apply Measure.integrableOn_of_bounded (measure_ne_top _ _) (by dsimp [f]; fun_prop)
    filter_upwards [ae_restrict_mem (hmeas n)] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg (hbound n x hx).1] using (hbound n x hx).2
  have hnorm n : (∫ x in A n, ‖f x‖ ∂μ) = ∫ x in A n, f x ∂μ :=
    setIntegral_congr_fun (hmeas n) fun x hx ↦ Real.norm_of_nonneg (hbound n x hx).1
  have hestimate n : (∫ x in A n, f x ∂μ) ≤ (4*K*Real.sqrt r)*(1/2:ℝ)^n := by
    have hmass := (measureReal_mono (μ := μ) (hsub n)).trans (hm _ (hd n) ((hle n).trans hrR))
    have hsqrt : Real.sqrt (d n) = Real.sqrt r * (1/2:ℝ)^n := by
      rw [Real.sqrt_eq_iff_eq_sq (hd n).le (by positivity), mul_pow, Real.sq_sqrt hr.le]
      dsimp [d]
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
      norm_num
    calc
      _ ≤ ∫ _ in A n, (d (n+1))⁻¹ ∂μ :=
        setIntegral_mono_on (hi n) (integrable_const _) (hmeas n) fun x hx ↦ (hbound n x hx).2
      _ = μ.real (A n) * (d (n+1))⁻¹ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (K*(d n*Real.sqrt (d n))) * (d (n+1))⁻¹ :=
        mul_le_mul_of_nonneg_right hmass (inv_nonneg.mpr (hd _).le)
      _ = _ := by rw [hnext, hsqrt]; field_simp [(hd n).ne']
  have hgeom := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hsumG := hgeom.mul_left (4*K*Real.sqrt r)
  have hsumn : Summable fun n ↦ ∫ x in A n, ‖f x‖ ∂μ :=
    .of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [hnorm]; exact hestimate n) hsumG
  have hsum : Summable fun n ↦ ∫ x in A n, f x ∂μ := hsumn.congr hnorm
  have hU : (⋃ n, A n) = Ico (e-r) e := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      have h1 := hn.1; have h2 := hn.2
      exact ⟨by linarith [hle n], by linarith [hd (n+1)]⟩
    · rintro ⟨hx, hxe⟩
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (div_pos (sub_pos.mpr hxe) hr)
        (by apply (div_le_one hr).mpr; linarith) (show 0 < (1/4 : ℝ) by norm_num) (by norm_num)
      apply mem_iUnion.mpr ⟨n, ?_⟩
      have h1 := (lt_div_iff₀' hr).mp hn1
      have h2 := (div_le_iff₀' hr).mp hn2
      constructor <;> dsimp [d] <;> linarith
  have hdisj : Pairwise (Disjoint on A) := by
    have hh (i j : ℕ) (h : i < j) : Disjoint (A i) (A j) := by
      apply disjoint_left.mpr
      intro x hx hy
      have h1 := hx.2; have h2 := hy.1
      exact h1.not_ge ((sub_le_sub_left (hanti (show i+1 ≤ j by omega)) e).trans h2)
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (hh i j) fun h ↦ (hh j i h).symm
  have hUi := integrableOn_iUnion_of_summable_integral_norm hi hsumn
  have hnull := boundaryEdge_mass_singleton_eq_zero μ (hr.trans_le hrR) hm
  have hset : (⋃ n, A n) =ᵐ[μ] Icc (e-r) e := hU ▸ Ico_ae_eq_Icc' hnull
  refine ⟨?_, ?_⟩
  · change Integrable f (μ.restrict (Icc (e-r) e))
    rwa [← Measure.restrict_congr_set hset]
  · change (∫ x in Icc (e-r) e, f x ∂μ) ≤ _
    rw [← setIntegral_congr_set hset, integral_iUnion hmeas hdisj hUi]
    apply (hsum.tsum_le_tsum hestimate hsumG).trans
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring_nf
    exact le_rfl

end Papers.arxiv_2612_50207
