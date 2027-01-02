/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Tuning
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! # Uniform convergence in probability from a fixed finite net -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- A common Lipschitz bound on events of probability tending to one extends pointwise
error control to every point of a compact set. The conclusion also covers an empty set. -/
theorem compact_uniform_error_of_lipschitz (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (e : ∀ n, Ω n → (ℝ × ℝ) → ℝ) (E : ∀ n, Set (Ω n))
    (hm : ∀ n, NullMeasurableSet (E n) (P n))
    (hp : Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 1))
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ n ω, ω ∈ E n → ∀ z ∈ K, ∀ w ∈ K, e n ω z ≤ e n ω w + C * dist z w)
    (htail : ∀ z ∈ K, ∀ t : ℝ, 0 < t →
      Tendsto (fun n ↦ (P n).real {ω | t < e n ω z}) atTop (𝓝 0)) :
    ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (P n).real {ω | ∃ z ∈ K, t < e n ω z}) atTop (𝓝 0) := by
  classical
  intro t ht
  let r := t / (2*(C+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hCr : C*r ≤ t/2 := by
    calc
      _ ≤ (C+1)*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = t/2 := by dsimp [r]; field_simp [show C+1 ≠ 0 by linarith]
  obtain ⟨F, hsub, hfin, hcover⟩ := hK.finite_cover_balls hr
  let : Fintype F := hfin.fintype
  let bad (w : F) n := {ω | t/2 < e n ω w}
  have he : Tendsto (fun n ↦ (P n).real (E n)ᶜ) atTop (𝓝 0) := by
    simp_rw [probReal_compl_eq_one_sub₀ (hm _)]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub hp
  have hf : Tendsto (fun n ↦ ∑ w : F, (P n).real (bad w n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun (w : F) _ ↦ htail w (hsub w.2) (t/2) (half_pos ht))
  have hlim := he.add hf
  rw [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ measureReal_nonneg)
  intro n
  have hu : {ω | ∃ z ∈ K, t < e n ω z} ⊆ (E n)ᶜ ∪ ⋃ w : F, bad w n := by
    rintro ω ⟨z, hz, hω⟩
    by_cases hE : ω ∈ E n
    · obtain ⟨w, hw, hd⟩ : ∃ w ∈ F, dist z w < r := by
        simpa only [mem_iUnion, Metric.mem_ball, exists_prop] using hcover hz
      refine Or.inr (mem_iUnion.mpr ⟨⟨w,hw⟩, ?_⟩)
      have h₁ := hL n ω hE z hz w (hsub hw)
      have h₂ := (mul_le_mul_of_nonneg_left hd.le hC).trans hCr
      change t/2 < e n ω w
      linarith only [hω, h₁, h₂]
    · exact Or.inl hE
  exact (measureReal_mono hu).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_iUnion_fintype_le (μ := P n) (fun w : F ↦ bad w n))))

/-- A vanishing probability of any penalty error exceeding a fixed threshold gives
convergence in probability of the supremum. This includes an empty penalty set. -/
theorem iSup_error_tendsToZero_of_uniform_tail {α : Type*} (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (K : Set α) (e : ∀ n, Ω n → α → ℝ)
    (hnonneg : ∀ n ω, ∀ z ∈ K, 0 ≤ e n ω z)
    (htail : ∀ t : ℝ, 0 < t →
      Tendsto (fun n ↦ (P n).real {ω | ∃ z ∈ K, t < e n ω z}) atTop (𝓝 0)) :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, e n ω z) := by
  intro t ht
  have h := ENNReal.tendsto_ofReal (htail (t/2) (half_pos ht))
  simp only [ofReal_measureReal (measure_ne_top _ _), ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) ?_
  intro n
  apply measure_mono
  intro ω hω
  change t ≤ |⨆ z : K, e n ω z| at hω
  rw [abs_of_nonneg (Real.iSup_nonneg fun z : K ↦ hnonneg n ω z z.2)] at hω
  by_contra hbad
  have hle : ∀ z : K, e n ω z ≤ t/2 := fun z ↦
    not_lt.mp fun hz ↦ hbad ⟨z.val, z.2, hz⟩
  exact (half_lt_self ht).not_ge (hω.trans (Real.iSup_le hle (half_pos ht).le))

end Papers.arxiv_2612_50207
