/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompactUniformError
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-! # Compact-uniform convergence for all choices of fitted directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Filter Set
open scoped Topology

/-- On a compact penalty set, a common Lipschitz bound for fitted values outside a
single exceptional event upgrades pointwise convergence to a joint uniform bound.
Both probability bounds quantify over every fit. The conclusion includes ties
and an empty penalty set. -/
theorem compact_fit_tail_of_lipschitz {C : Type*} {Ω W : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f K)
    (fit : C → ∀ n, Ω n → (ℝ × ℝ) → W n → Prop) (F : C → ∀ n, Ω n → W n → ℝ)
    (bad : ∀ n, Set (Ω n)) {L : ℝ} (hL : 0 ≤ L)
    (hbad : Tendsto (fun n ↦ P n (bad n)) atTop (𝓝 0))
    (hex : ∀ c n ω z, z ∈ K → ∃ w, fit c n ω z w)
    (hLip : ∀ c n ω, ω ∉ bad n → ∀ z ∈ K, ∀ y ∈ K, ∀ w v,
      fit c n ω z w → fit c n ω y v → |F c n ω w - F c n ω v| ≤ L * dist z y)
    (hpoint : ∀ z ∈ K, ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c w,
      fit c n ω z w ∧ ε ≤ |F c n ω w - f z|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit c n ω z w ∧ ε ≤ |F c n ω w - f z|}) atTop (𝓝 0) := by
  classical
  intro ε hε
  let t := ε/4
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨δ,hδ,hfδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf) t ht
  let r := min δ (t/(L+1))
  have hL₁ : 0 < L+1 := by linarith only [hL]
  have hr : 0 < r := lt_min hδ (div_pos ht hL₁)
  obtain ⟨N,hNK,hfin,hcover⟩ := hK.finite_cover_balls hr
  let : Fintype N := hfin.fintype
  let far (y : N) n := {ω : Ω n | ∃ c v, fit c n ω y v ∧ t ≤ |F c n ω v - f y|}
  have hsum : Tendsto (fun n ↦ ∑ y : N, P n (far y n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun (y : N) _ ↦ hpoint y (hNK y.2) t ht)
  have hlim := hbad.add hsum
  rw [zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := bad n ∪ ⋃ y : N, far y n) ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le (P n) _)))
  rintro ω ⟨c,z,hz,w,hw,hfar⟩
  by_cases he : ω ∈ bad n
  · exact Or.inl he
  obtain ⟨y,hy,hd⟩ : ∃ y ∈ N, dist z y < r := by
    simpa only [mem_iUnion, Metric.mem_ball, exists_prop] using hcover hz
  obtain ⟨v,hv⟩ := hex c n ω y (hNK hy)
  refine Or.inr (mem_iUnion.mpr ⟨⟨y,hy⟩,c,v,hv,?_⟩)
  have hdt : (L+1)*dist z y < t := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL₁).mp (hd.trans_le (min_le_right ..))
  have hlip : |F c n ω w - F c n ω v| < t :=
    (hLip c n ω he z hz y (hNK hy) w v hw hv).trans_lt (by linarith only [hdt,dist_nonneg (x := z) (y := y)])
  have hcont : |f y-f z| < t := by
    rw [← Real.dist_eq, dist_comm]
    exact hfδ z hz y (hNK hy) (hd.trans_le (min_le_left ..))
  have h₁ := abs_sub_le (F c n ω w) (F c n ω v) (f z)
  have h₂ := abs_sub_le (F c n ω v) (f y) (f z)
  dsimp only [t] at hlip hcont ⊢
  linarith only [h₁,h₂,hfar,hlip,hcont,hε]

end Papers.arxiv_2612_50207
