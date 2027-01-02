/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.Prod
import Mathlib.Tactic

/-! # Uniform neighborhoods of moving sample edges -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter
open scoped Topology

/-- A property that holds on a product neighborhood of a limiting edge holds on
intervals of a fixed positive radius around the corresponding moving centers. -/
theorem exists_radius_around_moving_center {α : Type*} {l : Filter α}
    {e : ℝ} {E : α → ℝ} {Good : α → ℝ → Prop}
    (hgood : ∀ᶠ z in l ×ˢ 𝓝 e, Good z.1 z.2) (hE : Tendsto E l (𝓝 e)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in l, ∀ t : ℝ, |t-E a| ≤ r → Good a t := by
  obtain ⟨P,hP,Q,hQ,hrect⟩ := eventually_prod_iff.mp hgood
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hQ
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [hP,Metric.tendsto_nhds.mp hE (δ/2) (half_pos hδ)] with a ha hclose t ht
  apply hrect ha
  apply hball
  apply Metric.mem_ball.mpr
  have ht' : dist t (E a) ≤ δ/2 := by simpa only [Real.dist_eq] using ht
  exact (dist_triangle t (E a) e).trans_lt
    ((add_lt_add_of_le_of_lt ht' hclose).trans_eq (add_halves δ))

/-- The two centering conventions may use different filters and limits while
sharing one deterministic radius. -/
theorem exists_common_radius_around_moving_centers {α : Type*} {l : Bool → Filter α}
    {e : Bool → ℝ} {E : Bool → α → ℝ} {Good : Bool → α → ℝ → Prop}
    (hgood : ∀ c, ∀ᶠ z in l c ×ˢ 𝓝 (e c), Good c z.1 z.2)
    (hE : ∀ c, Tendsto (E c) (l c) (𝓝 (e c))) :
    ∃ r : ℝ, 0 < r ∧ ∀ c, ∀ᶠ a in l c, ∀ t : ℝ, |t-E c a| ≤ r → Good c a t := by
  choose r hr h using fun c ↦ exists_radius_around_moving_center (hgood c) (hE c)
  refine ⟨min (r false) (r true),lt_min (hr false) (hr true),?_⟩
  intro c
  have hle : min (r false) (r true) ≤ r c := by cases c <;> simp
  filter_upwards [h c] with a ha t ht
  exact ha t (ht.trans hle)

end Papers.arxiv_2612_50207
